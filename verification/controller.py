"""A concrete constant-instruction controller and exact common-word search.

Each local checker stores (program state, common head, one mutable bit).
The read-only tag at the head is a fixed function of its position. This
implementation uses O(q^2) work bits for convenience; the paper's binary
loops use O(q log q) bits. Either cost is negligible at the stated scale.
"""
from collections import defaultdict, deque
from itertools import product
import sys
sys.dont_write_bytecode = True
from check import (PROBE, NEXT, READ, PREV, CHECK, CLOSE, TURN, LESS, GUARD,
                   MORE, DROP, IDLE, address, build, packet, bits)

# Static tags: kind, first/last column, column < row, last-address digit.
B = ('B',0,0,0,0)
R = ('R',0,0,0,0)
Z = ('Z',0,0,0,0)
TAGS = [B,R,Z] + [('D',0,a,0,0) for a in range(2)] + [
    ('A',f,l,j,k) for f,l,j,k in product(range(2),repeat=4) if not(f and l)]
PC = ('begin guess seekR rep seekA next homeA prev skip close2 homeR '
      'clearR homeD minus homeP plus dn dw reset compare seek0 carry '
      'putNext rewind putFirst nextRow return halt').split()

def rules(pc,tag,b):
    """Each alternative is (target PC, motion, written bit, output)."""
    a,first,last,left,target = tag
    if pc=='begin' and a=='B':
        yield 'guess',1,b,IDLE
    elif pc=='guess' and a=='D' and not b:
        # One and only one successful way to guess each digit.
        if not last: yield 'guess',1,0,IDLE
        yield 'seekR',1,1,IDLE
    elif pc=='seekR':
        if a=='D': yield 'seekR',1,b,IDLE
        if a=='R': yield 'rep',0,b,IDLE
    elif pc=='rep':
        if a=='R': yield ('rep' if b else 'seekA'),1,1,IDLE
        if a=='A': yield 'clearR',-1,b,IDLE
    elif pc=='seekA':
        if a=='R': yield 'seekA',1,b,IDLE
        if a=='A': yield 'next',0,b,PROBE
    elif pc=='next':
        if a=='A':
            if left: yield 'next',1,b,NEXT
            else: yield 'homeA',0,b,READ
        if a=='Z': yield 'close2',0,b,CLOSE
    elif pc=='homeA' and a=='A':
        if first: yield 'prev',0,b,IDLE
        else: yield 'homeA',-1,b,IDLE
    elif pc=='prev' and a=='A':
        if b: yield 'skip',0,b,CHECK
        elif not last: yield 'prev',1,b,PREV
    elif pc=='skip' and a=='A':
        yield ('next' if last else 'skip'),1,b,IDLE
    elif pc=='close2' and a=='Z':
        yield 'homeR',-1,b,TURN
    elif pc=='homeR':
        if a in ('A','R'): yield 'homeR',-1,b,IDLE
        if a=='D': yield 'rep',1,b,IDLE
    elif pc=='clearR':
        if a=='R': yield 'clearR',-1,0,IDLE
        if a=='D': yield 'homeD',-1,b,IDLE
    elif pc=='homeD':
        if a=='D': yield 'homeD',-1,b,IDLE
        if a=='B': yield 'minus',1,b,IDLE
    elif pc=='minus' and a=='D':
        if not b and not last: yield 'minus',1,0,LESS
        if b and last: yield 'dw',0,0,GUARD
        if b and not last: yield 'homeP',-1,1,GUARD
    elif pc=='homeP':
        if a=='D': yield 'homeP',-1,b,IDLE
        if a=='B': yield 'plus',1,b,IDLE
    elif pc=='plus' and a=='D':
        yield ('dn' if b else 'plus'),1,0,MORE
    elif pc=='dn' and a=='D':
        yield 'reset',1,b,DROP
    elif pc=='dw' and a=='D':
        yield 'compare',1,b,DROP
    elif pc=='reset':
        if a in ('D','R'): yield 'reset',1,b,IDLE
        if a=='A': yield 'reset',1,first,IDLE
        if a=='Z': yield 'return',-1,b,IDLE
    elif pc=='compare':
        if a=='R': yield 'compare',1,b,IDLE
        if a=='A':
            if b and not target: yield 'seek0',-1,b,IDLE
            else: yield 'compare',1,b,IDLE
        if a=='Z': yield 'halt',0,b,IDLE
    elif pc=='seek0':
        if a=='A': yield 'seek0',-1,b,IDLE
        if a=='R': yield 'carry',1,b,IDLE
    elif pc=='carry' and a=='A':
        if b and last: yield 'rewind',-1,0,IDLE
        if b and not last: yield 'putNext',1,0,IDLE
        if not b and not last: yield 'carry',1,0,IDLE
    elif pc=='putNext' and a=='A':
        yield 'return',-1,1,IDLE
    elif pc=='rewind' and a=='A':
        if first: yield 'putFirst',0,b,IDLE
        else: yield 'rewind',-1,b,IDLE
    elif pc=='putFirst' and a=='A':
        yield 'nextRow',1,1,IDLE
    elif pc=='nextRow' and a=='A':
        yield ('carry' if last else 'nextRow'),1,b,IDLE
    elif pc=='return':
        if a=='B': yield 'guess',1,b,IDLE
        else: yield 'return',-1,b,IDLE

# Alphabet and enumeration are independent of q and K.
LETTERS = []
INDEX = defaultdict(list)
for p,a,b in product(PC,TAGS,range(2)):
    for step in rules(p,a,b):
        INDEX[p,a,b].append(len(LETTERS))
        LETTERS.append((p,a,b,*step))
assert len(LETTERS)==len(set(LETTERS))

def layout(q,K):
    assert q>=2 and 1<=K<=q**q
    max_addr = address(q,K-1)
    tags = [B]+[('D',0,int(j==q-1),0,0) for j in range(q)] + [R]*q
    tape = 0
    for i in range(q):
        tape |= 1<<len(tags)
        for j in range(q):
            tags.append(('A',int(j==0),int(j==q-1),int(j<i),int(j==max_addr[i])))
    tags.append(Z)
    return tags,tape

def emitted(q,K):
    # Separate reference: add one with carries, not a program simulation.
    for number in range(q**K):
        for i in range(K):
            d = number//(q**i)%q
            yield from packet(address(q,i),d,(d+1)%q)
            if d+1<q: break

def search(q,K,exhaust=False):
    tags,tape = layout(q,K)
    regs = [build(address(q,i)) for i in range(K)]
    start = ('begin',0,tape,(0,)*K)
    graph,parents,count,queue = {},defaultdict(list),defaultdict(int),deque([start])
    count[start] = 1
    awaiting = {start}
    final = []
    failed = 0
    while queue:
        x = queue.popleft()
        p,h,mask,bank = x
        if p=='halt': final.append(x)
        outs = graph[x] = []
        allowed = INDEX[p,tags[h],mask>>h&1]
        if exhaust:
            # Read each letter in the active local DFA. All other helpers
            # share its program and head. None can resurrect a dead run.
            assert allowed == [a for a,(s,tag,b,*_) in enumerate(LETTERS)
                               if s==p and tag==tags[h] and b==mask>>h&1]
        for a in allowed:
            _,_,_,r,mov,b,op = LETTERS[a]
            newhead = h+mov
            assert 0<=newhead<len(tags)
            nxt = tuple(T[z][op] for T,z in zip(regs,bank))
            if 3*q+1 in nxt:
                failed+=1
                continue
            newmask = (mask & ~(1<<h)) | (b<<h)
            y = r,newhead,newmask,nxt
            outs.append((a,y))
            parents[y].append((a,x))
            if y not in awaiting:
                queue.append(y)
                awaiting.add(y)
    # Restrict to coaccessible states. Test for cycles and count every path.
    live = set(final)
    q0 = list(live)
    for x in q0:
        for _,u in parents[x]:
            if u not in live:
                live.add(u)
                q0.append(u)
    indeg = {x:len(parents[x]) for x in live}
    assert all(u in live for x in live for _,u in parents[x])
    order=[x for x in live if not indeg[x]]
    for x in order:
        for _,y in graph[x]:
            if y in live:
                count[y] += count[x]
                indeg[y]-=1
                if not indeg[y]: order.append(y)
    assert len(order)==len(live) and sum(count[x] for x in final)==1
    assert len(final)==1
    word=[]
    x=final[0]
    while x!=start:
        [(a,x)] = parents[x]
        word.append(a)
    word.reverse()
    projected = [LETTERS[a][-1] for a in word if LETTERS[a][-1]!=IDLE]
    assert projected == list(emitted(q,K))
    bitlength = sum(a+1 for a in word)
    assert bitlength>=len(word)>=len(projected)>=q**K
    # Exact descriptor sizes of the full Cartesian state implementations.
    W = len(tags)
    hsize = len(LETTERS)*(2*len(PC)*W+1)+1
    bsize = len(LETTERS)*(3*q+2)+1
    print(f'q={q} K={K} W={W} reachable={len(graph)} live={len(live)} '
          f'bad={failed} outputs={len(projected)} sole_word_bits={bitlength} '
          f'table_bits={W*bits(hsize)+K*bits(bsize)}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    print(f'PCs={len(PC)} letters={len(LETTERS)}')
    for q,K in ((2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(3,4),(4,2),(4,3)):
        search(q,K,q==2 and K<=2)
