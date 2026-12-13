"""Exact tests. No sampling, numerical probabilities, or external packages."""
from itertools import product
import sys
sys.dont_write_bytecode = True

PROBE, NEXT, READ, PREV, CHECK, CLOSE, TURN, LESS, GUARD, MORE, DROP, IDLE = range(12)

def address(q, i):
    a = []
    for _ in range(q):
        i, d = divmod(i, q)
        a.append(d)
    assert i == 0
    return tuple(a)

def build(f):
    """DFA transition table. The initial state is the initial digit."""
    q = len(f)
    failed, dead = 3*q, 3*q+1
    T = [[s]*12 for s in range(3*q+2)]
    T[0][PROBE] = 2*q
    for z in range(q):
        T[z][TURN] = (z+1) % q
        T[q+z][TURN] = q + (z+1) % q
        T[q+z][LESS] = q + (z-1) % q
        T[q+z][GUARD] = dead if z else q
        T[q+z][MORE] = q + (z+1) % q
        T[q+z][DROP] = z
        T[2*q+z][NEXT] = 2*q + (z+1) % q
        T[2*q+z][READ] = 2*q + f[z]
        T[2*q+z][PREV] = 2*q + (z-1) % q
        T[2*q+z][CHECK] = failed if z else 2*q
        T[2*q+z][CLOSE] = q
    T[failed][CLOSE] = 0
    return T

def one(g):
    w = [PROBE]
    for i,d in enumerate(g):
        w += [NEXT]*i + [READ] + [PREV]*d + [CHECK]
    return w + [CLOSE, TURN]

def change(d,e):
    return [LESS]*d + [GUARD] + [MORE]*e + [DROP]

def packet(g,d,e):
    return one(g)*len(g) + change(d,e)

def step_word(T,s,seq):
    for letter in seq:
        s = T[s][letter]
    return s

def check_bank(q):
    addresses = [address(q,i) for i in range(q**q)]
    assert len(set(addresses)) == q**q
    count = 0
    rows = [one(g)*q for g in addresses]
    for f in addresses:
        T = build(f)
        dead = 3*q+1
        assert T[dead] == [dead]*12
        assert all(row[IDLE] == s for s,row in enumerate(T))
        post = [[[step_word(T,s,change(d,e)) for e in range(q)]
                 for d in range(q)] for s in range(2*q)]
        for g,w in zip(addresses,rows):
            for z in range(q):
                s = step_word(T,z,w)
                assert s == z+q*(f==g)
                for d,e in product(range(q),repeat=2):
                    expected = z if f!=g else (e if z==d else dead)
                    assert post[s][d][e] == expected
                    count += 1
    print(f'q={q} addresses={q**q} states={3*q+2} exhaustive updates={count}')

def helper_test():
    # All claimed controller instructions on three bits, all valid PC, head
    # and bits, with extra mismatched pc/read claims present.
    total = 0
    for pc,j in product(range(2),range(3)):
        for mem in product(range(2),repeat=3):
            for src,dst,read,write in product(range(2),repeat=4):
                for move in (-1,0,1):
                    t = min(2,max(0,j+move))
                    loc = [None if pc != src or (k==j and z!=read)
                           else (dst,t,write if k==j else z)
                           for k,z in enumerate(mem)]
                    assert (None not in loc) == (pc==src and mem[j]==read)
                    if None not in loc:
                        updated = mem[:j]+(write,)+mem[j+1:]
                        assert loc == [(dst,t,z) for z in updated]
                    total += 1
    print('synchronous helper transitions:',total)

def check_binary():
    # A nontrivial source DFA; test every bit string up to length 14.
    table = [[1,2,0],[2,1,0],[2,0,1]]
    t, total = 3, 0
    for k in range(15):
        for w in product((0,1),repeat=k):
            raw = ''.join(str(b) for b in w).split('0')
            legal = raw[-1]=='' and all(len(u)<t for u in raw)
            expected = legal and step_word(table,0,map(len,raw[:-1]))==2
            z,ct = 0,0
            for b in w:
                if b:
                    ct+=1
                    if ct>=t: break
                else:
                    z = table[z][ct]
                    ct=0
            assert expected == (ct==0 and z==2)
            total += 1
    print('binary syntax inputs:',total)

def check_count():
    # For every graph and start, try all possible streamed subset guesses
    # in each row. A valid row must have the right count and only positives.
    V = range(3)
    def expand(a,E):
        return a | sum(1<<y for y in V if any(a>>x & 1 and E>>(3*x+y) & 1 for x in V))
    total = 0
    for E in range(512):
        for z in V:
            ref = {z}
            for _ in V:
                ref |= {y for x in ref for y in V if E>>(3*x+y) & 1}
            reach = 1<<z
            for _ in V:
                c = reach.bit_count()
                rows = [S for S in range(8) if not S & ~reach and S.bit_count()==c]
                assert rows == [reach]
                parts = [{expand(a,E)>>y & 1 for a in rows} for y in V]
                assert all(len(p)==1 for p in parts)
                reach = sum(next(iter(p))<<j for j,p in enumerate(parts))
            for end in range(8):
                assert bool(reach & end) == any(end>>x & 1 for x in ref)
                total += 1
    print('reachability accept-set tests:',total)

def width(m): return (m-1).bit_length()

def bits(m): return (2*m+1)*(1+width(m))

def serialize(T,start,accept):
    m = len(T)
    assert m>0 and all(len(row)==2 for row in T)
    h = width(m)
    def index(i):
        assert 0<=i<m
        return format(i,f'0{h}b') if h else ''
    s = '1'*m+'0'+''.join(str(int(i in accept)) for i in range(m))
    s += index(start)+''.join(index(i) for row in T for i in row)
    assert len(s)==bits(m)
    return s

def parse(s):
    i,parsed = 0,[]
    while i<len(s):
        sep = s.index('0',i)
        m = sep-i
        if not m or i+bits(m)>len(s): raise ValueError
        accept = {j for j in range(m) if s[sep+1+j]=='1'}
        h = width(m)
        j = sep+1+m
        a = [int(s[j+k*h:j+(k+1)*h] or '0',2) for k in range(2*m+1)]
        if max(a)>=m: raise ValueError
        parsed.append(([a[k:k+2] for k in range(1,len(a),2)],a[0],accept))
        i += bits(m)
    return parsed

def check_tables():
    descriptors = []
    for m in range(1,4):
        for flat in product(range(m),repeat=2*m):
            T=[list(flat[i:i+2]) for i in range(0,len(flat),2)]
            for q in range(m):
                for mask in range(1<<m):
                    B = {i for i in range(m) if mask>>i & 1}
                    s = serialize(T,q,B)
                    assert parse(s) == [(T,q,B)]
                    descriptors.append(s)
    assert len(set(descriptors)) == len(descriptors)
    assert len(parse(''.join(descriptors[:200])))==200
    assert not parse('')
    for s in ('0','11','11000','111011111'+'0'*12):
        try: parse(s)
        except ValueError: pass
        else: raise AssertionError(s)
    print('explicit binary-table descriptors:',len(descriptors))

def scales():
    total = 0
    for r in range(1,201):
        for m in range(1,600):
            for c in (m,bits(m)):
                u = width(r)
                assert r * width(m) <= r*u*(c<r)+(u+1)*c
                total += 1
    print('packing inequalities:',total)
    for r in (1,4,8,16,32,64,128,256,512,1024,2048,4096):
        s = 2**r
        h = 1
        while h*2**h<r: h+=1
        q = 2**h
        K = (s+h-1)//h
        assert q**q>=K and h*K>=s and h*q<=max(2,4*r)
        a = 13*(3*q+2)+1
        assert K*bits(a) <= 6848*s*r//h
        assert K*a <= 424*s*r//(h*h)
    print('power-of-two budgets through exponent 4096: PASS')

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for q in range(1,5): check_bank(q)
    helper_test()
    check_binary()
    check_count()
    check_tables()
    scales()
