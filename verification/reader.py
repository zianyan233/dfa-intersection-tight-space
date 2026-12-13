"""Check the packed tape simulation, including nondeterminism and cycles.

Four tape bits grouped into two 4-valued registers. At each scanned bit
either subset of the five operations may be enabled, independently for
zero and one. Operations are (write 0/1 and go left/right) and halt
accepting without change. Boundaries clip. All source configurations
and all 1024 transition relations in this family are checked.
"""
import sys
sys.dont_write_bytecode = True
from itertools import product
from functools import lru_cache
from check import address, build, packet, step_word

q, h, K, T = 4, 2, 2, 4
regs = [build(address(q,i)) for i in range(K)]
halt = 64
def clip(j): return max(0,min(T-1,j))

def plain(x):
    j,m = divmod(x,16)
    old = (m>>j)&1
    for k,(b,d) in enumerate(product(range(2),(-1,1))):
        written = (m & ~(1<<j)) | b<<j
        yield old,k,clip(j+d)*16+written
    yield old,4,halt

@lru_cache(None)
def effect(i,d,e):
    w = packet(address(q,i),d,e)
    return [[step_word(table,z,w) for z in range(q)] for table in regs]

def packed(x):
    j,m = divmod(x,16)
    i,pos = divmod(j,h)
    bank = m%q,m//q
    for d,k in product(range(q),range(5)):
        read = d//(2**pos)%2
        write = read if k==4 else k//2
        e = d+(write-read)*(2**pos)
        table = effect(i,d,e)
        a,b = (table[n][z] for n,z in enumerate(bank))
        if max(a,b)>=q:
            assert 3*q+1 in (a,b) and bank[i]!=d
            continue
        assert bank[i]==d
        yield read,k,(halt if k==4 else clip(j+2*(k%2)-1)*16+a+q*b)

def backward(graph,mask):
    prev=[[] for _ in range(65)]
    for x,row in enumerate(graph):
        for read,op,y in row:
            if mask[read]>>op & 1:
                prev[y].append(x)
    win={halt}
    queue=[halt]
    for y in queue:
        for x in prev[y]:
            if x not in win:
                win.add(x)
                queue.append(x)
    return win

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    left = [list(plain(x)) for x in range(64)]
    right = [list(packed(x)) for x in range(64)]
    assert left == right
    total = yes = 0
    for mask in product(range(32),repeat=2):
        a,b = backward(left,mask),backward(right,mask)
        assert a==b
        total+=64
        yes+=len(a)-1
    print(f'packed reader: 1024 machines, {total} decisions, {yes} accepting')
