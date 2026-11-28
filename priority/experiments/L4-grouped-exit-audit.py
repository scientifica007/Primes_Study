"""Grouped exits: four small stacked-band table pairs, with unit action variants.
The planner sees quotient and Green metadata; full values only verify its output.
"""
from itertools import product
from collections import defaultdict
import numpy as np

p=6
E=[('g',i,0) for i in range(3)]+[('0',0,0)]
for name,l,r in [('a',1,p),('b',1,p),('h',2,p),('j',2,9),('c',1,2),('d',1,3)]:
    E += [(name,i,j) for i in range(l) for j in range(r)]
idx={e:i for i,e in enumerate(E)}; n=len(E); zero=3
K={i for i,e in enumerate(E) if e[0] in ('0','c','d')}
chain={'a':1,'b':2,'h':3}; level={v:k for k,v in chain.items()}
classes={name:[i for i,e in enumerate(E) if e[0]==name] for name in chain.keys()|{'g','j','c','d'}}

def make(mode,mask):
    def move(col,g):
        if mode=='trivial' or (mode=='mixed' and col>=3):return col
        return 3*(col//3)+(col%3+g)%3
    def mul(e,f):
        a,i,j=e;b,k,l=f
        if a=='0' or b=='0':return E[zero]
        if a==b=='g':return ('g',(i+k)%3,0)
        if a=='g':return f
        if b=='g':return (a,i,move(j,k)) if a in chain else e
        if a in chain and b in chain:
            c=level[min(chain[a],chain[b])]
            return (c,i if c=='h' else 0,l)
        if a==b=='j':return ('j',i,l)
        if a in chain and b=='j':
            c='c' if k==0 else 'd'
            if not mask & (1 if c=='c' else 2) or (c=='d' and a=='a'):return E[zero]
            return (c,0,l%(2 if c=='c' else 3))
        if a in chain and b in ('c','d') and chain[a]>=(1 if b=='c' else 2):return f
        if a in ('c','d') and b=='j':return (a,0,l%(2 if a=='c' else 3))
        return E[zero]
    return np.array([[idx[mul(e,f)] for f in E] for e in E],dtype=np.int64)

# Construct all metadata from the given table, not from its band labels.
def meta(T):
    L=[frozenset(T[:,i]) for i in range(n)];R=[frozenset(T[i,:]) for i in range(n)]
    J=[frozenset(T[list(L[i]),:].flat) for i in range(n)]
    Q=T.copy(); Q[np.isin(Q,list(K))]=zero
    return L,R,J,Q

def audit(mode,mask):
    T=make(mode,mask); L,R,J,Q=meta(T)
    assert np.all(T[0,:]==np.arange(n)) and np.all(T[:,0]==np.arange(n))
    for i in range(n):assert np.array_equal(T[T[i,:,None],np.arange(n)],T[i,T])
    for i in set(range(n))-K:
        assert any(T[a,b]==i for a in range(n) if a!=i for b in range(n) if b!=i)
    # Verify least stabilizer classes, pretests, and target presence.
    targets=[classes['c'],classes['d']]
    for target,source in zip(targets,['a','b']):
        for z in target:
            for side,S in [('left',classes[source]),('right',classes['j'])]:
                stab=[i for i in range(n) if (T[i,z] if side=='left' else T[z,i])==z]
                assert min((J[i] for i in stab),key=len)==J[S[0]]
            assert all(T[T[z,i],z]!=z for i in range(n))
            for i in range(n):
                if J[z]<J[i]:
                    if z in R[i]:assert any(T[i,t]==z for t in target)
                    if z in L[i]:assert any(T[t,i]==z for t in target)
    # S generates exterior, includes all units, H and J and at most half
    # the elements of each degenerate class.  Verify closure in quotient.
    S=set(classes['g']+classes['h']+classes['j']+[classes['a'][0]]+[classes['b'][0],classes['b'][3],classes['b'][4]])
    closure=set(S)
    while True:
        more=closure|{int(Q[x,y]) for x in closure for y in S if Q[x,y]!=zero}
        if more==closure:break
        closure=more
    assert closure==set(range(n))-K
    A=set(classes['a']+classes['b']); reps={R[y]:y for y in classes['j']}; ys=list(reps.values()); q=len(ys)
    Lrep={L[t]:t for t in S}; choices={}
    for x in sorted(A):
        candidates=[(a,t) for a in A if J[a]==J[x] and a!=x for t in S if J[x]<J[t] and Q[a,t]==x]
        assert candidates
        choices[x]=min(candidates,key=lambda at:(0 if at[1]<3 else 1 if at[1] in A else 2,at))
    nexts={}; internal=grouped=external=0
    for x,y in product(sorted(A),ys):
        a,t=choices[x]; z=int(Q[t,y]); key=(x,y)
        if z!=zero:
            assert J[z]<=J[y]
            nexts[key]=(a,reps[R[z]]) if J[z]==J[y] else None
            internal+=nexts[key] is not None
        elif t in A:
            nexts[key]=(t,y);grouped+=1
        else:
            nexts[key]=('exit',Lrep[L[t]],y);external+=1
        assert nexts[key]!=key
    exits={s[1:] for s in nexts.values() if s and s[0]=='exit'}
    cycles=set()
    for start in nexts:
        path=[];pos={};cur=start
        while cur in nexts and cur not in pos:
            pos[cur]=len(path);path.append(cur);cur=nexts[cur]
        if cur in pos:cycles.add(min(path[pos[cur]:]))
    queries=exits|cycles
    H=len({L[t] for t in S-A if t>=3})
    assert 2*len(queries)<=len(A)*q+len(exits)<=len(A)*q+H*q
    for target in targets:
        seen=any(T[x,y] in target for x,y in nexts)
        got=any(T[x,y] in target for x,y in queries)
        assert seen==got
    assert len(queries)<=len(A)*q
    return (L,R,J,Q), (len(nexts),len(queries),internal,grouped,external,len(exits),len(cycles))

counts=np.zeros(7,dtype=np.int64)
for mode in ('trivial','mixed','cyclic'):
    base=None
    for mask in range(4):
        data,c=audit(mode,mask); counts+=c
        if base is None:base=data
        else:assert data[:3]==base[:3] and np.array_equal(data[3],base[3])
        print(mode,mask,c)
checks=0
# exact scalar envelopes; P and S here represent rational mass units
for X in range(61):
    for P in range(X+1):
        for twiceS in range(P,121):
            # H <= S-P/2; scale both sides by 4
            Q4=min(4*P,P+twiceS)
            assert 15*max(0,5*Q4-18*P)<=5*twiceS*2
            assert 3*(Q4+2*(X-P))<=6*X+2*twiceS
            checks+=1
print('PASS',dict(order=n,tables=12,triples=12*n**3,totals=counts.tolist(),scalar_checks=checks))
