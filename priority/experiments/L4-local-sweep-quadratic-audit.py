"""Exact arithmetic certificate for P03, study 18. No monoid enumeration."""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path

B, q = 164, 1150
# delta/n <= 1/q; eta/n <= 20/(11*q)
eps = F(20, 11*q)
cs = (F(0), F(1,2), F(2,3), F(3,4), F(3,5), F(5,6), F(5,7), F(15,16))
for d,c in enumerate(cs,1):
    t=F(9,9+d)
    assert c <= 4*t*(1-t)
for d,c in enumerate(cs+(F(5,6),),1):
    t=F(10,10+d)
    assert c <= 4*t*(1-t)
# one artificial mixed sweep: sufficient charge 2*a/13 <= a/2
assert F(2,13) <= F(1,2)
# exceptional edge: t>=32, t9>=9; using 1 target of each size gives delta=55/2
assert sum((2,3,4,6,8,9))-F(9,2)==F(55,2)
# For arbitrary additional targets all their delta contributions are nonnegative.

def upper(a,b,D):
    x,y=F(a,D),F(b,D)
    u,v=F(a+1,D),F(b+1,D)
    r=1-x-y
    T=min(F(1),u+v)
    P,Q=max(u,v),min(u,v)
    uv=u*v
    H=min((1+r*r-2*x*y)/(2*B)+F(1,2*B*B),F(1,B))
    J=max(F(0),v*max(F(0),r/18-x/30+v/(9*B)),u*max(F(0),r/18-y/30+u/(9*B)))
    W=r+5*eps/9
    graph=max(T*W,uv+W*P,*(c*uv+W*max(P,F(9,9+d)*T) for d,c in enumerate(cs,1)))/10
    Wold=r+5*eps/6
    graph=min(graph,max(T*Wold,uv+Wold*P)/10)
    excess=min(T*r/90,F(B-1,275*q))
    new=H+graph+min(uv/90,J)+excess
    old=H+min(uv/9,uv/10+J)+min(T*r/9,eps*(B-1)*((P+r)/2+Q/B)/10)
    return min(new,old)

threshold=F(277,10000)
gamma=F((q-1)**2,36*q*q)
assert threshold < gamma < F((18500-11)**2,36*18500**2) < F(1,36)
stack=[(0,0,1,0)]
visited=accepted=excluded=deepest=0
while stack:
    a,b,D,depth=stack.pop()
    visited+=1
    deepest=max(deepest,depth)
    if a+b>D:
        excluded+=1
        continue
    if upper(a,b,D)<=threshold:
        accepted+=1
        continue
    assert depth<22, (a,b,D,upper(a,b,D))
    stack.extend((2*a+i,2*b+j,2*D,depth+1) for i in (0,1) for j in (0,1))
assert visited==1+4*(visited-accepted-excluded)
print(dict(B=B,q=q,visited=visited,accepted=accepted,excluded=excluded,deepest=deepest,rate_checks=17,threshold=str(threshold),gamma=str(gamma),status='PASS'))
data=Path(__file__).read_bytes()
print('git_blob_sha1='+sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
