#!/usr/bin/env python3
"""P03 study 19: exact supplementary audit of the symbolic mass inequalities.
Synthetic mass configurations, not enumeration of monoids. No numerical
certificate is needed for the universal coefficient in Theorem 19.
"""
from fractions import Fraction as F
from math import comb
from hashlib import sha1
from pathlib import Path

mass_checks = dominant = balanced = 0
for C in (9, 12, 20):
    # alpha=(C-1)/(2(C+1)); scale the min terms by 2(C+1).
    for m in range(31):
        for R in range(m+1):
            for U in range(R+1):
                for V in range(R-U+1):
                    for X in range(m-R+1):
                        Y=m-R-X
                        L=U*min(2*(C+1)*X, (C+1)*(X+R)-(C-1)*U)
                        L+=V*min(2*(C+1)*Y, (C+1)*(Y+R)-(C-1)*V)
                        assert 4*(C-1)*L <= (C+1)**2*m*m
                        mass_checks+=1
                        if max(U,V)>=2*min(U,V): dominant+=1
                        else: balanced+=1
    # Equality in the numerical mass inequality, not a monoid construction.
    m=4*(C-1); U=2*(C+1); R=U; X=m-R; V=Y=0
    L=U*min(2*(C+1)*X,(C+1)*(X+R)-(C-1)*U)
    assert 4*(C-1)*L == (C+1)**2*m*m
assert mass_checks == 3*comb(35,5) == dominant+balanced

# [min(P,sigma)-0.9P]_+ <= min(P,sigma)/10, scaled by ten.
residual_checks=0
for P in range(101):
    for sigma in range(101):
        assert max(0,10*min(P,sigma)-9*P)<=min(P,sigma)
        residual_checks+=1

# Worst eta=k-16e at fixed k and small-exception count e.
# n=m+k (omitting units only strengthens the check). Scale the
# square costs by 160 to avoid fractions. Check the mass inflation
# and its density bound separately.
budget_checks=0
for C in (9, 10, 11, 12, 20):
    for m in range(65):
        for k in range(97):
            n=m+k
            for e in range(k//32+1):
                z2=2*m+k-16*e  # twice (m+eta/2) at worst eta
                inflated2=z2+4*C*e
                assert z2*z2+16*m*C*e<=inflated2*inflated2
                assert 8*inflated2<=16*n+(C-12)*k
                budget_checks+=1
old=F(146689,5290000)
new=F(1,40)+F(13,7920)
assert new==F(211,7920)<old<F(1,36)
assert F(1,36)-new==F(1,880)
print(dict(mass_checks=mass_checks,dominant=dominant,balanced=balanced,
           residual_checks=residual_checks,budget_checks=budget_checks,
           equality_examples=3,old=str(old),new=str(new),
           gap=str(F(1,36)-new),gap_improvement=float((F(1,36)-new)/(F(1,36)-old)),
           status='PASS'))
data=Path(__file__).read_bytes()
print('git_blob_sha1='+sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
