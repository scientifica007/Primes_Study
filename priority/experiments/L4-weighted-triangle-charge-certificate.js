'use strict';
// P03 v1.16: exact certificate for the continuous relaxed bound.
// This does not enumerate monoids or certify the algebraic localization lemmas.
const assert = require('node:assert/strict');
const B=200n, q=925n;
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
let visited=0,accepted=0,excluded=0,deepest=0,triangleChecks=0;
// The six plan weights, scaled by 20, imply c=10*w/d <= min(1,2*d/(d+6))
// after clipping; area >=6 is automatic. Artificial edges have area >=9.
const sizes=[2,3,4,6,8,9], weights=[2,2,2,4,5,5];
for(let d=1;d<=9;d++){
  const w=weights.reduce((s,v,i)=>s+(sizes[i]<=d?v:0),0);
  const cn=BigInt(Math.min(w,2*d)),cd=BigInt(2*d);
  assert(cn<=cd && cn*BigInt(d+6)<=2n*BigInt(d)*cd);
  triangleChecks++;
}
// Check the obstruction to the naive one-vertex surcharge.
// lambda=1,rho=2,l=5,r=10,N=50, a=b=10; p=q=1.
assert.equal(50*(1+1-1),50);assert(50>10+10);
// Each box is [a/D,(a+1)/D] x [b/D,(b+1)/D].
// Upper bounds use only exact rational endpoint substitutions.
function upper(a,b,D){
  const u=a+1n,v=b+1n,R=D-a-b,T=min(D,u+v), P=max(u,v), Q=min(u,v);
  const D2=D*D, den=1440n*B*B*q*D2;
  const H=min((D2+R*R-2n*a*b)*(den/(2n*B*D2))+den/(2n*B*B),den/B);
  // Upper bounds on y*(r/18-x/30+y/(9B)) and its dual.
  // Positive parts are taken before multiplying by the upper multiplier.
  const right=v*max(0n,5n*B*R-3n*B*a+10n*v)*(den/(90n*B*D2));
  const left=u*max(0n,5n*B*R-3n*B*b+10n*u)*(den/(90n*B*D2));
  const correction=max(right,left);
  const delta=min(u*v*(den/(90n*D2)),correction);
  const W=6n*q*R+5n*D;
  const graph=max(T*W,6n*q*u*v+W*P)*(den/(60n*q*D2));
  const excess=min(T*R*(den/(90n*D2)),(B-1n)*(den/(160n*q)));
  const newBound=H+graph+delta+excess;
  const main=min(u*v*(den/(9n*D2)),u*v*(den/(10n*D2))+correction);
  const mixed=min(T*R*(den/(9n*D2)),(B-1n)*(B*(P+R)+2n*Q)*(den/(20n*q*B*D)));
  const oldBound=H+main+mixed;
  return [min(newBound,oldBound),den];
}
function cover(a,b,D,depth){
  visited++;deepest=Math.max(deepest,depth);
  if(a+b>D){excluded++;return;}
  const [num,den]=upper(a,b,D);
  if(num*1000000n<=27720n*den){accepted++;return;}
  assert(depth<22,`uncertified box ${a},${b},${D}`);
  for(let i=0n;i<2n;i++)for(let j=0n;j<2n;j++)cover(2n*a+i,2n*b+j,2n*D,depth+1);
}
cover(0n,0n,1n,0);
assert.equal(visited,1+4*(visited-accepted-excluded));
const gammaNum=(20n*q-11n)**2n,gammaDen=36n*(20n*q)**2n;
assert(27720n*gammaDen<1000000n*gammaNum);
const oldQ=1975n,oldNum=(20n*oldQ-11n)**2n,oldDen=36n*(20n*oldQ)**2n;
assert(gammaNum*oldDen<oldNum*gammaDen);
assert(36n*gammaNum<gammaDen);
console.log(JSON.stringify({B:Number(B),q:Number(q),visited,accepted,excluded,deepest,triangleChecks,certifiedBound:'27720/1000000',gamma:`${gammaNum}/${gammaDen}`,status:'PASS'},null,2));
