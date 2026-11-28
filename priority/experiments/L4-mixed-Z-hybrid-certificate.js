'use strict';
// Exact dyadic-box certificate. No floating point enters comparisons.
const assert = require('node:assert/strict');
const B=190n, q=1975n;
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
let visited=0, accepted=0, skipped=0, deepest=0;
// Each box: a/D <= x <= (a+1)/D, b/D <= y <= (b+1)/D.
// The feasible triangle x+y<=1 is covered, with r=1-x-y.
// Common denominator 180 B^2 q D^2.
function upper(a,b,D){
  const u=a+1n,v=b+1n,R=D-a-b;
  const den=180n*B*B*q*D*D;
  const H=90n*B*q*(D*D+R*R-2n*a*b)+90n*q*D*D;
  const raw=20n*B*B*q*u*v;
  const base=18n*B*B*q*u*v;
  const right=10n*B*B*q*v*R-6n*B*B*q*v*a+20n*B*q*v*v;
  const left=10n*B*B*q*u*R-6n*B*B*q*u*b+20n*B*q*u*u;
  const main=min(raw,base+max(0n,max(right,left)));
  const direct=20n*B*B*q*min(D,u+v)*R;
  const sweep=9n*B*B*(B-1n)*D*(max(u,v)+R)+18n*B*(B-1n)*D*min(u,v);
  return [H+main+min(direct,sweep),den];
}
// For a correction with a negative bracket, replace by zero before taking max;
// with a positive bracket, both factors are bounded above by their box maxima.
function cover(a,b,D,depth){
  visited++;deepest=Math.max(deepest,depth);
  if(a+b>D){skipped++;return;}
  const [num,den]=upper(a,b,D);
  if(num*1000000n<=27760n*den){accepted++;return;}
  assert(depth<18,`uncertified box: ${a},${b},${D}`);
  for(let i=0n;i<2n;i++)for(let j=0n;j<2n;j++)cover(2n*a+i,2n*b+j,2n*D,depth+1);
}
// Check every feasible subset of the six small coordinates for every area < 10.
const sizes=[2,3,4,6,8,9], weights=[2,2,2,4,5,5]; // denominator 20
assert.equal(weights.reduce((a,b)=>a+b,0),20);
let weightCases=0, exceptionalCases=0;
for(let l=1;l<=9;l++)for(let r=1;l*r<=9;r++){
  const possible=sizes.map(s=>{
    for(let lc=1;lc<=l;lc++)for(let rc=1;rc<=r;rc++)
      if((lc*rc)%s===0){const hc=lc*rc/s;if(lc%hc===0&&rc%hc===0)return true;}
    return false;
  });
  for(let mask=1;mask<64;mask++){
    if(sizes.some((s,i)=>(mask>>i&1)&&!possible[i]))continue;
    let w=0,t=0;
    for(let i=0;i<6;i++)if(mask>>i&1){w+=weights[i];t+=sizes[i];}
    assert(w<=t); // 20 w_actual <= t
    assert(9*w<=20*l*r);
    if(10*w>20*l*r){
      assert((l===1&&r===9)||(l===9&&r===1));
      assert.equal(mask,63);assert.equal(t,32);exceptionalCases++;
    }
    weightCases++;
  }
}
cover(0n,0n,1n,0);
assert.equal(visited,1+4*(visited-accepted-skipped));
const gammaNum=(20n*q-11n)**2n,gammaDen=36n*(20n*q)**2n;
assert(27760n*gammaDen<1000000n*gammaNum);
assert(36n*gammaNum<gammaDen);
const oldQ=7500n,oldNum=(2n*oldQ-1n)**2n,oldDen=144n*oldQ*oldQ;
assert(gammaNum*oldDen<oldNum*gammaDen);
console.log(JSON.stringify({B:Number(B),q:Number(q),visited,accepted,skipped,deepest,weightCases,exceptionalCases,certifiedBound:'27760/1000000',gamma:`${gammaNum}/${gammaDen}`,status:'PASS'},null,2));
