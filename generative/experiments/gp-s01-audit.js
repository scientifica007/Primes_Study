// GP-S01: run with node generative/experiments/gp-s01-audit.js
function audit(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const subsets=n=>Array.from({length:2**n},(_,i)=>i);
 const reach=(rules,seed)=>{let s=seed;while(true){let t=s;for(const [a,b] of rules)if((a&s)===a)t|=b;if(t===s)return s;s=t;}};
 const stats={systems:0,class_tests:0,seed_tests:0,disjoint_type_tests:0,strict_class_counterexamples:0,arithmetic_targets:0};
 for(const n of [2,3]){
  const all=(1<<n)-1, possible=[];
  for(const a of subsets(n))if(n===2||a===0||(a&(a-1))===0)for(let i=0;i<n;i++)possible.push([a,1<<i]);
  for(const code of subsets(possible.length)){
   const rules=possible.filter((_,i)=>code&(1<<i));stats.systems++;
   for(let C=1;C<=all;C++){
    const any=rules.some(([a,b])=>Boolean(b&C));
    const external=rules.some(([a,b])=>!(a&C)&&Boolean(b&C));
    const selfDependent=any&&!external, absent=!any;
    assert((!external)===(selfDependent||absent),"partition");
    assert(!(selfDependent&&absent),"disjoint partition");
    assert((!external)===!(reach(rules,all^C)&C),"first occurrence");
    const everyGenerator=subsets(n).filter(seed=>reach(rules,seed)===all).every(seed=>Boolean(seed&C));
    assert(external||everyGenerator,"all generators implication");
    if((C&(C-1))===0)assert(everyGenerator===!external,"singleton equivalence");
    if(external&&everyGenerator)stats.strict_class_counterexamples++;
    stats.class_tests++;
    for(const seed of subsets(n))if(!(seed&C)){
     if(!external)assert(!(reach(rules,seed)&C),"seed implication");
     stats.seed_tests++;
    }
    if(rules.every(([a,b])=>!(a&C)||!(b&C))){
     assert(external===any,"disjoint type range");stats.disjoint_type_tests++;
    }
   }
  }
 }
 for(let x=1;x<=100;x++){
  const divisors=Array.from({length:x},(_,i)=>i+1).filter(a=>x%a===0);
  const typed=divisors.some(a=>a!==x);
  const untyped=divisors.some(a=>a!==x&&x/a!==x);
  const prime=x>=2&&divisors.length===2;
  assert(typed===(x>1),"length");
  assert(untyped===!(x===1||prime),"numeric");
  assert(1*x===x,"area witness");
  assert((x%2===0)===divisors.some(a=>a%2===0),"even sides");
  const y=x+1;assert(x+y-y===x&&x+y!==x&&y!==x,"reverse additive orientation");
  stats.arithmetic_targets++;
 }
 assert(stats.strict_class_counterexamples>0,"strictness");
 return stats;
}
console.log(JSON.stringify(audit(), null, 2));
