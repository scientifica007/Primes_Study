// Run with node generative/experiments/gp-s02-audit.js
function audit(){
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const sets=n=>Array.from({length:1<<n},(_,i)=>i);
 const bits=(s,n)=>Array.from({length:n},(_,i)=>i).filter(i=>s&(1<<i));
 const cl=(r,s)=>{while(true){let t=s;for(const [a,b] of r)if((a&s)===a)t|=b;if(t===s)return s;s=t}};
 const E=(r,C)=>!r.some(([a,b])=>!(a&C)&&(b&C));
 const partitions=[[0,1,2],[0,0,1],[0,1,0],[0,1,1],[0,0,0]];
 const q=(s,p)=>bits(s,3).reduce((m,i)=>m|(1<<p[i]),0);
 const pre=(s,p)=>p.reduce((m,v,i)=>m|((s&(1<<v))?1<<i:0),0);
 const quotient=(r,p)=>r.map(([a,b])=>[q(a,p),q(b,p)]);
 const counts={rule_systems:0,partition_cases:0,identity_tests:0,seed_tests:0,strict_abstract_reachability:0,union_tests:0,unary_functions:0,congruence_seed_tests:0,coarsening_gains:0,coarsening_losses:0};
 const possible=[];for(const a of [0,1,2,4])for(const b of [1,2,4])possible.push([a,b]);
 for(let code=0;code<1<<possible.length;code++){
  const r=possible.filter((_,i)=>code&(1<<i));counts.rule_systems++;
  for(const C of sets(3))for(const D of sets(3)){
    if(E(r,C)&&E(r,D)){assert(E(r,C|D),"union");counts.union_tests++}
  }
  for(const p of partitions){
    const k=Math.max(...p)+1,qr=quotient(r,p);counts.partition_cases++;
    for(let i=0;i<3;i++){
      const C=pre(1<<p[i],p),coarse=E(qr,1<<p[i]),fine=E(r,1<<i);
      assert(coarse===E(r,C),"identity quotient");
      if(coarse&&!fine)counts.coarsening_gains++;
      if(!coarse&&fine)counts.coarsening_losses++;
      counts.identity_tests++;
    }
    for(const seed of sets(3)){
      const concrete=q(cl(r,seed),p),abstract=cl(qr,q(seed,p));
      assert((concrete&abstract)===concrete,"inclusion");
      let s=pre(q(seed,p),p);while(true){const t=pre(q(cl(r,s),p),p);if(t===s)break;s=t;}
      assert(q(s,p)===abstract,"saturation exact");
      if(concrete!==abstract)counts.strict_abstract_reachability++;
      counts.seed_tests++;
    }
  }
 }
 for(let code=0;code<27;code++){
  const f=[code%3,Math.floor(code/3)%3,Math.floor(code/9)],r=f.map((v,i)=>[1<<i,1<<v]);counts.unary_functions++;
  for(const p of partitions){
   if(![0,1,2].every(i=>[0,1,2].every(j=>p[i]!==p[j]||p[f[i]]===p[f[j]])))continue;
   for(const seed of sets(3)){assert(q(cl(r,seed),p)===cl(quotient(r,p),q(seed,p)),"congruence");counts.congruence_seed_tests++}
  }
 }
 assert(counts.coarsening_gains>0&&counts.coarsening_losses>0&&counts.strict_abstract_reachability>0,"strict witnesses");
 return counts;
}
console.log(JSON.stringify(audit(),null,2));
