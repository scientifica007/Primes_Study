// Run with node generative/experiments/gp-s03-audit.js
function audit(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const stats={world_record_pairs:0,truthful_record_pairs:0,record_fibers:0,ambiguous_record_fibers:0,epistemic_observations:0,strict_information_gains:0,unchanged_information:0,independence_cases:0};
 const states=[];for(let w=0;w<2;w++)for(let r=0;r<2;r++)states.push({w,r});
 const fibers=new Map();
 for(const a of states)for(const b of states){
  stats.world_record_pairs++;
  const build=!a.w&&!!b.w,record=!a.r&&!!b.r;
  if(a.w===b.w)check(!build,"world unchanged");
  if(a.r===b.r)check(!record,"record unchanged");
  if(a.r>a.w||b.r>b.w)continue;
  stats.truthful_record_pairs++;
  const k=`${a.r},${b.r}`;if(!fibers.has(k))fibers.set(k,new Set());fibers.get(k).add(build);
 }
 stats.record_fibers=fibers.size;stats.ambiguous_record_fibers=[...fibers.values()].filter(s=>s.size>1).length;
 check(fibers.get("0,1").size===2,"same truthful records");
 const W=[0,1,2], full=7;
 for(let w of W)for(let B=1;B<=full;B++)if(B&(1<<w))for(let code=0;code<27;code++){
  const f=[code%3,Math.floor(code/3)%3,Math.floor(code/9)];
  let post=0;for(let v of W)if((B&(1<<v))&&f[v]===f[w])post|=1<<v;
  check((post&B)===post&&(post&(1<<w)),"factual narrowing");
  check((post===B)===W.every(v=>!(B&(1<<v))||f[v]===f[w]),"strict iff nonconstant on B");
  stats.epistemic_observations++;
  if(post!==B)stats.strict_information_gains++;else stats.unchanged_information++;
 }
 // Explicit independent world/knowledge transition examples. B is set of possible bit-valued worlds.
 const cases=[{w:1,B:3,v:1,C:2,build:false,gain:true},{w:0,B:1,v:1,C:3,build:true,gain:false},{w:0,B:3,v:1,C:2,build:true,gain:true},{w:1,B:2,v:1,C:2,build:false,gain:false}];
 for(const x of cases){check(!!(x.B&(1<<x.w))&&!!(x.C&(1<<x.v)),"factivity");check((!x.w&&!!x.v)===x.build,"construction");check((x.B!==2&&x.C===2)===x.gain,"gain knowledge p");stats.independence_cases++}
 return stats;
}
console.log(JSON.stringify(audit(),null,2));
