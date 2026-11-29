#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),ROOT=process.cwd(),L="ABCDEF";
const F={manifest:"im-results/agent13-roster-convergence/canonical-124.json",audit:"im-results/agent50-raw47-canonical41/canonical40-raw-index-audit.json",index:"im-results/agent19-hard-root-crosswalk/community-input-index.json"};
const P={manifest:"3a131a18edd89b56eb5e61edf9fb52ce8e2a0f73",audit:"cff29b7847e7c45174af54e08fb31b864e989261",index:"907d23fc05411817eaa80a60fe53a8577eb37d53"};
function assert(x,m){if(!x)throw Error(m);}
function blobSha(b){return crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex");}
function readPinned(rel,expected){const b=fs.readFileSync(path.join(ROOT,rel));assert(blobSha(b)===expected,"Pinned blob mismatch: "+rel);return b.toString("utf8");}
const manifest=JSON.parse(readPinned(F.manifest,P.manifest));
const audit=JSON.parse(readPinned(F.audit,P.audit));
const index=JSON.parse(readPinned(F.index,P.index));
for(const source of index.sources)readPinned(source.path,source.git_blob_sha);
const raw40=audit.canonical40;
const raw37=raw40.filter(x=>![39,112,47].includes(x.raw));
const byRaw=new Map(manifest.entries.map(x=>[x.raw_residual_index,x]));
const roster=raw37.map(r=>{
  const e=byRaw.get(r.raw);
  assert(e,"Missing canonical-124 entry for Raw"+r.raw);
  const table=r.table.split("_").map(x=>x==="---"?null:x);
  assert(JSON.stringify(table)===JSON.stringify(e.table),"Table mismatch for Raw"+r.raw);
  return e;
});
function canonical(e){
  let cut=2;
  for(const a of e.address){
    const d=L.indexOf(a.move[2]);
    if(d>cut)return false;
    cut=Math.max(cut,d+1);
  }
  return true;
}
assert(audit.status==="manifest-reconstructed; not kernel-certified roster identity","Audit status changed");
assert(raw40.length===40&&roster.length===37&&roster.every(canonical),"Canonical37 reconstruction failed");
function permutations(s){
  return s.length?[...s].flatMap((x,i)=>permutations(s.slice(0,i)+s.slice(i+1)).map(y=>x+y)):[""];
}
const PERMS=permutations("CDEF").map(x=>"AB"+x);
function parseTable(s){
  const c=s.replaceAll("_","");
  assert(c.length===36,"Invalid literal length: "+s);
  return c.match(/.{3}/g).map(x=>x==="---"||x[2]==="Z"?"H":x);
}
function rename(t,p){
  const out=Array(12);
  for(let q=0;q<6;q++)for(let b=0;b<2;b++){
    const m=t[2*q+b];
    out[2*L.indexOf(p[q])+b]=m==="H"?"H":m.slice(0,2)+p[L.indexOf(m[2])];
  }
  return out;
}
function simulateAddress(t,need){
  let q=0,h=0,steps=0;
  const tape=new Set(),slots=new Set(),path=[],seen=new Set();
  while(path.length<need&&steps<10000){
    const b=Number(tape.has(h)),i=2*q+b,m=t[i];
    if(m==="H")return{status:"halt-before-address",steps,path};
    if(!slots.has(i)){slots.add(i);path.push({t:steps,slot:L[q]+b,move:m});}
    if(m[0]==="1")tape.add(h);else tape.delete(h);
    h+=m[1]==="R"?1:-1;q=L.indexOf(m[2]);steps++;
    const key=q+"|"+h+"|"+[...tape].sort((a,b)=>a-b).join(",");
    if(seen.has(key))return{status:"cycle-before-address",steps,path};
    seen.add(key);
  }
  return{status:path.length>=need?"address-reached":"step-limit",steps,path};
}
function sameAddress(path,address){
  const got=path.slice(1,address.length+1);
  return got.length===address.length&&got.every((x,i)=>x.slot===address[i].slot&&x.move===address[i].move);
}
function fullFirstUse(t){
  let q=0,h=0,steps=0;
  const tape=new Set(),slots=new Set(),path=[],seen=new Set();
  while(path.length<11&&steps<10000){
    const b=Number(tape.has(h)),i=2*q+b,m=t[i];
    if(m==="H")return{status:"halts-before-11",steps,path};
    if(!slots.has(i)){slots.add(i);path.push({t:steps,slot:L[q]+b,move:m});}
    if(m[0]==="1")tape.add(h);else tape.delete(h);
    h+=m[1]==="R"?1:-1;q=L.indexOf(m[2]);steps++;
    const key=q+"|"+h+"|"+[...tape].sort((a,b)=>a-b).join(",");
    if(seen.has(key))return{status:"cycles-before-11",steps,path};
    seen.add(key);
  }
  return{status:path.length===11?"all-11-ordinary-rows-queried":"step-limit",steps,path};
}
function maxDelay(t){
  const delays=[];
  for(let s=0;s<6;s++){
    let v=s,d=0;const seen=new Set();
    while(v!==0&&!seen.has(v)){
      seen.add(v);const m=t[2*v];
      if(m==="H"||m[0]!=="0")break;
      v=L.indexOf(m[2]);d++;
    }
    if(v===0)delays.push(d);
  }
  return Math.max(0,...delays);
}
const parentCounts=new Map(),groups=[];
let permutationChecks=0,matched=0,ambiguous=0,unmatched=0,tableOnly=0;
let tableCompatiblePairs=0,addressRejectedPairs=0,addressIncomplete=0;
const fullTraceStatusCounts={};
for(const g of index.groups){
  const literalRoutes=[];
  for(const literal of g.literals){
    const machine=parseTable(literal.table),tableMatches=[];
    for(const p of PERMS){
      permutationChecks++;
      const transformed=rename(machine,p);
      for(const entry of roster){
        if(entry.table.every((m,i)=>m===null||m===transformed[i])){
          tableMatches.push({entry,permutation:p,transformed});
          tableCompatiblePairs++;
        }
      }
    }
    const cache=new Map(),good=[],rejected=[];
    for(const candidate of tableMatches){
      if(!cache.has(candidate.permutation)){
        const need=Math.max(...tableMatches.filter(x=>x.permutation===candidate.permutation).map(x=>x.entry.address.length+1));
        cache.set(candidate.permutation,simulateAddress(candidate.transformed,need));
      }
      const simulation=cache.get(candidate.permutation);
      if(simulation.status==="step-limit")addressIncomplete++;
      if((simulation.status==="address-reached"||simulation.status==="step-limit")&&sameAddress(simulation.path,candidate.entry.address)){
        good.push({raw:candidate.entry.raw_residual_index,canonical_index:candidate.entry.canonical_index,permutation:candidate.permutation,address:candidate.entry.address,path:simulation.path.slice(0,candidate.entry.address.length+1)});
      }else{
        addressRejectedPairs++;
        rejected.push({raw:candidate.entry.raw_residual_index,canonical_index:candidate.entry.canonical_index,permutation:candidate.permutation,reason:simulation.status==="address-reached"?"address-mismatch":simulation.status});
      }
    }
    const grouped=new Map();
    for(const x of good){if(!grouped.has(x.raw))grouped.set(x.raw,[]);grouped.get(x.raw).push(x);}
    const candidates=[...grouped.entries()].map(([raw,xs])=>({
      raw:Number(raw),canonical_index:xs[0].canonical_index,
      permutation_witnesses:xs.map(x=>x.permutation),address:xs[0].address,path_witness:xs[0].path
    })).sort((a,b)=>a.raw-b.raw);
    const status=candidates.length===1?"unique":candidates.length>1?"ambiguous":tableMatches.length?"table-compatible-no-address":"unmatched";
    if(status==="unique")matched++;
    else if(status==="ambiguous")ambiguous++;
    else if(status==="table-compatible-no-address")tableOnly++;
    else unmatched++;
    for(const c of candidates)parentCounts.set(c.raw,(parentCounts.get(c.raw)||0)+1);
    const trace=fullFirstUse(machine);
    fullTraceStatusCounts[trace.status]=(fullTraceStatusCounts[trace.status]||0)+1;
    const haltSlots=machine.flatMap((m,i)=>m==="H"?[L[Math.floor(i/2)]+(i%2)]:[]);
    literalRoutes.push({
      literal_index:literal.literal_index,table:literal.table,status,
      table_compatible_pairs:tableMatches.length,
      table_compatible_raw_ids:[...new Set(tableMatches.map(x=>x.entry.raw_residual_index))].sort((a,b)=>a-b),
      address_matched_candidates:candidates,address_rejected_pairs:rejected,
      first_use_trace:{
        status:trace.status,steps:trace.steps,first_use:trace.path,
        ordinary_rows_first_queried:trace.path.length,last_ordinary_first_query:trace.path.at(-1)?.t??null,
        halt_slots:haltSlots,halt_slot:haltSlots.length===1?haltSlots[0]:null,
        max_blank_delay_surcharge:maxDelay(machine)
      }
    });
  }
  const parents=[...new Set(literalRoutes.flatMap(x=>x.address_matched_candidates.map(c=>c.raw)))].sort((a,b)=>a-b);
  groups.push({
    group_id:g.group_id,representative_index:g.representative_index,representative:g.representative,
    literal_count:g.literal_count,parent_candidates:parents,spans_multiple_parents:parents.length>1,
    unique_literal_routes:literalRoutes.filter(x=>x.status==="unique").length,
    ambiguous_literal_routes:literalRoutes.filter(x=>x.status==="ambiguous").length,
    unmatched_literal_routes:literalRoutes.filter(x=>x.status==="unmatched"||x.status==="table-compatible-no-address").length,
    pending_overlay:g.pending_overlay,literals:literalRoutes
  });
}
const expected=[
["H024",1,10,22,0,6],["H104",1,10,77,1,6],["H104",2,10,58,0,6],["H104",3,9,97,0,6],
["H104",4,140,54,0,2],["H104",5,134,16,0,1],["H170",1,9,38,0,6],["H208",1,139,271,0,2],
["H208",2,8,330,0,6],["H247",1,8,39,0,6],["H272",1,133,19,1,1],["H336",1,9,196,0,6],
["H378",1,9,50,1,6],["H378",2,9,40,1,6],["H485",1,11,124,1,6],["H485",2,9,21,0,6],
["H485",3,11,32,1,6],["H485",4,10,25,0,6],["H485",5,11,123,1,6],["H485",6,9,25,1,6],
["H485",7,11,124,1,6]
];
const pending=[];
for(const g of groups.filter(x=>x.pending_overlay))for(const literal of g.literals){
  const c=literal.address_matched_candidates[0];
  pending.push({group:g.group_id,literal:literal.literal_index,raw:c?.raw,last:literal.first_use_trace.last_ordinary_first_query,delay:literal.first_use_trace.max_blank_delay_surcharge,permutations:c?.permutation_witnesses.length});
}
const mismatch=expected.filter((e,i)=>{
  const a=pending[i];
  return !a||a.group!==e[0]||a.literal!==e[1]||a.raw!==e[2]||a.last!==e[3]||a.delay!==e[4]||a.permutations!==e[5];
});
assert(!mismatch.length&&matched===1094&&!ambiguous&&!unmatched&&!tableOnly&&!addressIncomplete,"Routing regression failed: "+JSON.stringify(mismatch));
const distribution=[...parentCounts.entries()].map(([raw,n])=>({raw:Number(raw),literal_views:n})).sort((a,b)=>a.raw-b.raw);
const reached=new Set(distribution.map(x=>x.raw));
const noViews=roster.filter(e=>!reached.has(e.raw_residual_index)).map(e=>e.raw_residual_index);
const spanning=groups.filter(g=>g.spans_multiple_parents);
const h081=groups.find(g=>g.group_id==="H081").literals.find(l=>l.literal_index===2);
assert(h081.address_matched_candidates[0].raw===132,"H081 Raw132 regression failed");
const summary={
  representative_groups:groups.length,literal_views:groups.reduce((n,g)=>n+g.literal_count,0),
  a_b_fixed_permutations_per_literal:24,permutation_checks:permutationChecks,
  unique_address_matched_literal_views:matched,ambiguous_literal_views:ambiguous,unmatched_literal_views:unmatched,
  table_compatible_but_address_unmatched_literal_views:tableOnly,table_compatible_pairs:tableCompatiblePairs,
  address_rejected_pairs:addressRejectedPairs,address_step_limit_pairs:addressIncomplete,
  address_prefix_checks_all_complete:addressIncomplete===0,maximum_parent_address_length:Math.max(...roster.map(e=>e.address.length)),
  distinct_parent_rows_reached:distribution.length,parent_rows_without_community_literal_views:noViews.length,
  groups_spanning_multiple_parent_rows:spanning.length,full_11_ordinary_row_trace_status_counts:fullTraceStatusCounts,
  full_11_ordinary_row_traces_incomplete:Object.entries(fullTraceStatusCounts).filter(([k])=>k!=="all-11-ordinary-rows-queried").reduce((n,[,v])=>n+v,0),
  pending_overlay_literal_views:pending.length,pending_overlay_crosscheck:"Exact match for all 21 views against 29-Nov 19:15 advisory handoff"
};
const output={
  schema:"bb6-community-canonical37-advisory-crosswalk/v1",
  status:"advisory computational routing only; reconstructed roster, not kernel-certified membership",
  generated_at:new Date().toISOString(),
  sources:{
    canonical124:{path:F.manifest,git_blob_sha:P.manifest},
    canonical40_audit:{path:F.audit,git_blob_sha:P.audit,status:audit.status},
    community_input_index:{path:F.index,git_blob_sha:P.index},
    community_sources:index.sources,
    accepted_lineage_removals:[
      {raw:39,stage:"Canonical39",run_id:"46129131784"},
      {raw:112,stage:"Canonical38",run_id:"46150267242"},
      {raw:47,stage:"Canonical37",run_id:"46246553619"}
    ],
    fixed_score_interface:{
      theorem:"BB6.Agent29Raw47AfterRaw112.exact_at_champion_score",run_id:"46246553619",
      artifact_id:"15305570471",status:"source accepted; conditional on Covers for all 37 retained representatives"
    }
  },
  method:{
    roster_reconstruction:"Take 40 rows in pinned reconstructed Canonical40 audit and remove Raw39/112/47; cross-check tables against canonical-124.json and retain historical addresses.",
    permutation_rule:"All 24 permutations of C,D,E,F with A/B fixed.",
    match_rule:"Pointwise partial-parent compatibility and exact ordered first-use address after A0.",
    address_simulation:"Absolute blank tape; 10,000 ordinary-transition ceiling. Every address prefix completed; maximum address length four.",
    full_trace_simulation:"First-use queries until all 11 ordinary rows are queried, halt/cycle or 10,000 transitions; incomplete traces are not nonhalting claims.",
    delay_rule:"Maximum finite zero-writing predecessor-chain delay to A; not a halt-time estimate.",
    evidence_boundary:"No theorem, authenticated membership, machine verdict, primitive score bound, parent Cover or global decrement follows."
  },
  reconstructed_roster:{
    count:roster.length,raw_ids:roster.map(e=>e.raw_residual_index),
    rows:roster.map(e=>({raw:e.raw_residual_index,canonical_index:e.canonical_index,table:e.table,address:e.address}))
  },
  summary,parent_distribution:distribution,parent_rows_without_community_literal_views:noViews,
  groups_spanning_parent_rows:spanning.map(g=>({group_id:g.group_id,literal_count:g.literal_count,parent_candidates:g.parent_candidates})),
  special_queries:{
    H081_literal_2:{
      exact_table:h081.table,status:h081.status,raw_parent_candidate:132,
      canonical_index:h081.address_matched_candidates[0].canonical_index,
      permutation_witnesses:h081.address_matched_candidates[0].permutation_witnesses,
      address:h081.address_matched_candidates[0].address,path_witness:h081.address_matched_candidates[0].path_witness,
      halt_slots:h081.first_use_trace.halt_slots,
      last_ordinary_first_query:h081.first_use_trace.last_ordinary_first_query,
      max_blank_delay_surcharge:h081.first_use_trace.max_blank_delay_surcharge,
      interpretation:"C1=halt sibling of Raw132 C1-open child; not one of 25 ordinary C1 completions. Its own blank-root verdict/weighted score remains open."
    }
  },
  groups
};
const outputPath=path.join(ROOT,"im-results/agent19-hard-root-crosswalk/community-canonical37-advisory.json");
fs.writeFileSync(outputPath,JSON.stringify(output,null,2)+"\n");
console.log(JSON.stringify({output:outputPath,summary:output.summary,parent_distribution:output.parent_distribution},null,2));
