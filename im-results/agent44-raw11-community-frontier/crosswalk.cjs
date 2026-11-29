const fs = require('node:fs');
const path = require('node:path');
const route = JSON.parse(fs.readFileSync(path.join(__dirname,'../agent47-raw11-adapter/raw11-route.json')));
const community = JSON.parse(fs.readFileSync(path.join(__dirname,'../agent19-hard-root-crosswalk/community-input-index.json')));
const qr=new Set([26,34,39,44,46,48,52,33,49,51,136,137,139,144,145,146,147,152,153,155,...Array.from({length:25},(_,i)=>i),29,31,32,36,38,40,42,43,54,59,61,63,65,67,69,71,79,84,96,97,99,100,101,103,104,105,107,109,111,116,117,119,123,124,125,25,27,30,35,37,41,45,47,50,28,156,53]);
const ex=new Set([...Array.from({length:41},(_,i)=>85+i),135,136,138,139,141,126,127,128,129,130,137,84,131,133,134,132,140,29,66,55,61,68,69,77,79,24,40,41,52,28,0,2,18,26,30,36,38,58,60,62,70,76]);
const slots=t=>t.replaceAll('_','').match(/.{3}/g);
const roots=[...route.targets.map((t,i)=>({kind:'q',i,t,s:slots(t),closed:qr.has(i)})),...route.extra.map((t,i)=>({kind:'e',i,t,s:slots(t),closed:ex.has(i)}))];
const states='ABCDEF';
function* perms(xs){if(!xs.length){yield [];return}for(let i=0;i<xs.length;i++)for(const p of perms(xs.filter((_,j)=>j!==i)))yield [xs[i],...p]}
const ps=[...perms([1,2,3,4,5])].map(p=>[0,...p]);
function rename(s,p){const o=Array(12);for(let q=0;q<6;q++)for(let b=0;b<2;b++){const x=s[2*q+b];o[2*p[q]+b]=x==='---'?x:x.slice(0,2)+states[p[states.indexOf(x[2])]]}return o}
function extendsP(s,p){return p.every((x,i)=>x==='---'||s[i]===x)}
const hits=[];
for(const g of community.groups)for(const l of g.literals){const matches=[];for(const p of ps){const t=rename(slots(l.table),p);if(!extendsP(t,slots(route.root)))continue;for(const x of roots)if(extendsP(t,x.s))matches.push({parent:x.kind+x.i,closed:x.closed,permutation:p.map(i=>states[i]).join(''),normalized:t.join('').match(/.{6}/g).join('_'),parentTable:x.t})}if(matches.length)hits.push({group:g.group_id,literal:l.literal_index,table:l.table,pending:!!g.pending_overlay,matches})}
console.log(JSON.stringify({routeParents:roots.length,open:roots.filter(x=>!x.closed).length,groups:community.groups.length,hits},null,2));
