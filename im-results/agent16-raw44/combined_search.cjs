// Untrusted candidate search; exact source generator verifies all outcomes.
const fs=require('fs'),s=require('./canonical_search.cjs'),p=require('./search_symbolic_pumps.cjs'),f=require('./search_far.cjs');
const child=process.argv[2],opt=JSON.parse(process.argv[3]||'{}'),d=s({b1:'0LA',c1:child});
const W={pump:[],far:[],deep:[],counter:[],cycle:[],last:[]},miss=[];
function save(){fs.writeFileSync('0LA-'+child+'-candidate-witnesses.json',JSON.stringify(W)+'\n');fs.writeFileSync('0LA-'+child+'-unresolved.json',JSON.stringify(miss)+'\n')}
for(let i=0;i<d.hard.length;i++){let [t,h]=d.hard[i],m=t.replaceAll('_','').match(/.../g).map(s.enc),w=p.witness(i,t,opt);if(w){W.pump.push(w);continue}let r=s.run(m,15000,2500);if(r[0]==='c'){W.cycle.push([i,t,...r.slice(1)]);continue}if(r[0]==='h'&&h===1){W.last.push([i,t,...r.slice(1)]);continue}let z=f.exhaustive(t,5);if(z){W.far.push([i,t,...z]);continue}let ok=false;for(let k=9;k<=14;k++){let r=s.ngram(m,k,300000);if(r.ok){W.deep.push([i,t,k]);ok=true;break}if(r.over)break}if(!ok){miss.push([i,t,h]);console.log('MISS',i,t,h)}if(i%10===0)save()}
save();console.log(JSON.stringify({child,counts:Object.fromEntries(Object.entries(W).map(([k,v])=>[k,v.length])),miss:miss.length,stats:d.stats,mass:d.mass}));
