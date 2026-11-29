// Deterministically reconstruct complete 0RE/1RE banks, retaining exceptional witnesses.
const fs=require('fs'),path=require('path'),cp=require('child_process');
const child=process.argv[2];if(!['0RE','1RE'].includes(child))throw Error('expected 0RE or 1RE');
process.chdir(__dirname);
cp.execFileSync(process.execPath,['combined_search.cjs',child],{stdio:'inherit'});
const pre='0LA-'+child,bank=JSON.parse(fs.readFileSync(pre+'-candidate-witnesses.json')),miss=JSON.parse(fs.readFileSync(pre+'-unresolved.json')),extra=JSON.parse(fs.readFileSync(pre+'-exceptions.json'));
const residual=new Map(miss.map(([i,t])=>[i,t]));
for(const [k,arr] of Object.entries(extra))for(const x of arr){if(residual.get(x[0])!==x[1])throw Error('exception mismatch '+x[0]);residual.delete(x[0]);bank[k].push(x)}
if(residual.size)throw Error('uncovered residuals '+JSON.stringify([...residual]));
fs.writeFileSync(pre+'-complete-witnesses.json',JSON.stringify(bank)+'\n');
console.log('Complete witness bank',pre+'-complete-witnesses.json',Object.fromEntries(Object.entries(bank).map(([k,v])=>[k,v.length])));
