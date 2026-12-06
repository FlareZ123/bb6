/* Replace only the failed F22 X03 bank 015 with a smaller checked quotient.
 * All exact table and theorem names remain unchanged. */
const d=require("./discover.cjs"),e=require("./ancestor5.cjs"),g=require("./grouped_far.cjs");
const t="1RB0LF1RC0RA0RD0RA1LE0RD0LA---0LD1RE",spec=["phaseBlocks",4,3,1,2],cert=d.learn(d.parse(t),e.phaseBlocks(...spec.slice(1)),24000);
if(!cert)throw Error("missing cert");
let b=g.emitBank([{i:27,t,spec,cert}],"unused","BB6.Agent10Raw133F22X03",d,e,{unions:false});
let s=Object.values(b.out)[0].replace(/shared(Cert|Choices|Checked)0000/g,"shared$10048").replace(/WeightedBound 1000 m/g,"WeightedBound 1000000 m").replace(/weighted_never 1000 m/g,"weighted_never 1000000 m");
require("fs").writeFileSync(process.argv[2],s+"\n");
console.log(JSON.stringify(b.summary));
