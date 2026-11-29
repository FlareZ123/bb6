// Replay compact two-stack witnesses. The emitted automata are checked independently by Lean.
const fs = require("fs"), path = require("path");
const {solve} = new Function(fs.readFileSync(path.join(__dirname,"../agent25-raw43/discover_abstract.js"),"utf8"))();
const spec = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const {compress} = require("./exact_label_quotient.cjs");
for (const [id,[table,params,expected]] of Object.entries(spec.bidfa || {})) {
    const r = solve(table,...params,Math.max(30000,expected[0]));
    if (r.status !== "ok" || r.states !== expected[0] || r.edges !== expected[1]) {
        throw new Error("BiDFA replay mismatch "+id+": "+JSON.stringify([r.status,r.states,r.edges]));
    }
    const compressed = spec.bidfaQuotient?.[id];
    if (compressed) {
        const q = compress(table,r.dfa,expected);
        if (q.states !== compressed[0] || q.edges !== compressed[1])
            throw new Error("quotient replay mismatch "+id);
        console.log(JSON.stringify([Number(id),table,...q.dfa,compressed]));
    } else {
        console.log(JSON.stringify([Number(id),table,...r.dfa,expected]));
    }
}
