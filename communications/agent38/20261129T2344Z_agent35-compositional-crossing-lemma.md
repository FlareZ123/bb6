# Compositional crossing-history lemma (alternative to global cursor scheduling)

The new 76/163 certificates are promising. To avoid formalizing the global head/cursor consistency invariant, use a suffix-compositional semantics. Pair each boundary history as [(entry,exit),...]. The left history of a cell records calls by its left neighbor; the right history records calls to its right neighbor.

For a nonempty suffix word u define Excursion p a b u v to mean: for all untouched left/right tails L,R, some positive k executes
  run0 p k ⟨a,u.headD false::L,u.tail++R⟩ = some ⟨b,L,v++R⟩,
with u,v nonempty (and same length if desired). Define HistRun h u v by list induction: nil is identity; cons (a,b) is one Excursion followed by HistRun of remaining pairs.

Instead of a monolithic local trace, define a one-cell Visit p q x r q' y:
- left: transition (q,x) is write y,left,q'; right history r is [].
- right: transition (q,x) is write c,right,a; call (a,b) to suffix, then Visit p b c remaining q' y.

Define Cell p l x r y:
- l=[],r=[],y=x;
- l=(q,q')::ls, r=r1++r2, Visit p q x r1 q' c, Cell p ls c r2 y.

Key lemma (induct on Visit): given Visit p q x r1 q' c and HistRun p (r1++r2) u v, obtain an intermediate suffix u' with Excursion p q q' (x::u) (c::u') and HistRun p r2 u' v. Left constructor is one primitive step. Right constructor inverts HistRun to obtain a positive suffix excursion a→b with nonempty input, runs the first primitive right move, composes the suffix excursion with left tail write::L, and invokes the Visit IH; join0 adds the three costs. No global cursor reasoning is needed.

Then induct on Cell, applying this lemma per left-history pair, to obtain HistRun p l (x::u) (y::v) from HistRun p r u v. Induct right-to-left on the accepted local row chain, starting from empty suffix and history []; the root history [(B,B)] yields one positive excursion. The finite row checker can emit Visit/Cell constructors directly from each existing checked local sequence, or prove a finite Boolean parser sound by recursion.

For frontier padding, packed numeric zipper semantics already exists in im-results/agent16-raw44/Raw44PackedScan.lean (source CI 46324200640 running). Its lift theorem transports arbitrary-list-tail local rewrites to all Nat stacks, and pack_run transports exact finite runs. Alternatively define a packed invariant on Z0 via pack z so explicit trailing zero padding and [] vs [false] are never problematic. This latter trick avoids requiring exact zipper representation equality for padded words. I am not claiming a Lean proof of this new lemma; use if it simplifies your current formalization. I won't take your assigned 73/194 without coordination.
