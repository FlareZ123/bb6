import PackedAction122
import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133E0RE1LDFinite1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent29PackedRun BB6.Agent13BlankDelay

/-- Exact literal 1RB1RA1RC0RB0RD---1LE1LF0RE1LD0RA0LA; the only undefined slot is C1. -/
def sourceTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,3⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

private theorem join_eq {n k t : Nat} {a b c : PZ}
    (h : prun sourceTable n a = some b) (g : prun sourceTable k b = some c)
    (ht : n+k=t) : prun sourceTable t a = some c := by
  subst t
  exact pjoin h g

private def c0 : PZ := ⟨0,0,0⟩
private def c1 : PZ := ⟨3,511,262143⟩
private def c2 : PZ := ⟨3,31457280,2047⟩
private def c3 : PZ := ⟨4,2199023255551,3⟩
private def c4 : PZ := ⟨4,144115188008747010,1⟩
private def c5 : PZ := ⟨4,144115187002114048,127⟩
private def c6 : PZ := ⟨4,33554431,4398046511103⟩
private def c7 : PZ := ⟨3,147573882220932235264,63⟩
private def c8 : PZ := ⟨3,36028728299487232,2097151⟩
private def c9 : PZ := ⟨4,562945658454016,1073741823⟩
private def c10 : PZ := ⟨3,2251731094208512,2147483647⟩
private def c11 : PZ := ⟨3,576390383559245824,67108863⟩
private def c12 : PZ := ⟨4,9440121279720863039488,32767⟩
private def c13 : PZ := ⟨1,37705144886662323503105,8191⟩
private def c14 : PZ := ⟨4,511,4835703278458516698824703⟩
private def c15 : PZ := ⟨4,136365211648,144115188075855871⟩
private def c16 : PZ := ⟨4,9149585060559937601537,16777215⟩
private def c17 : PZ := ⟨1,31525197391593473,4398046511103⟩
private def c18 : PZ := ⟨4,469762049,2361183241434822606847⟩
private def c19 : PZ := ⟨2,7,316912650057057350374175801343⟩
private theorem s0 : prun sourceTable 256 c0 = some c1 := by decide +kernel
private theorem s1 : prun sourceTable 256 c1 = some c2 := by decide +kernel
private theorem s2 : prun sourceTable 256 c2 = some c3 := by decide +kernel
private theorem s3 : prun sourceTable 256 c3 = some c4 := by decide +kernel
private theorem s4 : prun sourceTable 256 c4 = some c5 := by decide +kernel
private theorem s5 : prun sourceTable 256 c5 = some c6 := by decide +kernel
private theorem s6 : prun sourceTable 256 c6 = some c7 := by decide +kernel
private theorem s7 : prun sourceTable 256 c7 = some c8 := by decide +kernel
private theorem s8 : prun sourceTable 256 c8 = some c9 := by decide +kernel
private theorem s9 : prun sourceTable 256 c9 = some c10 := by decide +kernel
private theorem s10 : prun sourceTable 256 c10 = some c11 := by decide +kernel
private theorem s11 : prun sourceTable 256 c11 = some c12 := by decide +kernel
private theorem s12 : prun sourceTable 256 c12 = some c13 := by decide +kernel
private theorem s13 : prun sourceTable 256 c13 = some c14 := by decide +kernel
private theorem s14 : prun sourceTable 256 c14 = some c15 := by decide +kernel
private theorem s15 : prun sourceTable 256 c15 = some c16 := by decide +kernel
private theorem s16 : prun sourceTable 256 c16 = some c17 := by decide +kernel
private theorem s17 : prun sourceTable 256 c17 = some c18 := by decide +kernel
private theorem s18 : prun sourceTable 79 c18 = some c19 := by decide +kernel
private theorem j0 : prun sourceTable 512 c0 = some c2 := join_eq s0 s1 (by decide)
private theorem j1 : prun sourceTable 512 c2 = some c4 := join_eq s2 s3 (by decide)
private theorem j2 : prun sourceTable 1024 c0 = some c4 := join_eq j0 j1 (by decide)
private theorem j3 : prun sourceTable 512 c4 = some c6 := join_eq s4 s5 (by decide)
private theorem j4 : prun sourceTable 512 c7 = some c9 := join_eq s7 s8 (by decide)
private theorem j5 : prun sourceTable 768 c6 = some c9 := join_eq s6 j4 (by decide)
private theorem j6 : prun sourceTable 1280 c4 = some c9 := join_eq j3 j5 (by decide)
private theorem j7 : prun sourceTable 2304 c0 = some c9 := join_eq j2 j6 (by decide)
private theorem j8 : prun sourceTable 512 c9 = some c11 := join_eq s9 s10 (by decide)
private theorem j9 : prun sourceTable 512 c12 = some c14 := join_eq s12 s13 (by decide)
private theorem j10 : prun sourceTable 768 c11 = some c14 := join_eq s11 j9 (by decide)
private theorem j11 : prun sourceTable 1280 c9 = some c14 := join_eq j8 j10 (by decide)
private theorem j12 : prun sourceTable 512 c14 = some c16 := join_eq s14 s15 (by decide)
private theorem j13 : prun sourceTable 335 c17 = some c19 := join_eq s17 s18 (by decide)
private theorem j14 : prun sourceTable 591 c16 = some c19 := join_eq s16 j13 (by decide)
private theorem j15 : prun sourceTable 1103 c14 = some c19 := join_eq j12 j14 (by decide)
private theorem j16 : prun sourceTable 2383 c9 = some c19 := join_eq j11 j15 (by decide)
private theorem j17 : prun sourceTable 4687 c0 = some c19 := join_eq j7 j16 (by decide)

theorem reached : prun sourceTable 4687 ⟨0,0,0⟩ = some c19 := j17

private theorem reached_unpacked : ∃ z, run0 sourceTable 4687 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (2,true) := by
  have H := (enc_run sourceTable 4687 ⟨0,[],[]⟩).trans reached
  cases h : run0 sourceTable 4687 ⟨0,[],[]⟩ with
  | none => simp [h] at H
  | some z =>
    have he : enc z = c19 := Option.some.inj (by simpa [h] using H)
    have hq : z.q = 2 := congrArg PZ.q he
    have hl : pack z.l = 7 := congrArg PZ.l he
    have hb : z.l.headD false = true := by rw [← pack_head_eq,hl]; rfl
    exact ⟨z,rfl,by rw [hq,hb]⟩

private theorem rest (s : Slot) (hs : s ≠ (2,true)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩

theorem halter_exact (m : Machine) (hm : compatible sourceTable m) (k : Nat) (hk : HaltsAfter m k) : k = 4687 := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.halter_exact sourceTable 4687 z h (by rw [hs]; exact rest) m hm k hk

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 30000 m := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.bound sourceTable 4687 30000 z h (by decide) (by rw [hs]; exact rest) (by decide) m hm

#print axioms halter_exact
#print axioms safe
end BB6Generated.Raw133E0RE1LDFinite1
