import PackedAction122
import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133E0RE1LAFinite0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent29PackedRun BB6.Agent13BlankDelay

/-- Exact literal 1RB0LF1RC0LD0RD0RB1LE1LB0RE1LA1LC---; the only undefined slot is F1. -/
def sourceTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | _,_ => none

private theorem join_eq {n k t : Nat} {a b c : PZ}
    (h : prun sourceTable n a = some b) (g : prun sourceTable k b = some c)
    (ht : n+k=t) : prun sourceTable t a = some c := by
  subst t
  exact pjoin h g

private def c0 : PZ := ⟨0,0,0⟩
private def c1 : PZ := ⟨1,21844,169⟩
private def c2 : PZ := ⟨3,97397331371,0⟩
private def c3 : PZ := ⟨2,349531,179393874⟩
private def c4 : PZ := ⟨1,2901,2943484342613⟩
private def c5 : PZ := ⟨3,6004799526229333,10⟩
private def c6 : PZ := ⟨1,5592407,734797310613⟩
private def c7 : PZ := ⟨1,12,3086466761379632469⟩
private def c8 : PZ := ⟨1,6148914691594605908,42⟩
private def c9 : PZ := ⟨2,171,788982619987187684693⟩
private def c10 : PZ := ⟨1,0,3231672820492312197290161⟩
private def c11 : PZ := ⟨4,366509512021,3009729851512149⟩
private def c12 : PZ := ⟨1,3412,51706765128158470133428565⟩
private def c13 : PZ := ⟨1,91625969332,12327853471256892757⟩
private def c14 : PZ := ⟨4,1466015509845,771616750483887445⟩
private def c15 : PZ := ⟨5,89478485,12642168839378256090454⟩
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
private theorem s14 : prun sourceTable 114 c14 = some c15 := by decide +kernel
private theorem j0 : prun sourceTable 512 c1 = some c3 := join_eq s1 s2 (by decide)
private theorem j1 : prun sourceTable 768 c0 = some c3 := join_eq s0 j0 (by decide)
private theorem j2 : prun sourceTable 512 c3 = some c5 := join_eq s3 s4 (by decide)
private theorem j3 : prun sourceTable 512 c5 = some c7 := join_eq s5 s6 (by decide)
private theorem j4 : prun sourceTable 1024 c3 = some c7 := join_eq j2 j3 (by decide)
private theorem j5 : prun sourceTable 1792 c0 = some c7 := join_eq j1 j4 (by decide)
private theorem j6 : prun sourceTable 512 c7 = some c9 := join_eq s7 s8 (by decide)
private theorem j7 : prun sourceTable 512 c9 = some c11 := join_eq s9 s10 (by decide)
private theorem j8 : prun sourceTable 1024 c7 = some c11 := join_eq j6 j7 (by decide)
private theorem j9 : prun sourceTable 512 c11 = some c13 := join_eq s11 s12 (by decide)
private theorem j10 : prun sourceTable 370 c13 = some c15 := join_eq s13 s14 (by decide)
private theorem j11 : prun sourceTable 882 c11 = some c15 := join_eq j9 j10 (by decide)
private theorem j12 : prun sourceTable 1906 c7 = some c15 := join_eq j8 j11 (by decide)
private theorem j13 : prun sourceTable 3698 c0 = some c15 := join_eq j5 j12 (by decide)

theorem reached : prun sourceTable 3698 ⟨0,0,0⟩ = some c15 := j13

private theorem reached_unpacked : ∃ z, run0 sourceTable 3698 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (5,true) := by
  have H := (enc_run sourceTable 3698 ⟨0,[],[]⟩).trans reached
  cases h : run0 sourceTable 3698 ⟨0,[],[]⟩ with
  | none => simp [h] at H
  | some z =>
    have he : enc z = c15 := Option.some.inj (by simpa [h] using H)
    have hq : z.q = 5 := congrArg PZ.q he
    have hl : pack z.l = 89478485 := congrArg PZ.l he
    have hb : z.l.headD false = true := by rw [← pack_head_eq,hl]; rfl
    exact ⟨z,rfl,by rw [hq,hb]⟩

private theorem rest (s : Slot) (hs : s ≠ (5,true)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩

theorem halter_exact (m : Machine) (hm : compatible sourceTable m) (k : Nat) (hk : HaltsAfter m k) : k = 3698 := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.halter_exact sourceTable 3698 z h (by rw [hs]; exact rest) m hm k hk

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 5000 m := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.bound sourceTable 3698 5000 z h (by decide) (by rw [hs]; exact rest) (by decide) m hm

#print axioms halter_exact
#print axioms safe
end BB6Generated.Raw133E0RE1LAFinite0
