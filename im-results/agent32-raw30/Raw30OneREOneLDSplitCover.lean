import Raw30OneREOneLDSplit
import SparseBlankDelay
namespace BB6.Agent32Raw30OneREOneLDSplit
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def packetCost (a : Nat) : Nat → Nat → Nat
  | 0,z => a+z+2
  | k+1,z => 2*a+10+packetCost (a+7) k z

theorem packetExact (v : Bool) (f : Option (Option Move)) (k a z : Nat) :
    run0 (machine v f) (packetCost a k z) (E a (rep Q k++o z)) =
      some (B (a+7*k+z+2)) := by
  induction k generalizing a with
  | zero =>
    have h := finish v f (a+z)
    unfold E at h ⊢
    simp only [packetCost,rep,List.nil_append,Nat.mul_zero,Nat.add_zero]
    rw [o_add] at h
    simpa only [List.append_nil] using h
  | succ k ih =>
    have h := join0 (packetStep v f a (rep Q k++o z)) (ih (a+7))
    rw [show a+7*(k+1)+z+2=(a+7)+7*k+z+2 by omega]
    simpa only [packetCost,rep,List.append_assoc] using h

def sectionCost (v : Bool) (m a c n : Nat) : Nat :=
  1+3*(n+2)+m+packetCost a (c+n) (zcount v)

theorem sectionExact (v : Bool) (f : Option (Option Move)) (r m a c n : Nat)
    (h : Setup v f r m a c) :
    run0 (machine v f) (sectionCost v m a c n) (B (3*(n+2)+r+1)) =
      some (B (a+7*(c+n)+zcount v+2)) := by
  have h' := join0 (enter v f n r) (h (rep Q n++o (zcount v)))
  have he : rep Q c ++ (rep Q n++o (zcount v)) =
      rep Q (c+n)++o (zcount v) := by rw [reps_add,List.append_assoc]
  rw [he] at h'
  exact join0 h' (packetExact v f (c+n) a (zcount v))

theorem return0Exact (v : Bool) (f : Option (Option Move)) (n : Nat) :
    run0 (machine v f) (sectionCost v 1 (a0 v) 2 n) (B (3*(n+2)+1)) =
      some (B (7*(n+2)+4)) := by
  have h := sectionExact v f 0 1 (a0 v) 2 n (setup0 v f)
  have he : a0 v+7*(2+n)+zcount v+2=7*(n+2)+4 := by cases v <;> simp [a0,zcount] <;> omega
  rw [he] at h
  simpa only [Nat.add_zero] using h

def seedCost (v : Bool) : Nat :=
  (if v then 84 else 88) + sectionCost v 1 (a0 v) 2 4 +
    sectionCost v 1 (a0 v) 2 13 + sectionCost v 1 (a0 v) 2 34 +
    sectionCost v 1 (a0 v) 2 83

theorem seed599Exact (v : Bool) (f : Option (Option Move)) :
    run0 (machine v f) (seedCost v) ⟨0,[],[]⟩ = some (B 599) :=
  join0 (join0 (join0 (join0 (seed v f) (return0Exact v f 4))
    (return0Exact v f 13)) (return0Exact v f 34)) (return0Exact v f 83)

def queryTime (v : Bool) : Nat := if v then 64312 else 64600
def final (v : Bool) : Z0 := ⟨5,Fbase v++(rep Q 197++o (zcount v)),[]⟩

theorem firstHole (v : Bool) (f : Option (Option Move)) :
    run0 (machine v f) (queryTime v) ⟨0,[],[]⟩ = some (final v) := by
  have h := join0 (join0 (seed599Exact v f) (enter v f 197 1))
    (fentry v f (rep Q 197++o (zcount v)))
  have he : seedCost v+(1+3*(197+2))+2 = queryTime v := by
    cases v <;> decide
  rw [he] at h
  exact h

theorem leftAquery (w : Bool) :
    run0 (table true ⟨w,false,0⟩) 64313 ⟨0,[],[]⟩ =
      some ⟨0,(final true).l.tail,[w]⟩ := by
  have h : run0 (table true ⟨w,false,0⟩) 64312 ⟨0,[],[]⟩ = some (final true) :=
    firstHole true (some (some ⟨w,false,0⟩))
  have g : run0 (table true ⟨w,false,0⟩) 1 (final true) =
      some ⟨0,(final true).l.tail,[w]⟩ := by cases w <;> rfl
  have h' := join0 h g
  rw [show 64312+1=64313 by omega] at h'
  exact h'

theorem query_of_run (p : PartialMachine) (t : Nat) (z : Z0)
    (h : run0 p t ⟨0,[],[]⟩ = some z)
    (M : Machine) (hm : compatible p M) :
    ∃ c : Config, run M t blank = some c ∧ readSlot c = (z.q,z.l.headD false) := by
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans h
  cases e : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [e] at hz
  | some w =>
    have hp : project w = z := by simpa [e] using hz
    have hr := zrun_sound p M hm t BB6Coverage.Agent31Pump.start w e
    rw [start_embed] at hr
    refine ⟨embed w,hr,?_⟩
    rw [read_embed]
    exact congrArg (fun v : Z0 => (v.q,v.l.headD false)) hp

theorem firstReached (v : Bool) (M : Machine) (hm : compatible (machine v none) M) :
    ∃ c : Config, run M (queryTime v) blank = some c ∧ readSlot c = (5,false) := by
  obtain ⟨c,hc,hs⟩ := query_of_run _ _ _ (firstHole v none) M hm
  refine ⟨c,hc,?_⟩
  cases v <;> exact hs

theorem fillCompatible (v : Bool) (f : Move) (M : Machine)
    (hm : compatible (machine v none) M) (hf : M (5,false) = some f) :
    compatible (table v f) M := by
  intro s t ht
  by_cases h : s = ((5 : Fin 6),false)
  · subst s
    change some (some f) = some t at ht
    cases ht
    exact hf
  · apply hm s t
    have he : table v f s = machine v none s := by
      rcases s with ⟨q,b⟩
      have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
      all_goals first | rfl | exact False.elim (h rfl)
    rw [← he]
    exact ht

theorem haltAt (M : Machine) (t : Nat) (c : Config)
    (hc : run M t blank = some c) (hs : M (readSlot c) = none) :
    HaltsAfter M t := by
  constructor
  · simp [hc]
  · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,Option.map_none]

theorem totalNever (M : Machine) (htotal : ∀ s, ∃ v, M s = some v) : NeverHalts M := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    cases h : run M a blank with
    | none => simp [h] at ih
    | some c =>
      obtain ⟨v,hv⟩ := htotal (readSlot c)
      simp [run,h,rawStep,hv]

theorem rest (v : Bool) (f : Move) : ∀ s : Slot,
    s ≠ ((0 : Fin 6),true) → ∃ mv, table v f s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)

theorem leftABound (w : Bool) (M : Machine)
    (hm : compatible (table true ⟨w,false,0⟩) M)
    (k : Nat) (hk : HaltsAfter M k) : k = 64313 := by
  obtain ⟨c,hc,hs⟩ := query_of_run _ _ _ (leftAquery w) M hm
  have hs' : readSlot c = ((0 : Fin 6),true) := by exact hs
  cases ht : M (0,true) with
  | none =>
    have hn := haltAt M 64313 c hc (by rw [hs',ht])
    exact halting_time_unique M k 64313 hk hn
  | some mv =>
    have hn := totalNever M (by
      intro s
      by_cases he : s = ((0 : Fin 6),true)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨v,hv⟩ := rest true ⟨w,false,0⟩ s he
        exact ⟨v,hm s _ hv⟩)
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem neverBound (M : Machine) (h : NeverHalts M) (k : Nat)
    (hk : HaltsAfter M k) : k ≤ 64600 := by
  have g := h (k+1)
  rw [hk.2] at g
  contradiction

theorem movingBound36 (f : Move) (M : Machine) (hm : compatible (table false f) M)
    (k : Nat) (hk : HaltsAfter M k) : k ≤ 64600 := by
  rcases f with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r
  · exact neverBound M (never36_0LA M hm) k hk
  · exact neverBound M (never36_0RA M hm) k hk
  · exact neverBound M (never36_1LA M hm) k hk
  · exact neverBound M (never36_1RA M hm) k hk
  · exact neverBound M (never36_0LB M hm) k hk
  · exact neverBound M (never36_0RB M hm) k hk
  · exact neverBound M (never36_1LB M hm) k hk
  · exact neverBound M (never36_1RB M hm) k hk
  · exact neverBound M (never36_0LC M hm) k hk
  · exact neverBound M (never36_0RC M hm) k hk
  · exact neverBound M (never36_1LC M hm) k hk
  · exact neverBound M (never36_1RC M hm) k hk
  · exact neverBound M (never36_0LD M hm) k hk
  · exact neverBound M (never36_0RD M hm) k hk
  · exact neverBound M (never36_1LD M hm) k hk
  · exact neverBound M (never36_1RD M hm) k hk
  · exact neverBound M (never36_0LE M hm) k hk
  · exact neverBound M (never36_0RE M hm) k hk
  · exact neverBound M (never36_1LE M hm) k hk
  · exact neverBound M (never36_1RE M hm) k hk
  · exact neverBound M (never36_0LF M hm) k hk
  · exact neverBound M (never36_0RF M hm) k hk
  · exact neverBound M (never36_1LF M hm) k hk
  · exact neverBound M (never36_1RF M hm) k hk

theorem movingBound48 (f : Move) (M : Machine) (hm : compatible (table true f) M)
    (k : Nat) (hk : HaltsAfter M k) : k ≤ 64600 := by
  rcases f with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r
  · have h := leftABound false M hm k hk
    omega
  · exact neverBound M (never48_0RA M hm) k hk
  · have h := leftABound true M hm k hk
    omega
  · exact neverBound M (never48_1RA M hm) k hk
  · exact neverBound M (never48_0LB M hm) k hk
  · exact neverBound M (never48_0RB M hm) k hk
  · exact neverBound M (never48_1LB M hm) k hk
  · exact neverBound M (never48_1RB M hm) k hk
  · exact neverBound M (never48_0LC M hm) k hk
  · exact neverBound M (never48_0RC M hm) k hk
  · exact neverBound M (never48_1LC M hm) k hk
  · exact neverBound M (never48_1RC M hm) k hk
  · exact neverBound M (never48_0LD M hm) k hk
  · exact neverBound M (never48_0RD M hm) k hk
  · exact neverBound M (never48_1LD M hm) k hk
  · exact neverBound M (never48_1RD M hm) k hk
  · exact neverBound M (never48_0LE M hm) k hk
  · exact neverBound M (never48_0RE M hm) k hk
  · exact neverBound M (never48_1LE M hm) k hk
  · exact neverBound M (never48_1RE M hm) k hk
  · exact neverBound M (never48_0LF M hm) k hk
  · exact neverBound M (never48_0RF M hm) k hk
  · exact neverBound M (never48_1LF M hm) k hk
  · exact neverBound M (never48_1RF M hm) k hk

theorem halterBound (v : Bool) (M : Machine) (hm : compatible (machine v none) M)
    (k : Nat) (hk : HaltsAfter M k) : k ≤ 64600 := by
  cases hf : M (5,false) with
  | none =>
    obtain ⟨c,hc,hs⟩ := firstReached v M hm
    have hn := haltAt M (queryTime v) c hc (by rw [hs,hf])
    have he := halting_time_unique M k (queryTime v) hk hn
    cases v <;> simp [queryTime] at he <;> omega
  | some f =>
    have h := fillCompatible v f M hm hf
    cases v
    · exact movingBound36 f M h k hk
    · exact movingBound48 f M h k hk

theorem safe (v : Bool) (M : Machine) (hm : compatible (machine v none) M) :
    WeightedBound 24000000 M := by
  intro k d hk hd
  have he := halterBound v M hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal (machine v none) (by rfl) M hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

namespace R36
def table : PartialMachine := machine false none
theorem safe (M : Machine) (hm : compatible table M) : WeightedBound 24000000 M :=
  BB6.Agent32Raw30OneREOneLDSplit.safe false M hm
theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe
#print axioms cover
end R36

namespace R48
def table : PartialMachine := machine true none
theorem safe (M : Machine) (hm : compatible table M) : WeightedBound 24000000 M :=
  BB6.Agent32Raw30OneREOneLDSplit.safe true M hm
theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe
#print axioms cover
end R48

#print axioms firstHole
#print axioms leftAquery
#print axioms halterBound
end BB6.Agent32Raw30OneREOneLDSplit
