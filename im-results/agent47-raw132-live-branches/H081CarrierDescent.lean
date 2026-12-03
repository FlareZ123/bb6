import H081Carrier
import H081MarkedPump

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

inductive CarrierKind where
  | small
  | middle
  | stable
  deriving DecidableEq, Repr

def CarrierKind.d : CarrierKind → Nat
  | .small => 2
  | .middle => 4
  | .stable => 6

def CarrierKind.e : CarrierKind → Nat
  | .small => 3
  | _ => 6

def CarrierKind.next : CarrierKind → CarrierKind
  | .small => .middle
  | _ => .stable

def CarrierKind.rank : CarrierKind → Nat
  | .small => 2
  | .middle => 1
  | .stable => 0

def carrierState (C : Nat) (K : CarrierKind) (F : List Bool) : Z0 :=
  sect (1::F.map flagDigit) 1 [C,3*C+K.d,K.e]

theorem flags_unary (k : Nat) :
    (List.replicate k false).map flagDigit=List.replicate k 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.map_cons,flagDigit,Bool.false_eq_true,ite_false,ih]

theorem flags_insert (s : Nat) (F : List Bool) :
    (List.replicate s false ++ true::F).map flagDigit=
      List.replicate s 1 ++ 2::F.map flagDigit := by
  simp only [List.map_append,flags_unary,List.map_cons,flagDigit,ite_true]

theorem carrier_prefix (s : Nat) (K : CarrierKind) (F : List Bool) (hs : 2≤s) :
    ∃ t, 0<t ∧ LiveAt t (carrierState (2*s) K F)
      (sect (List.replicate (3*s+K.d/2-1) 1 ++
        0::(List.replicate (s-1) false ++ true::F).map flagDigit) 3 [K.next.d,6]) := by
  let h := 3*s+K.d/2
  let L := F.map flagDigit
  let Q := List.replicate (s-1) 1 ++ 2::L
  have hh : 0<h := by unfold h; omega
  obtain ⟨t,ht,h1⟩ := carrier_two_even s h (by omega) hh L [K.e]
  have he : 2*h=3*(2*s)+K.d := by cases K <;> simp [h,CarrierKind.d] <;> omega
  have h1' : LiveAt t (carrierState (2*s) K F)
      (sect (0::0::(List.replicate h 1 ++ 0::Q)) 1 [K.e]) := by
    simpa only [he,carrierState,Q,L] using h1
  cases K with
  | small =>
    obtain ⟨u,hu,h2⟩ := carrier_end_three h hh Q
    refine ⟨t+u,by omega,?_⟩
    simpa only [flags_insert,h,Q,L,CarrierKind.next,CarrierKind.d,CarrierKind.e] using live_join h1' h2
  | middle =>
    obtain ⟨u,hu,h2⟩ := carrier_end_six h hh Q
    refine ⟨t+u,by omega,?_⟩
    simpa only [flags_insert,h,Q,L,CarrierKind.next,CarrierKind.d,CarrierKind.e] using live_join h1' h2
  | stable =>
    obtain ⟨u,hu,h2⟩ := carrier_end_six h hh Q
    refine ⟨t+u,by omega,?_⟩
    simpa only [flags_insert,h,Q,L,CarrierKind.next,CarrierKind.d,CarrierKind.e] using live_join h1' h2

theorem carrier_contract (s : Nat) (K : CarrierKind) (F : List Bool) (hs : 2≤s)
    (he : (3*s+K.d/2)%2=0) :
    ∃ t, 0<t ∧ LiveAt t (carrierState (2*s) K F)
      (carrierState ((3*s+K.d/2)/2) K.next (List.replicate (s-2) false ++ true::F)) := by
  let h := 3*s+K.d/2
  let q := h/2-1
  let G := List.replicate (s-2) false ++ true::F
  let Q := (List.replicate (s-1) false ++ true::F).map flagDigit
  have hh : 0<h := by unfold h; omega
  have hq : h-1=2*q+1 := by omega
  obtain ⟨t,ht,h1⟩ := carrier_prefix s K F hs
  have h1' : LiveAt t (carrierState (2*s) K F)
      (sect (List.replicate (2*q+1) 1 ++ 0::Q) 3 [K.next.d,6]) := by
    simpa only [← hq,h,Q] using h1
  obtain ⟨u,hu,h2⟩ := carrier_expose q K.next.d Q
  have hQ : Q=1::G.map flagDigit := by
    unfold Q G
    rw [flags_insert,flags_insert]
    have hn : s-1=(s-2)+1 := by omega
    conv => lhs; rw [hn,List.replicate_succ,List.cons_append]
  have h2' : LiveAt u (sect (List.replicate (2*q+1) 1 ++ 0::Q) 3 [K.next.d,6])
      (carrierState (h/2) K.next G) := by
    have hh' : q+1=h/2 := by omega
    have hE : K.next.e=6 := by cases K <;> rfl
    unfold carrierState
    rw [hQ,hh'] at h2
    simpa only [hQ,hE,Nat.add_comm K.next.d (3*(h/2))] using h2
  exact ⟨t+u,by omega,live_join h1' h2'⟩

/-- Stable-carrier recurrence decreases the distance from six by 3/4.
This is the exact unbounded arithmetic underlying the long branches. -/
theorem stable_contract_formula (C : Nat) (h : 6≤C) (h4 : (C-6)%4=0) :
    (3*C+6)/4=6+3*((C-6)/4) := by omega

theorem carrier_rank_decrease (C : Nat) (K : CarrierKind)
    (hC : 4≤C) (he : C%2=0) (hh : (3*(C/2)+K.d/2)%2=0)
    (hp : ¬(C=6 ∧ K=.stable)) :
    4≤(3*(C/2)+K.d/2)/2 ∧
      3*((3*(C/2)+K.d/2)/2)+K.next.rank < 3*C+K.rank := by
  cases K <;> simp [CarrierKind.d,CarrierKind.next,CarrierKind.rank] at * <;> omega

/-- A positive word at reset always normalizes to a blank-left section.
The empty word with a nonempty right stack also has a finite normalization. -/
theorem flags_reset_renew (F : List Bool) (a b : Nat) :
    ∃ t R, 0<t ∧ LiveAt t (sect (F.map flagDigit) 3 [a,b]) (sect [] 1 R) := by
  cases F with
  | nil =>
    have h1 := sect_reset_zero 0 a [] [b]
    have h1' := live_adjust (zeq_symm (sect_pad_left [] [a,b] 3 2)) (zeq_refl _) h1
    have h2 := sect_gap2 0 (a+3) [] [b]
    have h2' := live_adjust (zeq_symm (sect_pad_left [] [a+3,b] 2 1)) (zeq_refl _) h2
    have h3 := finish_single (a+3) [b] (by omega)
    simp only [List.map_nil,Nat.zero_add,boostRuns,Nat.mul_one] at *
    refine ⟨_,_,?_,live_join (live_join h1' h2') h3⟩
    omega
  | cons c F =>
    obtain ⟨ht,hl⟩ := positiveFold_live (flagDigit c) [a,b] F (by cases c <;> decide)
    exact ⟨_,_,ht,hl⟩

theorem carrier_odd_renew (C : Nat) (K : CarrierKind) (F : List Bool)
    (ho : C%2=1) (hC : 4≤C) :
    ∃ t R, 0<t ∧ LiveAt t (carrierState C K F) (sect [] 1 R) := by
  let q := C/4
  let m := 3*C+K.d-1
  have hm : 0<m := by unfold m; omega
  have hm' : m+1=3*C+K.d := by unfold m; omega
  by_cases h : C%4=1
  · have hc : C=4*q+1 := by omega
    have h1 := sect_odd_burst_one q m (F.map flagDigit) [K.e] hm
    rw [← hc,hm'] at h1
    obtain ⟨t,R,ht,h2⟩ := flags_reset_renew F (m+q) (K.e+3*(q+1))
    have h1' : LiveAt ((12*q+6+5*m)+pairCost m q+(10+m+q))
        (carrierState C K F) (sect (F.map flagDigit) 3 [m+q,K.e+3*(q+1)]) := by
      simpa only [carrierState,boostRuns] using h1
    exact ⟨_,R,by omega,live_join h1' h2⟩
  · have hc : C=4*q+3 := by omega
    have h1 := sect_odd_burst_three q m (F.map flagDigit) [K.e]
    rw [← hc,hm'] at h1
    obtain ⟨ht,h2⟩ := positiveFold_live (m+q+2) [K.e+3*(q+1)] F (by omega)
    have h1' : LiveAt ((12*q+12+5*m)+pairCost m q+(9+6*(m+q)))
        (carrierState C K F) (sect ((m+q+2)::F.map flagDigit) 3 [K.e+3*(q+1)]) := by
      simpa only [carrierState,boostRuns] using h1
    exact ⟨_,_,by omega,live_join h1' h2⟩

theorem carrier_oddH_renew (s : Nat) (K : CarrierKind) (F : List Bool) (hs : 2≤s)
    (he : (3*s+K.d/2)%2=1) :
    ∃ t R, 0<t ∧ LiveAt t (carrierState (2*s) K F) (sect [] 1 R) := by
  let h := 3*s+K.d/2
  let q := h/2-1
  let G := List.replicate (s-1) false ++ true::F
  have hh : 0<h := by unfold h; omega
  have hq : h-1=2*q+2 := by omega
  obtain ⟨t,ht,h1⟩ := carrier_prefix s K F hs
  have h1' : LiveAt t (carrierState (2*s) K F)
      (sect (List.replicate (2*q+2) 1 ++ 0::G.map flagDigit) 3 [K.next.d,6]) := by
    simpa only [← hq,h,G] using h1
  obtain ⟨u,hu,h2⟩ := carrier_erase q K.next.d (G.map flagDigit)
  obtain ⟨hv,h3⟩ := positiveFold_live (q+1) [K.next.d+3*(q+1),6] G (by omega)
  exact ⟨_,_,by omega,live_join (live_join h1' h2) h3⟩

/-- Full recursive carrier normalization. Either a blank-left section
is reached or a genuine pumping cylinder is reached. The proof uses
a decreasing natural rank and does not enumerate residues. -/
theorem carrier_normalizes (C : Nat) (K : CarrierKind) (F : List Bool) (hC : 4≤C) :
    ∃ t, 0<t ∧
      ((∃ R, LiveAt t (carrierState C K F) (sect [] 1 R)) ∨
       (∃ L, LiveAt t (carrierState C K F) (markedPumpStart L).encode)) := by
  by_cases hp : C=6 ∧ K=.stable
  · obtain ⟨rfl,rfl⟩ := hp
    exact ⟨421,by decide,Or.inr ⟨_,markedPump_live (F.map flagDigit)⟩⟩
  by_cases he : C%2=0
  · let s := C/2
    have hs : 2≤s := by omega
    have hc : C=2*s := by omega
    by_cases hh : (3*s+K.d/2)%2=0
    · obtain ⟨t,ht,h1⟩ := carrier_contract s K F hs hh
      have h1' : LiveAt t (carrierState C K F)
          (carrierState ((3*s+K.d/2)/2) K.next (List.replicate (s-2) false ++ true::F)) := by
        rwa [hc]
      have hdec := carrier_rank_decrease C K hC he hh hp
      obtain ⟨u,hu,hr⟩ := carrier_normalizes ((3*s+K.d/2)/2) K.next
        (List.replicate (s-2) false ++ true::F) hdec.1
      refine ⟨t+u,by omega,?_⟩
      rcases hr with ⟨R,h2⟩|⟨L,h2⟩
      · exact Or.inl ⟨R,live_join h1' h2⟩
      · exact Or.inr ⟨L,live_join h1' h2⟩
    · obtain ⟨t,R,ht,hl⟩ := carrier_oddH_renew s K F hs (by omega)
      exact ⟨t,ht,Or.inl ⟨R,by rwa [hc]⟩⟩
  · obtain ⟨t,R,ht,hl⟩ := carrier_odd_renew C K F (by omega) hC
    exact ⟨t,ht,Or.inl ⟨R,hl⟩⟩
termination_by 3*C+K.rank
decreasing_by exact hdec.2

#print axioms carrier_normalizes
end BB6Coverage.Agent47H081
