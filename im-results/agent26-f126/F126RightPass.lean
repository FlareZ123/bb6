import F126SweepTransducer

namespace BB6.Agent26F126RightPass
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer

def ones (n : Nat) := rep [true] n
def zeros (n : Nat) := rep [false] n
/-- Unary buffer with one zero between successive runs. -/
def buffer : List Nat → List Bool
  | [] => []
  | [n] => ones n
  | n::m::ns => ones n ++ false::buffer (m::ns)

private theorem ones_comm (k : Nat) (L : List Bool) :
    true::(ones k++L) = ones k++true::L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ones,rep,List.cons_append,List.nil_append] at ih ⊢; rw [ih]

/-- Arithmetic right-pass relation; even a converted run of length two is valid,
    since its zero block is empty and adjoining ones concatenate automatically. -/
inductive Pass : Bool → List Nat → List Bool → List Bool → Prop where
  | aNil (L : List Bool) : Pass false [] (true::L) (true::L)
  | bNil (L : List Bool) : Pass true [] L L
  | aCons (n : Nat) (ns : List Nat) (L out : List Bool)
      (h : Pass true ns (ones n++true::L) out) : Pass false (n::ns) (true::L) out
  | bCons (k : Nat) (ns : List Nat) (L out : List Bool)
      (h : Pass false ns (one3++zeros k++true::L) out) : Pass true ((k+2)::ns) L out

def conf (phase : Bool) (ns : List Nat) (L : List Bool) : Z0 :=
  ⟨0, if phase then false::L else L, buffer ns⟩

theorem sound {phase : Bool} {ns : List Nat} {L out : List Bool}
    (h : Pass phase ns L out) : ∃ t, run0 p t (conf phase ns L) = some (rightBlank out) := by
  induction h with
  | aNil L => exact ⟨1,A_end L⟩
  | bNil L => exact ⟨0,rfl⟩
  | aCons n ns L out h ih =>
    obtain ⟨t,ht⟩ := ih
    have H : run0 p (n+1) (conf false (n::ns) (true::L)) =
        some (conf true ns (ones n++true::L)) := by
      cases ns with
      | nil =>
        have h0 := A_right n L []
        rw [List.append_nil] at h0
        rw [← ones_comm n L]
        exact join0 h0 (A_end (ones n++L))
      | cons m ms =>
        have h0 := A_right n L (false::buffer (m::ms))
        rw [← ones_comm n L]
        exact join0 h0 (A_separator (ones n++L) (buffer (m::ms)))
    exact ⟨n+1+t,join0 H ht⟩
  | bCons k ns L out h ih =>
    obtain ⟨t,ht⟩ := ih
    have he : ones (k+2) = true::true::ones k := by rfl
    have H : run0 p (k+6+1) (conf true ((k+2)::ns) L) =
        some (conf false ns (one3++zeros k++true::L)) := by
      cases ns with
      | nil =>
        have h0 := B_end k L
        have h1 := A_right 1 (true::(zeros k++true::L)) []
        simpa [conf,buffer,he,ones,zeros,one3,rep] using join0 h0 h1
      | cons n ns =>
        have h0 := B_convert k L (buffer (n::ns))
        have h1 := A_right 1 (true::(zeros k++true::L)) (buffer (n::ns))
        simpa [conf,buffer,he,ones,zeros,one3,rep,List.append_assoc] using join0 h0 h1
    exact ⟨k+6+1+t,join0 H ht⟩

#print axioms sound
end BB6.Agent26F126RightPass
