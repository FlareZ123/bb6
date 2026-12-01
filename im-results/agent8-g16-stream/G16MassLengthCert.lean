import G16MassPeriodicCert
import G16MassFinite

namespace G16MassLengthCert
open G16MassWords G16MassBridge G16MassRoot G16MassFinite G16MassPeriodicCert

theorem pref_length {a b : List Nat} (h : Pref a b) : a.length≤b.length := by
  obtain ⟨t,rfl⟩ := h
  simp

theorem pref_compare {a b z : List Nat} (ha : Pref a z) (hb : Pref b z)
    (hl : a.length≤b.length) : Pref a b := by
  induction a generalizing b z with
  | nil => exact ⟨b,by simp⟩
  | cons u us ih =>
    cases b with
    | nil => simp at hl
    | cons v vs =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      have hh : u::(us++x)=v::(vs++y) := by simpa using hx.symm.trans hy
      have he := List.cons.inj hh
      have h := ih (b:=vs) (z:=us++x) ⟨x,rfl⟩ ⟨y,he.2⟩ (by simpa using hl)
      obtain ⟨t,ht⟩ := h
      exact ⟨t,by simp [he.1,ht]⟩

theorem represented_compare {p q w z : List Nat} (hw : Represents p q w)
    (hz : Represents p q z) (hl : w.length≤z.length) : Pref w z := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hz
  exact pref_compare (pref_trans ha (pref_repeat p q a (a+b) (by omega)))
    (pref_trans hb (pref_repeat p q b (a+b) (by omega))) hl

theorem repeat_length (q : List Nat) (m : Nat) :
    (repeatWord q m).length=m*q.length := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => simp [repeatWord,List.length_append,ih,Nat.succ_mul]

theorem partial_repr (p q : List Nat) (s c m : Nat) (rem : List Nat)
    (hr : Pref rem (repeatWord q c)) :
    Represents p q ((p++repeatWord q s)++repeatWord (repeatWord q c) m++rem) := by
  obtain ⟨t,ht⟩ := hr
  refine ⟨s+c*m+c,t,?_⟩
  rw [repeat_add,repeat_add,←repeat_mul,ht]
  simp only [List.append_assoc]

theorem output_length_bound {p q p' q' w rem out : List Nat}
    {s c m x a y b : Nat}
    (hseed : G16MassWords.run 0 0 (p++repeatWord q s)=(x,a,p'))
    (hcycle : G16MassWords.run x a (repeatWord q c)=(x,a,q'))
    (hrem : G16MassWords.run x a rem=(y,b,out))
    (hr : Pref rem (repeatWord q c))
    (hw : Represents p q w)
    (hl : w.length≤p.length+s*q.length+m*(c*q.length)+rem.length) :
    (massNext w).length≤p'.length+m*q'.length+out.length := by
  let v := (p++repeatWord q s)++repeatWord (repeatWord q c) m++rem
  have hv : Represents p q v := partial_repr p q s c m rem hr
  have hvlen : w.length≤v.length := by
    simpa [v,List.length_append,repeat_length,Nat.add_assoc] using hl
  have hp := represented_compare hw hv hvlen
  have h := pref_length (pref_run 0 0 hp)
  have hc := cycle_repeat x a (repeatWord q c) q' hcycle m
  have hrun : G16MassWords.run 0 0 v=(y,b,p'++repeatWord q' m++out) := by
    dsimp [v]
    rw [G16MassWords.run_append,G16MassWords.run_append,hseed]
    simp only [hc,hrem]
  rw [hrun] at h
  simpa [massNext,List.length_append,repeat_length,Nat.add_assoc] using h

theorem short_length_bound {p q w rem out : List Nat} {s x a : Nat}
    (hr : Pref rem (p++repeatWord q s))
    (hrem : G16MassWords.run 0 0 rem=(x,a,out))
    (hw : Represents p q w) (hl : w.length≤rem.length) :
    (massNext w).length≤out.length := by
  have hp := represented_compare hw ⟨s,hr⟩ hl
  have h := pref_length (pref_run 0 0 hp)
  rw [hrem] at h
  exact h

def iter : Nat → List Nat → List Nat
  | 0,w => w
  | d+1,w => iter d (massNext w)

theorem iter_safe_empty (d : Nat) (w : List Nat) (hs : sixAvoid d w)
    (he : iter d w=[]) : ∀ f,sixAvoid f w := by
  induction d generalizing w with
  | zero =>
    have h : w=[] := he
    rw [h]
    exact sixAvoid_nil
  | succ d ih =>
    have hh := ih (massNext w) hs.2 he
    intro f
    cases f with
    | zero => trivial
    | succ f => exact ⟨hs.1,hh f⟩

theorem root_prefixSafe_of_empty (k d : Nat) (hs : sixAvoid d (rootPrefix k))
    (he : iter d (rootPrefix k)=[]) : prefixSafe (15+8*k) :=
  (prefixSafe_iff_bounded_six k).mpr (iter_safe_empty d _ hs he _)

#print axioms output_length_bound
#print axioms root_prefixSafe_of_empty
end G16MassLengthCert
