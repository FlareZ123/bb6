import G16LongEnvelope

namespace G16TransientExclusion
open G16Period G16CarryMultiplicity G16LongEnvelope G16GateSpectrum

def Near (l x : Nat) : Prop := l≤x+1 ∧ x≤l+5

theorem near_step (s l x : Nat) (h : Near l x) :
    Near (minimum s l) (active s x) := by
  rcases h with ⟨hl,hh⟩
  unfold Near minimum active
  split <;> omega

def wideIntervals : List Nat → Nat → Int → List (Int × Int)
  | [],_,_ => []
  | s::ss,l,b =>
    (gateEnd s l b-2, gateEnd s l b+((l+s)%2:Nat))::
      wideIntervals ss (minimum s l) (gateEnd s l b)

/-- Gates actually emitted by the grouped trajectory. Parent q increases
    by the full incoming mass s+6 at every phase, including odd phases. -/
def gates : List Nat → Nat → Int → List Int
  | [],_,_ => []
  | s::ss,x,q =>
    let q' := q+(s:Int)+6
    let x' := active s x
    if (x+s)%2=0 then (q'-(x':Int))::gates ss x' q'
    else gates ss x' q'

def mass : List Nat → Nat
  | [] => 0
  | s::ss => s+6+mass ss

theorem last_mass (ss : List Nat) (l : Nat) (q : Int) :
    gateLast ss l (q-(l:Int)) =
      q+(mass ss:Int)-(envelopeWord ss l:Int) := by
  induction ss generalizing l q with
  | nil => simp [gateLast,mass,envelopeWord]
  | cons s ss ih =>
    simp only [gateLast,mass,envelopeWord,Nat.cast_add,Nat.cast_ofNat]
    have he : gateEnd s l (q-(l:Int)) = q+(s:Int)+6-(minimum s l:Int) := by
      unfold gateEnd minimum
      omega
    rw [he,ih]
    omega

theorem guard (ss : List Nat) (l x : Nat) (q h : Int) (hn : Near l x)
    (hg : h∈gates ss x q) :
    ∃ i∈wideIntervals ss l (q-(l:Int)), i.1≤h ∧ h≤i.2 := by
  induction ss generalizing l x q with
  | nil => simp [gates] at hg
  | cons s ss ih =>
    have hnext := near_step s l x hn
    have he : gateEnd s l (q-(l:Int)) = q+(s:Int)+6-(minimum s l:Int) := by
      unfold gateEnd minimum
      omega
    have tail (ht : h∈gates ss (active s x) (q+(s:Int)+6)) :
        ∃ i∈wideIntervals (s::ss) l (q-(l:Int)), i.1≤h ∧ h≤i.2 := by
      obtain ⟨i,hi,hl,hh⟩ := ih _ _ _ hnext ht
      refine ⟨i,?_,hl,hh⟩
      simp only [wideIntervals,List.mem_cons,he]
      exact Or.inr hi
    by_cases hp : (x+s)%2=0
    · simp only [gates,hp,if_pos,List.mem_cons] at hg
      rcases hg with rfl|ht
      · obtain ⟨hl,hh⟩ := extended_gate_spectrum s l x q hn.1 hn.2 hp
        refine ⟨(gateEnd s l (q-(l:Int))-2,
          gateEnd s l (q-(l:Int))+((l+s)%2:Nat)),by simp [wideIntervals],?_,?_⟩
        · rw [he]; exact hl
        · rw [he]; exact hh
      · exact tail ht
    · simp only [gates,hp,if_false] at hg
      exact tail hg

theorem gates_append (u v : List Nat) (x : Nat) (q : Int) :
    gates (u++v) x q =
      gates u x q ++ gates v (word u x) (q+(mass u:Int)) := by
  induction u generalizing x q with
  | nil => simp [gates,word,mass]
  | cons s u ih =>
    simp only [List.cons_append,gates,word,mass,Nat.cast_add,Nat.cast_ofNat]
    rw [show q+(s:Int)+6+(mass u:Int)=q+((s:Int)+6+(mass u:Int)) by omega]
    by_cases hp : (x+s)%2=0 <;> simp only [hp,if_pos,if_false,List.cons_append] <;> rw [ih] <;> congr 2 <;> omega

theorem envelope_append (u v : List Nat) (l : Nat) :
    envelopeWord (u++v) l=envelopeWord v (envelopeWord u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons s u ih => exact ih (minimum s l)

theorem mass_append (u v : List Nat) : mass (u++v)=mass u+mass v := by
  induction u with
  | nil => simp [mass]
  | cons s u ih => simp [mass,ih]; omega

theorem near_word (ss : List Nat) (l x : Nat) (hn : Near l x) :
    Near (envelopeWord ss l) (word ss x) := by
  induction ss generalizing l x with
  | nil => exact hn
  | cons s ss ih => exact ih _ _ (near_step s l x hn)

theorem shift_wide (ss : List Nat) (l : Nat) (b d : Int) :
    wideIntervals ss l (b+d) =
      (wideIntervals ss l b).map (fun i => (i.1+d,i.2+d)) := by
  induction ss generalizing l b with
  | nil => rfl
  | cons s ss ih =>
    simp only [wideIntervals,List.map_cons]
    have h : gateEnd s l (b+d)=gateEnd s l b+d := by
      unfold gateEnd
      omega
    rw [h,ih]
    congr 1 <;> apply Prod.ext <;> simp <;> omega

def repeatWord (ss : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => ss++repeatWord ss n

/-- All repeated periods are guarded, even before the actual response
    settles into its cycle. The only premise about its state is Near. -/
theorem repeated_guard (ss : List Nat) (l x n : Nat) (q h : Int)
    (hn : Near l x) (hf : envelopeWord ss l=l)
    (hg : h∈gates (repeatWord ss n) x q) :
    ∃ j<n, ∃ i∈wideIntervals ss l (q-(l:Int)),
      i.1+(j:Int)*(mass ss:Int)≤h ∧ h≤i.2+(j:Int)*(mass ss:Int) := by
  induction n generalizing x q with
  | zero => simp [repeatWord,gates] at hg
  | succ n ih =>
    simp only [repeatWord,gates_append,List.mem_append] at hg
    rcases hg with hg|hg
    · obtain ⟨i,hi,hl,hh⟩ := guard ss l x q h hn hg
      exact ⟨0,by omega,i,hi,by simpa using hl,by simpa using hh⟩
    · have hnear := near_word ss l x hn
      rw [hf] at hnear
      obtain ⟨j,hj,i,hi,hl,hh⟩ := ih _ _ hnear hg
      have hq : q+(mass ss:Int)-(l:Int)=q-(l:Int)+(mass ss:Int) := by omega
      rw [hq,shift_wide] at hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      refine ⟨j+1,by omega,k,hk,?_,?_⟩
      · simp only [Nat.cast_add,Nat.cast_one,Int.add_mul,Int.one_mul]
        simpa [Int.add_assoc] using (show k.1+(mass ss:Int)+(j:Int)*(mass ss:Int)≤h from hl)
      · simp only [Nat.cast_add,Nat.cast_one,Int.add_mul,Int.one_mul]
        have hh' : h≤k.2+(mass ss:Int)+(j:Int)*(mass ss:Int) := hh
        omega

#print axioms near_step
#print axioms guard
#print axioms repeated_guard
end G16TransientExclusion
