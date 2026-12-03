import E2B20Counter

namespace BB6.Agent48E2B20Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bits (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: bits b n
def enc : List Bool → List Bool
  | [] => []
  | b::w => (if b then O else Z) ++ enc w
def value : List Bool → Nat
  | [] => 0
  | b::w => 2 * value w + (if b then 1 else 0)
def cap : Nat → Nat
  | 0 => 0
  | n+1 => 2*cap n+1

theorem bits_len (b : Bool) (n : Nat) : (bits b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits,ih]

theorem enc_append (a b : List Bool) : enc (a++b) = enc a ++ enc b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,enc,ih,List.append_assoc]

theorem enc_bits (b : Bool) (n : Nat) : enc (bits b n) = rep (if b then O else Z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits,enc,rep,ih]

theorem value_zero (n : Nat) : value (bits false n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits,value,ih]

theorem value_ones (n : Nat) : value (bits true n) = cap n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits,value,cap,ih,ite_true]

theorem value_append_zero (w : List Bool) : value (w++[false]) = value w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,value,ih]

theorem value_zero_one (n : Nat) : value (bits false n ++ [true]) = cap n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits,List.cons_append,value,cap,Bool.false_eq_true,ite_false,ite_true,ih]; omega

theorem value_inj (a b : List Bool) (hlen : a.length=b.length)
    (hv : value a=value b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using hlen
      cases x <;> cases y <;> simp only [value,Bool.false_eq_true,ite_false,ite_true] at hv
      · have hv' : value xs=value ys := by omega
        rw [ih ys hl hv']
      · omega
      · omega
      · have hv' : value xs=value ys := by omega
        rw [ih ys hl hv']

theorem borrow_shape (w : List Bool) (hp : 0<value w) :
    ∃ h t, w=bits false h ++ true::t := by
  induction w with
  | nil => simp [value] at hp
  | cons b w ih =>
    cases b with
    | true => exact ⟨0,w,rfl⟩
    | false =>
      have hp' : 0<value w := by simp only [value,Bool.false_eq_true,ite_false] at hp; omega
      obtain ⟨h,t,ht⟩ := ih hp'
      exact ⟨h+1,t,by simp only [bits,List.cons_append,← ht]⟩

theorem borrow_value (h : Nat) (t : List Bool) :
    value (bits false h ++ true::t) = value (bits true h ++ false::t)+1 := by
  induction h with
  | zero => simp [bits,value]
  | succ h ih =>
    simp only [bits,List.cons_append,value,Bool.false_eq_true,ite_false,ite_true]
    omega

theorem borrow_length (h : Nat) (t : List Bool) :
    (bits false h ++ true::t).length = (bits true h ++ false::t).length := by
  simp [bits_len]

theorem live_to_reach {v : Variant} {a b : Z0} (h : LiveReach v a b) : Reach v a b := by
  obtain ⟨n,_,hn⟩ := h; exact ⟨n,hn⟩

theorem reach_refl (v : Variant) (a : Z0) : Reach v a a := ⟨0,rfl⟩

theorem reach_join {v : Variant} {a b c : Z0} (h : Reach v a b) (g : Reach v b c) :
    Reach v a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem live_join {v : Variant} {a b c : Z0} (h : LiveReach v a b) (g : Reach v b c) :
    LiveReach v a c := by
  obtain ⟨n,hp,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,by omega,join0 hn hk⟩

theorem decC (v : Variant) (p : Nat) (w : List Bool) (hp : 0<value w) :
    ∃ w', w'.length=w.length ∧ value w'+1=value w ∧
      LiveReach v (C p (enc w)) (C (p+1) (enc w')) := by
  obtain ⟨h,t,rfl⟩ := borrow_shape w hp
  refine ⟨bits true h ++ false::t,(borrow_length h t).symm,(borrow_value h t).symm,?_⟩
  simpa only [enc_append,enc_bits,enc,Bool.false_eq_true,ite_false,ite_true,List.append_assoc] using
    decrement v p h 0 (enc t)

theorem decK (v : Variant) (p k : Nat) (w : List Bool) (hp : 0<value w) :
    ∃ w', w'.length=w.length ∧ value w'+1=value w ∧
      LiveReach v (K p (k+1) (enc w)) (K (p+1) k (enc w')) := by
  obtain ⟨h,t,rfl⟩ := borrow_shape w hp
  refine ⟨bits true h ++ false::t,(borrow_length h t).symm,(borrow_value h t).symm,?_⟩
  simpa only [enc_append,enc_bits,enc,Bool.false_eq_true,ite_false,ite_true,List.append_assoc] using
    Kstep v p h k (enc t)

/-- Consume the whole unary right reservoir, keeping the bit width fixed. -/
theorem drain (v : Variant) (k p : Nat) (w : List Bool) (hk : k≤value w) :
    ∃ w', w'.length=w.length ∧ value w'+k=value w ∧
      Reach v (K p k (enc w)) (K (p+k) 0 (enc w')) := by
  induction k generalizing p w with
  | zero =>
    exact ⟨w,rfl,by omega,by simpa only [Nat.add_zero] using reach_refl v (K p 0 (enc w))⟩
  | succ k ih =>
    obtain ⟨u,hu,hv,hs⟩ := decK v p k w (by omega)
    obtain ⟨z,hz,hval,hr⟩ := ih (p+1) u (by omega)
    refine ⟨z,hz.trans hu,by omega,?_⟩
    have h := reach_join (live_to_reach hs) hr
    simpa only [show p+1+k=p+(k+1) by omega] using h

/-- All-zero rollover: expand the counter by one bit and increment p. -/
theorem rollover (v : Variant) (j : Nat) :
    let n := cap (j+2)-1
    LiveReach v (C n (enc (bits false (j+2))))
      (C (n+1) (enc (bits true (j+2) ++ [false]))) := by
  dsimp only
  let n := cap (j+2)-1
  change LiveReach v (C n (enc (bits false (j+2))))
      (C (n+1) (enc (bits true (j+2) ++ [false])))
  have hc : cap (j+2) = 2*cap (j+1)+1 := rfl
  have hc' : cap (j+1) = 2*cap j+1 := rfl
  have hn : n+1=cap (j+2) := by dsimp [n]; omega
  have hnpos : 1≤n := by omega
  have h1 : LiveReach v (C n (enc (bits false (j+2))))
      (H n (rep O ((j+2)+1))) := by
    simpa only [enc_bits,Bool.false_eq_true,ite_false] using overflowInit v n (j+2) 0 []
  have h2 : LiveReach v (H n (rep O ((j+2)+1)))
      (K 0 (n-1) (enc (false::bits true (j+2)))) := by
    simpa only [show n-1+1=n by omega,enc,enc_bits,Bool.false_eq_true,ite_false,ite_true] using
      overflowFirst v 0 (j+2) (n-1) []
  have hv : value (false::bits true (j+2)) = 2*cap (j+2) := by
    simp [value,value_ones]
  obtain ⟨w,hl,hw,h3⟩ := drain v (n-1) 0 (false::bits true (j+2)) (by omega)
  have he : w=true::(bits false (j+1) ++ [true]) := by
    apply value_inj
    · simpa [bits_len] using hl
    · simp only [value,ite_true,value_zero_one]
      omega
  subst w
  have h3' : Reach v (K 0 (n-1) (enc (false::bits true (j+2))))
      (K (n-1) 0 (enc (true::(bits false (j+1) ++ [true])))) := by
    simpa only [Nat.zero_add] using h3
  have h4 : LiveReach v (K (n-1) 0 (enc (true::(bits false (j+1) ++ [true]))))
      (G n (O ++ rep Z (j+2) ++ O)) := by
    simpa only [enc,enc_append,enc_bits,ite_true,Bool.false_eq_true,ite_false,rep,List.append_assoc,
      List.append_nil,List.nil_append,show n-1+1=n by omega] using
      Kend v (n-1) 0 0 (enc (bits false (j+1) ++ [true]))
  have h5 := postG v n (j+2) 0 []
  have h6 : LiveReach v (J n (rep O ((j+2)+1) ++ Z))
      (C (n+1) (enc (bits true (j+2) ++ [false]))) := by
    simpa only [enc_append,enc_bits,enc,ite_true,Bool.false_eq_true,ite_false,List.append_nil] using postJ v n (j+2) 0 []
  exact live_join h1 (reach_join (live_to_reach h2) (reach_join h3'
    (reach_join (live_to_reach h4) (reach_join (live_to_reach h5) (live_to_reach h6)))))

def Inv (p : Nat) (w : List Bool) : Prop :=
  2≤w.length ∧ p+value w+1=cap w.length

theorem grow (v : Variant) (p : Nat) (w : List Bool) (hi : Inv p w) :
    ∃ w', Inv (p+1) w' ∧ LiveReach v (C p (enc w)) (C (p+1) (enc w')) := by
  obtain ⟨hl,hi⟩ := hi
  by_cases hp : 0<value w
  · obtain ⟨w',hl',hv,hr⟩ := decC v p w hp
    exact ⟨w',⟨by omega,by rw [hl']; omega⟩,hr⟩
  · let j := w.length-2
    have hj : w.length=j+2 := by dsimp [j]; omega
    have he : w=bits false (j+2) := by
      apply value_inj
      · simpa only [bits_len] using hj
      · rw [value_zero]; omega
    have hn : p=cap (j+2)-1 := by rw [hj] at hi; omega
    refine ⟨bits true (j+2) ++ [false],⟨?_,?_⟩,?_⟩
    · simp [bits_len]
    · simp only [List.length_append,bits_len,List.length_cons,List.length_nil,
        value_append_zero,value_ones]
      have hcap : cap (j+2+1)=2*cap (j+2)+1 := rfl
      rw [hcap]
      have h0 : value w=0 := by omega
      rw [hj,h0] at hi
      omega
    · rw [he,hn]
      exact rollover v j

theorem never (v : Variant) (m : Machine)
    (hm : compatible (fromCodes (codes v)) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t p w, k≤t ∧ Inv p w ∧
      run0 (table v) t ⟨0,[],[]⟩ = some (C p (enc w)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨t,ht,hr⟩ := seed v
      exact ⟨t,1,[true,false],by omega,by unfold Inv; decide,by simpa [enc] using hr⟩
    | succ k ih =>
      obtain ⟨t,p,w,ht,hi,hr⟩ := ih
      obtain ⟨w',hi',hs⟩ := grow v p w hi
      obtain ⟨d,hd,hs⟩ := hs
      exact ⟨t+d,p+1,w',by omega,hi',join0 hr hs⟩
  intro n
  obtain ⟨t,p,w,ht,hi,hr⟩ := arbitrary n
  have hz : (zrun (table v) t start).map project = some (C p (enc w)) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have hrun := zrun_sound (table v) m hm t start z h
    rw [start_embed] at hrun
    rw [show t=n+(t-n) by omega,run_append] at hrun
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at hrun
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at hrun; contradiction
    | some c => rfl

#print axioms rollover
#print axioms grow
#print axioms never
end BB6.Agent48E2B20Counter
