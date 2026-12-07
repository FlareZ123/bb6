import R39RepeatFeed
namespace BB6.Agent32R39SymbolicSound
open BB6.Agent30R39RepeatFeed

def ZeroPad (x y : Word) : Prop :=
  ∃ l r : Nat, x = List.replicate l 0 ++ y ++ List.replicate r 0

theorem dropZero (w : Word) :
    ∃ n : Nat, w = List.replicate n 0 ++ w.dropWhile (· == 0) := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons a w ih =>
    by_cases h : a = 0
    · subst a
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      change 0::w = 0::(List.replicate n 0 ++ w.dropWhile (·==0))
      exact congrArg (List.cons 0) hn
    · have hb : (a==0) = false := by simpa using h
      exact ⟨0, by simp [List.dropWhile,hb]⟩

theorem rep_snoc (w : Word) (k : Nat) :
    rep w k ++ w = w ++ rep w k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp only [rep,List.append_assoc]; rw [ih]

theorem reverse_rep (w : Word) (k : Nat) :
    (rep w k).reverse = rep w.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep,List.reverse_append,ih]; exact rep_snoc _ _

theorem eval_rotate (P us ss : Word) (u : Nat) (k : Nat) :
    eval ⟨P, u::us, u::ss⟩ k = eval ⟨P++[u], us++[u], ss⟩ k := by
  have hh := congrArg (fun z : Word => P ++ z ++ ss) (rotate u us k)
  simpa only [eval,List.append_assoc,List.singleton_append] using hh

theorem trim_sound (a v b : Word) (k : Nat) :
    ZeroPad (a ++ rep v k ++ b).reverse
      (eval ⟨b.reverse.dropWhile (·==0), v.reverse, (a.dropWhile (·==0)).reverse⟩ k) := by
  obtain ⟨l,hl⟩ := dropZero b.reverse
  obtain ⟨r,hr⟩ := dropZero a
  refine ⟨l,r,?_⟩
  simp only [List.reverse_append,reverse_rep,eval]
  calc
    b.reverse ++ (rep v.reverse k ++ a.reverse) =
        (List.replicate l 0 ++ b.reverse.dropWhile (·==0)) ++
          (rep v.reverse k ++ a.reverse) := by rw [← hl]
    _ = _ := by
      have ha : a.reverse = (a.dropWhile (·==0)).reverse ++ List.replicate r 0 := by
        simpa using congrArg List.reverse hr
      rw [ha]
      simp only [List.append_assoc]

theorem symbolicSweep_sound (tr : Trans) (fuel : Nat) (x y : Sym) (c d : Nat)
    (h : symbolicSweep tr fuel x = some (y,c,d)) (k : Nat) :
    ∃ out : Word, feed tr 0 (pad ++ eval x k ++ pad) = some (1,out,c+d*k) ∧
      ZeroPad out.reverse (eval y k) := by
  induction fuel generalizing x y c d with
  | zero => simp [symbolicSweep] at h
  | succ f ih =>
    simp only [symbolicSweep] at h
    cases hp : feed tr 0 (pad++x.P) with
    | none => simp [hp] at h
    | some ra =>
      obtain ⟨p,a,ca⟩ := ra
      cases hu : feed tr p x.U with
      | none => simp [hp,hu] at h
      | some rv =>
        obtain ⟨q,v,cv⟩ := rv
        by_cases he : q=p
        · subst q
          cases hs : feed tr p (x.S++pad) with
          | none => simp [hp,hu,hs] at h
          | some rb =>
            obtain ⟨z,b,cb⟩ := rb
            simp [hp,hu,hs] at h
            obtain ⟨⟨⟨rfl,_⟩,_⟩,rfl,rfl,rfl⟩ := h
            refine ⟨a++rep v k++b,?_,trim_sound a v b k⟩
            have hh := feed_family tr 0 p 1 (pad++x.P) x.U (x.S++pad) a v b ca cv cb hp hu hs k
            simpa [eval,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
        · simp [hp,hu,he] at h
          cases hx : x.U with
          | nil => simp [hx] at h
          | cons u us =>
            cases hy : x.S with
            | nil => simp [hx,hy] at h
            | cons s ss =>
              by_cases hs : u=s
              · subst s
                simp [hx,hy] at h
                obtain ⟨out,hf,ht⟩ := ih _ _ _ _ h
                refine ⟨out,?_,ht⟩
                have eq : eval x k = eval ⟨x.P++[u],us++[u],ss⟩ k := by
                  cases x with
                  | mk P U S =>
                    simp at hx hy
                    subst U; subst S
                    exact eval_rotate P us ss u k
                rw [eq]
                exact hf
              · simp [hx,hy,hs] at h

#print axioms symbolicSweep_sound

/-- A concrete sweep edge, with precisely the cost and harmless exterior zeros. -/
def Sweep (back : Bool) (x y : Word) (cost : Nat) : Prop :=
  ∃ out : Word, feed (if back then transT else transC) 0 (pad ++ x ++ pad) =
      some (1,out,cost) ∧ ZeroPad out.reverse y

inductive SweepChain : Nat → Bool → Word → Word → Nat → Prop where
  | nil (back w) : SweepChain 0 back w w 0
  | cons {n back x y z c d} : Sweep back x y c →
      SweepChain n (!back) y z d → SweepChain (n+1) back x z (c+d)

theorem epoch_sound (n : Nat) (back : Bool) (x y : Sym) (a b A B : Nat)
    (h : epoch n back x a b = some (y,A,B)) (k : Nat) :
    ∃ c, SweepChain n back (eval x k) (eval y k) c ∧
      A+B*k = a+b*k+c := by
  induction n generalizing back x y a b A B with
  | zero =>
    simp [epoch] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨0,.nil _ _,by simp⟩
  | succ n ih =>
    simp only [epoch] at h
    cases hs : symbolicSweep (if back then transT else transC) (x.S.length+1) x with
    | none => simp [hs] at h
    | some res =>
      obtain ⟨w,c,d⟩ := res
      simp [hs] at h
      obtain ⟨t,ht,he⟩ := ih (!back) w y (a+c) (b+d) A B h
      refine ⟨c+d*k+t,.cons (symbolicSweep_sound _ _ _ _ _ _ hs k) ht,?_⟩
      rw [he,Nat.add_mul]
      omega

def finalSym : Sym :=
  ⟨seed.P ++ List.replicate 14 1,seed.U,List.replicate 150 1 ++ seed.S⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_epoch : epoch 240 true seed 0 0 = some (finalSym,15608,11726) := by
  decide +kernel

theorem rep_replicate (v n k : Nat) :
    rep (List.replicate n v) k = List.replicate (n*k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]

theorem final_eval (k : Nat) : eval finalSym k = eval seed (k+1) := by
  simp only [eval,finalSym,seed,rep_replicate,List.append_assoc]
  simp only [Nat.mul_succ]
  rw [← List.append_assoc (List.replicate (164*k) 1), List.replicate_append_replicate]
  rw [← List.append_assoc (List.replicate 14 1), List.replicate_append_replicate]
  rw [show 14 + (164*k+150) = 164*k+164 by omega]

theorem affine_epoch (k : Nat) :
    SweepChain 240 true (eval seed k) (eval seed (k+1)) (15608+11726*k) := by
  obtain ⟨c,h,hc⟩ := epoch_sound 240 true seed finalSym 0 0 15608 11726 exact_epoch k
  rw [final_eval] at h
  have hc' : c = 15608+11726*k := by omega
  simpa only [hc'] using h

#print axioms affine_epoch

end BB6.Agent32R39SymbolicSound
