import F126RunOrbit


namespace BB6.Agent26F126TraceLift
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section BB6.Agent26F126Normalized
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunModel
open BB6.Agent26F126RunOrbit BB6.Agent26F126HeadLift
open BB6.Agent26F126SweepTransducer

def grow (w : Word) (d : Nat) : Word := ⟨w.u+d,w.mode,w.rs⟩

private theorem ones_add (a b : Nat) : ones (a+b)=ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b)=(true::ones a)++ones b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k=ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl

private theorem lead_ones (n : Nat) (L : List Bool) :
    lead (ones n++L)=n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L))=n+1+lead L
    rw [lead,ih]
    omega

theorem render_grow (w : Word) (d : Nat) (hu : 3≤w.u) :
    render (grow w d)=ones (2*d)++render w := by
  have h : tip (w.u+d) w.mode=2*d+tip w.u w.mode := by
    cases hm : w.mode <;> simp [tip,hm] <;> omega
  simp only [grow,render,encode,h,ones_add,List.append_assoc]

def isReset (w : Word) : Bool :=
  match ordinary w with
  | some (y,_) => y==3
  | none => false

/-- A direct step carries arbitrary coordinate increments unchanged. A
    reset carries every even increment 2d to 3d, with the same emitted bit.
    This is an original-source theorem for all natural parameters. -/
theorem next_lift (w v : Word) (h : next w=some v) (d : Nat) :
    OddNormalized (render (grow w (if isReset w then 2*d else d)))
      (render (grow v (if isReset w then 3*d else d))) := by
  unfold next at h
  split at h
  next hw =>
    have hu := hw.1
    have hlead : lead (render w)=tip w.u w.mode := lead_encode _ _ hw.2
    split at h
    next ho => simp at h
    next y rs ho =>
      have hs := ordinary_sound w y rs (by omega) ho
      split at h
      next hy =>
        subst y
        have hflag : isReset w=true := by simp [isReset,ho]
        rw [hflag]
        simp only [if_true]
        cases rs with
        | nil => simp at h
        | cons gx rest =>
          rcases gx with ⟨g,x⟩
          simp only at h
          split at h
          next hg =>
            have hv := Option.some.inj h
            subst v
            let L := ones (x-1)++tapeTail rest
            have hx : ones x=true::ones (x-1) := by
              cases x with
              | zero => omega
              | succ x => rfl
            have he : encode 3 ((g,x)::rest)=one3++zeros g++true::L := by
              simp only [encode,tapeTail,hx,L,List.append_assoc]
              rfl
            have hh := grow_reset hs g L (by omega) he (2*d)
            rw [←render_grow w (2*d) (by omega)] at hh
            let n := 2*(w.u+2*d)-5
            have hg' : g+2*(2*d)=n-2 := by dsimp [n]; omega
            rw [hg'] at hh
            have hdiv : 3*(w.u/2)+3*d=3*((w.u+2*d)/2) := by omega
            have hmod : (w.u+2*d)%2=w.u%2 := by omega
            have hv : render (grow ⟨3*(w.u/2),false,(1+2*(w.u%2),x)::rest⟩ (3*d))=resetOut n L := by
              rw [show n=2*(w.u+2*d)-5 by rfl,reset_parameter (w.u+2*d) L (by omega),hmod]
              simp only [grow,render,encode,tapeTail,hx,L,List.append_assoc,hdiv]
              rfl
            rw [hv]
            refine .reset _ n L hh ?_ ?_ ?_ rfl
            · rw [render_grow w (2*d) (by omega),lead_ones,hlead]
              cases hm : w.mode <;> simp [tip,n,hm] <;> omega
            · dsimp [n]; omega
            · dsimp [n]; omega
          next hg => simp at h
      next hy =>
        have hflag : isReset w=false := by simp [isReset,ho,hy]
        rw [hflag]
        simp only [Bool.false_eq_true,if_false]
        split at h
        next hg =>
          have hv := Option.some.inj h
          subst v
          have htip : 3≤y := by
            cases hm : w.mode <;> simp [tip,hm] at hg <;> omega
          have htip' : tip (coordinate y) (y%2==1)=y := by
            by_cases hpar : y%2=1 <;> simp [tip,coordinate,hpar] <;> omega
          have hren : render ⟨coordinate y,y%2==1,rs⟩=encode y rs := by
            unfold render
            rw [htip']
          have hcoord : 3≤coordinate y := by unfold coordinate; omega
          have h6 : 6≤lead (encode y rs) := by
            rw [lead_encode _ _ hg.2]
            cases hm : w.mode <;> simp [tip,hm] at hg <;> omega
          rw [render_grow w d (by omega),render_grow _ d hcoord,hren]
          refine .direct _ (grow_direct hs h6 d) ?_
          rw [lead_ones,lead_ones,hlead,lead_encode _ _ hg.2]
          omega
        next hg => simp at h
  next hw => simp at h

def countWalk : Nat → Word → Option (Nat × Word)
  | 0,w => some (0,w)
  | n+1,w =>
    match next w with
    | none => none
    | some w' =>
      match countWalk n w' with
      | none => none
      | some (k,v) => some (k+(if isReset w then 1 else 0),v)

/-- A finite trace containing k resets extends to an infinite progression
    of starting coordinates, with endpoint slope 3^k. No assumption about
    the omitted high head bits is needed. -/
theorem count_lift (steps : Nat) (w v : Word) (k d : Nat)
    (h : countWalk steps w=some (k,v)) :
    ∃ t, steps≤t ∧
      run0 p t (rightBlank (render (grow w (2^k*d)))) =
        some (rightBlank (render (grow v (3^k*d)))) := by
  induction steps generalizing w v k d with
  | zero =>
    simp [countWalk] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,by omega,rfl⟩
  | succ steps ih =>
    cases he : next w with
    | none => simp [countWalk,he] at h
    | some w' =>
      cases hc : countWalk steps w' with
      | none => simp [countWalk,he,hc] at h
      | some kv =>
        rcases kv with ⟨k',v'⟩
        cases hr : isReset w
        · simp [countWalk,he,hc,hr] at h
          obtain ⟨rfl,rfl⟩ := h
          have hs := next_lift w w' he (2^k'*d)
          simp only [hr,if_false] at hs
          obtain ⟨s,hpos,hsr⟩ := normalized_sound hs.toNormalized
          obtain ⟨t,ht,htr⟩ := ih w' v' k' d hc
          exact ⟨s+t,by omega,join0 hsr htr⟩
        · simp [countWalk,he,hc,hr] at h
          obtain ⟨hk,rfl⟩ := h
          subst k
          have hs := next_lift w w' he (2^k'*d)
          simp only [hr,if_true] at hs
          obtain ⟨s,hpos,hsr⟩ := normalized_sound hs.toNormalized
          obtain ⟨t,ht,htr⟩ := ih w' v' k' (3*d) hc
          have h2 : 2^(k'+1)*d=2*(2^k'*d) := by rw [Nat.pow_succ]; ac_rfl
          have h3 : 3^(k'+1)*d=3^k'*(3*d) := by rw [Nat.pow_succ]; ac_rfl
          have hjoin : 3*(2^k'*d)=2^k'*(3*d) := by ac_rfl
          rw [hjoin] at hsr
          rw [h2,h3]
          exact ⟨s+t,by omega,join0 hsr htr⟩

/-- Compose compact checked chunks without re-evaluating the whole trace. -/
theorem count_append (a b : Nat) (w mid v : Word) (k l : Nat)
    (h1 : countWalk a w=some (k,mid)) (h2 : countWalk b mid=some (l,v)) :
    countWalk (a+b) w=some (k+l,v) := by
  induction a generalizing w k with
  | zero =>
    simp [countWalk] at h1
    obtain ⟨rfl,rfl⟩ := h1
    simpa using h2
  | succ a ih =>
    cases he : next w with
    | none => simp [countWalk,he] at h1
    | some w' =>
      cases hc : countWalk a w' with
      | none => simp [countWalk,he,hc] at h1
      | some kv =>
        rcases kv with ⟨k',mid'⟩
        simp [countWalk,he,hc] at h1
        obtain ⟨hk,rfl⟩ := h1
        have h := ih w' k' hc
        rw [Nat.succ_add]
        simp only [countWalk,he,h,Option.some.injEq,Prod.mk.injEq, and_true]
        omega

/-- At the final even-tip gate, any positive second gap guarantees an
    E0 undefined query. The tail and large coordinate are unconstrained. -/
theorem even_gate (u g x : Nat) (rs : Runs) (hu : 4≤u) :
    run0 p (17+8*(u-4))
      (rightBlank (render ⟨u,false,(1,2)::(g+1,x)::rs⟩))=none := by
  have he : render ⟨u,false,(1,2)::(g+1,x)::rs⟩ =
      one4++rep pair (u-4)++[false,true,true,false]++
        (zeros g++ones x++tapeTail rs) := by
    simp only [render,tip,if_false,Bool.false_eq_true,encode,tapeTail,pair_ones]
    rw [show one4=ones 4 by rfl,←ones_add,show 4+2*(u-4)=2*u-4 by omega]
    simp only [List.append_assoc]
    rfl
  rw [he]
  let k := u-4
  let L := zeros g++ones x++tapeTail rs
  have h0 := start_even k ([false,true,true,false]++L)
  have h1 : run0 p 8 (frameA ([false,true,true,false]++L) (one3++rep pair k))=none := by rfl
  have h : run0 p ((9+8*k)+8)
      (rightBlank (one4++rep pair k++([false,true,true,false]++L))) = none := by
    rw [run0_add,h0]
    exact h1
  simpa only [k,L,List.append_assoc,show 9+8*(u-4)+8=17+8*(u-4) by omega] using h

#print axioms render_grow
#print axioms next_lift
#print axioms count_lift
#print axioms count_append
#print axioms even_gate
end BB6.Agent26F126TraceLift
