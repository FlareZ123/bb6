import ClockOrbit
import Frontier
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def cutTape (L R : Tape) (z p : Int) : Bool :=
  if p<z then L.getD (z-p-1).toNat false else R.getD (p-z).toNat false

theorem cut_shift (L R : Tape) (x : Bool) (z p : Int) :
    cutTape (x::L) R (z+1) p = cutTape L (x::R) z p := by
  by_cases h : p<z
  · have h' : p<z+1 := by omega
    have he : (z+1-p-1).toNat=(z-p-1).toNat+1 := by omega
    simp [cutTape,h,h',he,List.getD_cons_succ]
  by_cases h0 : p=z
  · subst p
    have h' : z<z+1 := by omega
    have he : (z+1-z-1).toNat=0 := by omega
    simp [cutTape,h',he]
  · have h' : ¬p<z+1 := by omega
    have he : (p-z).toNat=(p-(z+1)).toNat+1 := by omega
    simp [cutTape,h,h',he,List.getD_cons_succ]

theorem cut_write_right (L R : Tape) (x w : Bool) (z p : Int) :
    cutTape L (w::R) z p = if p=z then w else cutTape L (x::R) z p := by
  by_cases h : p<z
  · have hn : p≠z := by omega
    simp [cutTape,h,hn]
  by_cases h0 : p=z
  · subst p; simp [cutTape]
  · have he : (p-z).toNat=((p-z-1).toNat)+1 := by omega
    simp only [cutTape,if_neg h,if_neg h0]
    rw [he,List.getD_cons_succ,List.getD_cons_succ]

theorem cut_write_left (L R : Tape) (x w : Bool) (z p : Int) :
    cutTape (w::L) R z p = if p=z-1 then w else cutTape (x::L) R z p := by
  have h1 := cut_shift L R w (z-1) p
  have h2 := cut_shift L R x (z-1) p
  have hz : z-1+1=z := by omega
  rw [hz] at h1 h2
  rw [h1,h2]
  exact cut_write_right L R x w (z-1) p

theorem right_take {R : Tape} {x : Bool} {R' : Tape}
    (h : takeCell true R=some (x,R')) (L : Tape) (z p : Int) :
    cutTape L R z p = cutTape L (x::R') z p := by
  cases R with
  | cons y ys =>
    simp [takeCell] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | nil =>
    simp [takeCell] at h
    obtain ⟨rfl,rfl⟩ := h
    unfold cutTape
    split
    · rfl
    · cases (p-z).toNat <;> simp [List.getD_cons_succ]

theorem left_take {L : Tape} {x : Bool} {L' : Tape}
    (h : takeCell true L=some (x,L')) (R : Tape) (z p : Int) :
    cutTape L R z p = cutTape (x::L') R z p := by
  cases L with
  | cons y ys =>
    simp [takeCell] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | nil =>
    simp [takeCell] at h
    obtain ⟨rfl,rfl⟩ := h
    unfold cutTape
    split
    · cases (z-p-1).toNat <;> simp [List.getD_cons_succ]
    · rfl

def headAt (c : Cfg) (z : Int) : Int := if c.dr then z else z-1

def embed (c : Cfg) (z : Int) : BB6Coverage.Config :=
  ⟨Fin.ofNat 6 c.q, headAt c z, cutTape c.L c.R z⟩

def literal : BB6Coverage.Machine := fun (q,b) =>
  (delta q.val b).map (fun (p,dr,w) => ⟨w,dr,Fin.ofNat 6 p⟩)

def moveCut (c : Cfg) (z : Int) (dr : Bool) : Int :=
  headAt c z + (if dr then 1 else 0)

theorem take_some (l : Tape) : ∃ x l', takeCell true l=some (x,l') := by
  cases l <;> exact ⟨_,_,rfl⟩

theorem delta_valid {q p : Nat} {b dr w : Bool}
    (h : delta q b=some (p,dr,w)) : p<6 := by
  unfold delta at h
  split at h <;> simp_all <;> omega

theorem read_right (L R R' : Tape) (x : Bool) (z : Int)
    (h : takeCell true R=some (x,R')) : cutTape L R z z=x := by
  rw [right_take h L z z]
  simp [cutTape]

theorem read_left (L L' R : Tape) (x : Bool) (z : Int)
    (h : takeCell true L=some (x,L')) : cutTape L R z (z-1)=x := by
  rw [left_take h R z (z-1)]
  have he : (z-(z-1)-1).toNat=0 := by omega
  have hh : z-1<z := by omega
  simp [cutTape,hh,he]

theorem put_right_right (q p : Nat) (L R R' : Tape) (x w : Bool) (z : Int)
    (h : takeCell true R=some (x,R')) :
    embed (put p true w L R') (z+1) =
      BB6Coverage.applyMove (embed ⟨q,true,L,R⟩ z) ⟨w,true,Fin.ofNat 6 p⟩ := by
  change BB6Coverage.Config.mk (Fin.ofNat 6 p) (z+1) (cutTape (w::L) R' (z+1)) =
    ⟨Fin.ofNat 6 p,z+1,fun y => if y=z then w else cutTape L R z y⟩
  congr 1
  funext y
  rw [cut_shift,cut_write_right,right_take h L z y]

theorem put_right_left (q p : Nat) (L R R' : Tape) (x w : Bool) (z : Int)
    (h : takeCell true R=some (x,R')) :
    embed (put p false w L R') z =
      BB6Coverage.applyMove (embed ⟨q,true,L,R⟩ z) ⟨w,false,Fin.ofNat 6 p⟩ := by
  change BB6Coverage.Config.mk (Fin.ofNat 6 p) (z-1) (cutTape L (w::R') z) =
    ⟨Fin.ofNat 6 p,z+(-1),fun y => if y=z then w else cutTape L R z y⟩
  have hz : z+(-1)=z-1 := by omega
  rw [hz]
  congr 1
  funext y
  rw [cut_write_right,right_take h L z y]

theorem put_left_right (q p : Nat) (L L' R : Tape) (x w : Bool) (z : Int)
    (h : takeCell true L=some (x,L')) :
    embed (put p true w L' R) z =
      BB6Coverage.applyMove (embed ⟨q,false,L,R⟩ z) ⟨w,true,Fin.ofNat 6 p⟩ := by
  change BB6Coverage.Config.mk (Fin.ofNat 6 p) z (cutTape (w::L') R z) =
    ⟨Fin.ofNat 6 p,z-1+1,fun y => if y=z-1 then w else cutTape L R z y⟩
  have hz : z-1+1=z := by omega
  rw [hz]
  congr 1
  funext y
  rw [cut_write_left,left_take h R z y]

theorem put_left_left (q p : Nat) (L L' R : Tape) (x w : Bool) (z : Int)
    (h : takeCell true L=some (x,L')) :
    embed (put p false w L' R) (z-1) =
      BB6Coverage.applyMove (embed ⟨q,false,L,R⟩ z) ⟨w,false,Fin.ofNat 6 p⟩ := by
  change BB6Coverage.Config.mk (Fin.ofNat 6 p) (z-1-1) (cutTape L' (w::R) (z-1)) =
    ⟨Fin.ofNat 6 p,z-1+(-1),fun y => if y=z-1 then w else cutTape L R z y⟩
  have hz' : z-1+(-1)=z-1-1 := by omega
  rw [hz']
  congr 1
  funext y
  have hs := cut_shift L' R w (z-1) y
  have hz : z-1+1=z := by omega
  rw [hz] at hs
  rw [←hs,cut_write_left,left_take h R z y]

theorem step_bridge (c : Cfg) (z : Int) (hq : c.q<6) :
    BB6Coverage.rawStep literal (embed c z) =
      (step true c).map (fun e => embed e (moveCut c z e.dr)) := by
  rcases c with ⟨q,dr,L,R⟩
  have hq' : (Fin.ofNat 6 q).val=q := Nat.mod_eq_of_lt hq
  cases dr
  · obtain ⟨x,L',hx⟩ := take_some L
    have hr := read_left L L' R x z hx
    have hread : BB6Coverage.readSlot (embed ⟨q,false,L,R⟩ z) = (Fin.ofNat 6 q,x) := by
      change (Fin.ofNat 6 q,cutTape L R z (z-1))=_
      rw [hr]
    rw [BB6Coverage.rawStep,hread]
    change (Option.map (BB6Coverage.applyMove (embed ⟨q,false,L,R⟩ z))
      ((delta (Fin.ofNat 6 q).val x).map (fun (p,d,w) => ⟨w,d,Fin.ofNat 6 p⟩))) = _
    rw [hq']
    cases hd : delta q x with
    | none => simp [step,hx,hd]
    | some t =>
      rcases t with ⟨p,d,w⟩
      have hs : step true ⟨q,false,L,R⟩=some (put p d w L' R) := by
        simp [step,hx,hd]
      rw [hs]
      cases d
      · change some (BB6Coverage.applyMove (embed ⟨q,false,L,R⟩ z) ⟨w,false,Fin.ofNat 6 p⟩) =
          some (embed (put p false w L' R) (z-1+0))
        rw [Int.add_zero,put_left_left q p L L' R x w z hx]
      · change some (BB6Coverage.applyMove (embed ⟨q,false,L,R⟩ z) ⟨w,true,Fin.ofNat 6 p⟩) =
          some (embed (put p true w L' R) (z-1+1))
        rw [show z-1+1=z by omega,put_left_right q p L L' R x w z hx]
  · obtain ⟨x,R',hx⟩ := take_some R
    have hr := read_right L R R' x z hx
    have hread : BB6Coverage.readSlot (embed ⟨q,true,L,R⟩ z) = (Fin.ofNat 6 q,x) := by
      change (Fin.ofNat 6 q,cutTape L R z z)=_
      rw [hr]
    rw [BB6Coverage.rawStep,hread]
    change (Option.map (BB6Coverage.applyMove (embed ⟨q,true,L,R⟩ z))
      ((delta (Fin.ofNat 6 q).val x).map (fun (p,d,w) => ⟨w,d,Fin.ofNat 6 p⟩))) = _
    rw [hq']
    cases hd : delta q x with
    | none => simp [step,hx,hd]
    | some t =>
      rcases t with ⟨p,d,w⟩
      have hs : step true ⟨q,true,L,R⟩=some (put p d w L R') := by
        simp [step,hx,hd]
      rw [hs]
      cases d
      · change some (BB6Coverage.applyMove (embed ⟨q,true,L,R⟩ z) ⟨w,false,Fin.ofNat 6 p⟩) =
          some (embed (put p false w L R') (z+0))
        rw [Int.add_zero,put_right_left q p L R R' x w z hx]
      · change some (BB6Coverage.applyMove (embed ⟨q,true,L,R⟩ z) ⟨w,true,Fin.ofNat 6 p⟩) =
          some (embed (put p true w L R') (z+1))
        rw [put_right_right q p L R R' x w z hx]

theorem step_valid (c d : Cfg) (h : step true c=some d) : d.q<6 := by
  rcases c with ⟨q,dr,L,R⟩
  cases dr
  · obtain ⟨x,L',hx⟩ := take_some L
    cases hd : delta q x with
    | none => simp [step,hx,hd] at h
    | some t =>
      rcases t with ⟨p,dr,w⟩
      have hp := delta_valid hd
      have he : step true ⟨q,false,L,R⟩=some (put p dr w L' R) := by simp [step,hx,hd]
      rw [he] at h
      cases h
      cases dr <;> exact hp
  · obtain ⟨x,R',hx⟩ := take_some R
    cases hd : delta q x with
    | none => simp [step,hx,hd] at h
    | some t =>
      rcases t with ⟨p,dr,w⟩
      have hp := delta_valid hd
      have he : step true ⟨q,true,L,R⟩=some (put p dr w L R') := by simp [step,hx,hd]
      rw [he] at h
      cases h
      cases dr <;> exact hp

theorem raw_succ_left (m : BB6Coverage.Machine) (n : Nat) (c : BB6Coverage.Config) :
    BB6Coverage.run m (n+1) c=(BB6Coverage.rawStep m c).bind (BB6Coverage.run m n) := by
  induction n generalizing c with
  | zero => simp [BB6Coverage.run]
  | succ n ih =>
    rw [BB6Coverage.run,ih]
    cases hs : BB6Coverage.rawStep m c <;> simp [BB6Coverage.run,hs]

theorem exec_bridge (n : Nat) (c : Cfg) (z : Int) (hq : c.q<6) :
    (BB6Coverage.run literal n (embed c z)).isSome=(exec true n c).isSome := by
  induction n generalizing c z with
  | zero => rfl
  | succ n ih =>
    rw [raw_succ_left,step_bridge c z hq,exec]
    cases hs : step true c with
    | none => rfl
    | some d =>
      change (BB6Coverage.run literal n (embed d (moveCut c z d.dr))).isSome=(exec true n d).isSome
      exact ih d (moveCut c z d.dr) (step_valid c d hs)

theorem embed_blank : embed blankCfg 0=BB6Coverage.blank := by
  change BB6Coverage.Config.mk 0 0 (cutTape [] [] 0)=⟨0,0,fun _=>false⟩
  congr 1
  funext x
  unfold cutTape
  split <;> rfl

theorem blank_exec_bridge (n : Nat) :
    (BB6Coverage.run literal n BB6Coverage.blank).isSome=(exec true n blankCfg).isSome := by
  rw [←embed_blank]
  exact exec_bridge n blankCfg 0 (by decide)

theorem exec_complete {blank n c d} (h : Run blank n c d) :
    exec blank n c=some d := by
  induction h with
  | nil => rfl
  | cons hs hr ih => simp [exec,hs,ih]

theorem exec_succ_right (n : Nat) (c : Cfg) :
    exec true (n+1) c=(exec true n c).bind (step true) := by
  induction n generalizing c with
  | zero => simp [exec]
  | succ n ih =>
    change (step true c).bind (exec true (n+1)) = ((step true c).bind (exec true n)).bind (step true)
    cases hs : step true c with
    | none => rfl
    | some d => exact ih d

theorem literal_halts_iff (n : Nat) :
    BB6Coverage.HaltsAfter literal n ↔ HaltsAt n := by
  unfold BB6Coverage.HaltsAfter HaltsAt
  have hn := blank_exec_bridge n
  have hn1 := blank_exec_bridge (n+1)
  constructor
  · rintro ⟨hl,hh⟩
    rw [hn] at hl
    have hh' : (exec true (n+1) blankCfg).isSome=false := by
      rw [←hn1,hh]; rfl
    cases he : exec true n blankCfg with
    | none => simp [he] at hl
    | some c =>
      refine ⟨c,exec_sound he,?_⟩
      rw [exec_succ_right,he] at hh'
      cases hs : step true c <;> simp_all
  · rintro ⟨c,h,hc⟩
    have he := exec_complete h
    constructor
    · rw [hn,he]; rfl
    · have hh : (BB6Coverage.run literal (n+1) BB6Coverage.blank).isSome=false := by
        rw [hn1,exec_succ_right,he]
        simp [hc]
      cases hr : BB6Coverage.run literal (n+1) BB6Coverage.blank <;> simp_all

theorem literal_clock (n : Nat) :
    BB6Coverage.HaltsAfter literal n ↔
      ∃ D t, Trace 1 1 t (D+1) D ∧ n=70+t+haltCost D := by
  rw [literal_halts_iff,blank_halt_iff]

theorem literal_terminal_bound {n : Nat} (h : BB6Coverage.HaltsAfter literal n) :
    ∃ D t, Trace 1 1 t (D+1) D ∧ n=70+t+haltCost D ∧ 2*(n+1)+203≤cube (2*D+7) :=
  blank_halt_bounded_by_terminal ((literal_halts_iff n).mp h)

-- This is the exact remaining obligation for a uniform physical score bound.
theorem literal_decided_of_terminal_bound (B : Nat)
    (h : ∀ D t, Trace 1 1 t (D+1) D → cube (2*D+7)≤2*B+203) :
    BB6Coverage.DecidedBelow B literal := by
  classical
  by_cases hn : BB6Coverage.NeverHalts literal
  · exact Or.inl hn
  · right
    unfold BB6Coverage.NeverHalts at hn
    obtain ⟨k,hk⟩ := Classical.not_forall.mp hn
    have hs : ∃ n, BB6Coverage.HaltsAfter literal n := by
      induction k with
      | zero => simp [BB6Coverage.run] at hk
      | succ k ih =>
        cases hr : BB6Coverage.run literal k BB6Coverage.blank with
        | none => exact ih (by simp [hr])
        | some c =>
          exact ⟨k,by simp [BB6Coverage.HaltsAfter,hr]; cases he : BB6Coverage.run literal (k+1) BB6Coverage.blank <;> simp_all⟩
    obtain ⟨n,hs⟩ := hs
    obtain ⟨D,t,ht,hclock,hbudget⟩ := literal_terminal_bound hs
    have hb := h D t ht
    exact ⟨n,by omega,hs⟩

#print axioms step_bridge
#print axioms literal_clock
#print axioms literal_terminal_bound
#print axioms literal_decided_of_terminal_bound
end BB6.Agent2F321Clock
