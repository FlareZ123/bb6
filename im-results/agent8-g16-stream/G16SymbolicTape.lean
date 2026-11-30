import G16TapeKernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16SymbolicTape
open BB6Coverage G16TapeKernel

structure Lin where
  c : Nat
  a : Nat
  b : Nat
  d : Nat
  deriving DecidableEq, Repr

def k (n : Nat) : Lin := ⟨n,0,0,0⟩
def plus (x y : Lin) : Lin := ⟨x.c+y.c,x.a+y.a,x.b+y.b,x.d+y.d⟩
def pred (x : Lin) : Lin := ⟨x.c-1,x.a,x.b,x.d⟩
def ev (x : Lin) (u v w : Nat) : Nat := u*x.a+v*x.b+w*x.d+x.c

@[simp] theorem ev_k (n u v w : Nat) : ev (k n) u v w=n := by simp [ev,k]
@[simp] theorem ev_plus (x y : Lin) (u v w : Nat) :
    ev (plus x y) u v w=ev x u v w+ev y u v w := by
  simp only [ev,plus,Nat.mul_add]; omega
@[simp] theorem ev_pred (x : Lin) (u v w : Nat) (h : 0<x.c) :
    ev (pred x) u v w+1=ev x u v w := by simp only [ev,pred]; omega

inductive S where
  | blank : S
  | lvar : S
  | rvar : S
  | run : Bool → Lin → S → S
  deriving DecidableEq, Repr

def interp (u v w : Nat) (L R : Side) : S → Side
  | .blank => zero
  | .lvar => L
  | .rvar => R
  | .run b n t => rep b (ev n u v w) (interp u v w L R t)

/-- Canonical prepend, with exact opaque-tail semantics. -/
def prepend (b : Bool) (n : Lin) (t : S) : S :=
  if n=k 0 then t else
  match t with
  | .blank => if b then .run b n t else .blank
  | .run d m t' => if b=d then .run b (plus n m) t' else .run b n t
  | _ => .run b n t

@[simp] theorem prepend_sound (b : Bool) (n : Lin) (t : S) (u v w : Nat) (L R : Side) :
    interp u v w L R (prepend b n t)=rep b (ev n u v w) (interp u v w L R t) := by
  unfold prepend
  by_cases hn : n=k 0
  · simp [hn]
  · simp only [hn,ite_false]
    cases t with
    | blank => cases b <;> simp [interp]
    | lvar => rfl
    | rvar => rfl
    | run d m t =>
      by_cases hb : b=d
      · subst d; simp [interp,rep_add]
      · simp [hb,interp]

def norm : S → S
  | .run b n t => prepend b n (norm t)
  | t => t

@[simp] theorem norm_sound (t : S) (u v w : Nat) (L R : Side) :
    interp u v w L R (norm t)=interp u v w L R t := by
  induction t with
  | blank | lvar | rvar => rfl
  | run b n t ih => simp [norm,interp,ih]

/-- Reads only a bit known for every natural valuation; a zero-constant
    nonzero affine run must be split externally. -/
def uncons : S → Option (Bool × S)
  | .blank => some (false,.blank)
  | .run b n t => if 0<n.c then some (b,prepend b (pred n) t) else none
  | _ => none

theorem uncons_sound (t : S) (b : Bool) (s : S) (h : uncons t=some (b,s))
    (u v w : Nat) (L R : Side) :
    interp u v w L R t=push b (interp u v w L R s) := by
  cases t with
  | blank =>
    simp [uncons] at h
    obtain ⟨rfl,rfl⟩ := h
    exact push_zero.symm
  | lvar | rvar => simp [uncons] at h
  | run d n t =>
    simp only [uncons] at h
    by_cases hn : 0<n.c
    · simp [hn] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [interp,prepend_sound]
      rw [← rep_succ,ev_pred _ _ _ _ hn]
    · simp [hn] at h

/-- Extract the complete leading run of ones and the following known bit. -/
def leftRun (t : S) : Option (Lin × Bool × S) :=
  match t with
  | .run true n s => (uncons s).map (fun p => (n,p.1,p.2))
  | _ => (uncons t).map (fun p => (k 0,p.1,p.2))

theorem leftRun_sound (t : S) (n : Lin) (b : Bool) (s : S)
    (h : leftRun t=some (n,b,s)) (u v w : Nat) (L R : Side) :
    interp u v w L R t=rep true (ev n u v w) (push b (interp u v w L R s)) := by
  cases t with
  | run d m t =>
    cases d with
    | true =>
      simp only [leftRun] at h
      cases ht : uncons t with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨c,r⟩
        simp [ht] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        simp only [interp,uncons_sound _ _ _ ht]
    | false =>
      simp only [leftRun] at h
      cases ht : uncons (S.run false m t) with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨c,r⟩
        simp [ht] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        simpa using uncons_sound _ _ _ ht u v w L R
  | blank =>
    simp [leftRun,uncons] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    simp [interp]
  | lvar | rvar => simp [leftRun,uncons] at h

structure SZ where
  q : Fin 6
  l : S
  r : S
  deriving DecidableEq, Repr

def zi (u v w : Nat) (L R : Side) (s : SZ) : Z :=
  ⟨s.q,interp u v w L R s.l,interp u v w L R s.r⟩

def normZ (s : SZ) : SZ := ⟨s.q,norm s.l,norm s.r⟩
@[simp] theorem normZ_sound (s : SZ) (u v w : Nat) (L R : Side) :
    zi u v w L R (normZ s)=zi u v w L R s := by simp [zi,normZ]

/-- One successful symbolic sweep or move. It never consults an opaque
    tail, and unknown bits make the checker fail, never accept. -/
def sstep (m : Machine) (s : SZ) : Option (Lin × SZ) := do
  let (b,r) ← uncons s.r
  let v ← m (s.q,b)
  if b=true ∧ v.write=true ∧ v.next=s.q then
    if v.right then
      match s.r with
      | .run true n t => some (n,⟨s.q,prepend true n s.l,t⟩)
      | _ => none
    else do
      let (n,d,l) ← leftRun s.l
      let c := plus n (k 1)
      some (c,⟨s.q,l,prepend d (k 1) (prepend true c r)⟩)
  else if v.right then
    some (k 1,⟨v.next,prepend v.write (k 1) s.l,r⟩)
  else do
    let (a,l) ← uncons s.l
    some (k 1,⟨v.next,l,prepend a (k 1) (prepend v.write (k 1) r)⟩)

theorem sstep_sound (m : Machine) (s t : SZ) (n : Lin)
    (h : sstep m s=some (n,t)) (u v w : Nat) (L R : Side) :
    zrun m (ev n u v w) (zi u v w L R s)=some (zi u v w L R t) := by
  unfold sstep at h
  cases hr : uncons s.r with
  | none => simp [hr] at h
  | some br =>
    rcases br with ⟨b,r⟩
    have hr' := uncons_sound _ _ _ hr u v w L R
    simp [hr] at h
    cases hm : m (s.q,b) with
    | none => simp [hm] at h
    | some mv =>
      simp only [hm,Option.bind_some] at h
      by_cases he : b=true ∧ mv.write=true ∧ mv.next=s.q
      · have hb : b=true := he.1
        have hw : mv.write=true := he.2.1
        have hq : mv.next=s.q := he.2.2
        subst b
        simp only [hw,hq,and_true,eq_self,ite_true] at h
        by_cases hd : mv.right
        · simp only [hd,if_pos] at h
          cases hs : s.r with
          | blank | lvar | rvar => simp [hs] at h
          | run e len tail =>
            cases e with
            | false => simp [hs] at h
            | true =>
              simp [hs] at h
              rcases h with ⟨rfl,rfl⟩
              have ht : m (s.q,true)=some ⟨true,true,s.q⟩ := by
                rw [hm]; congr 1; cases mv; simp_all
              simp only [zi,hs,interp,prepend_sound]
              exact right_sweep m s.q (ev len u v w) _ _ ht
        · simp only [hd,if_neg] at h
          cases hl : leftRun s.l with
          | none => simp [hl] at h
          | some x =>
            rcases x with ⟨j,a,l⟩
            simp [hl] at h
            rcases h with ⟨rfl,rfl⟩
            have ht : m (s.q,true)=some ⟨true,false,s.q⟩ := by
              rw [hm]; congr 1; cases mv; simp_all
            have hleft := leftRun_sound _ _ _ _ hl u v w L R
            simp only [zi,ev_plus,ev_k,prepend_sound,rep_succ,rep_zero,hleft,hr']
            exact left_sweep m s.q (ev j u v w) a _ _ ht
      · simp only [he,ite_false] at h
        by_cases hd : mv.right
        · simp [hd] at h
          rcases h with ⟨rfl,rfl⟩
          have ht : m (s.q,b)=some ⟨mv.write,true,mv.next⟩ := by
            rw [hm]; congr 1; cases mv; simp_all
          simp only [zi,ev_k,prepend_sound,rep_succ,rep_zero,hr']
          exact right_one m s.q mv.next b mv.write _ _ ht
        · simp only [hd,if_neg] at h
          cases hl : uncons s.l with
          | none => simp [hl] at h
          | some al =>
            rcases al with ⟨a,l⟩
            simp [hl] at h
            rcases h with ⟨rfl,rfl⟩
            have ht : m (s.q,b)=some ⟨mv.write,false,mv.next⟩ := by
              rw [hm]; congr 1; cases mv; simp_all
            have hleft := uncons_sound _ _ _ hl u v w L R
            simp only [zi,ev_k,prepend_sound,rep_succ,rep_zero,hleft,hr']
            exact left_one m s.q mv.next a b mv.write _ _ ht

def srun (m : Machine) : Nat → SZ → Option (Lin × SZ)
  | 0,s => some (k 0,s)
  | n+1,s => do
    let (k1,t) ← sstep m s
    let (k2,z) ← srun m n t
    some (plus k1 k2,z)

theorem srun_sound (m : Machine) (fuel : Nat) (s t : SZ) (n : Lin)
    (h : srun m fuel s=some (n,t)) (u v w : Nat) (L R : Side) :
    zrun m (ev n u v w) (zi u v w L R s)=some (zi u v w L R t) := by
  induction fuel generalizing s t n with
  | zero =>
    simp [srun] at h
    rcases h with ⟨rfl,rfl⟩
    simp [zrun]
  | succ fuel ih =>
    simp only [srun] at h
    cases hs : sstep m s with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨k1,t1⟩
      simp only [hs,Option.bind_some] at h
      cases ht : srun m fuel t1 with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨k2,t2⟩
        simp [ht] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ev_plus]
        exact join (sstep_sound _ _ _ _ hs _ _ _ _ _) (ih _ _ _ ht)

/-- Fast closed affine trace certificate. Its verification uses kernel
    evaluation on coefficients, not symbolic tactic search. -/
theorem check (m : Machine) (fuel : Nat) (s t : SZ) (n : Lin)
    (h : srun m fuel (normZ s)=some (n,normZ t)) (u v w : Nat) (L R : Side) :
    zrun m (ev n u v w) (zi u v w L R s)=some (zi u v w L R t) := by
  simpa only [normZ_sound] using srun_sound m fuel _ _ _ h u v w L R

#print axioms sstep_sound
#print axioms check

def haltCheck (m : Machine) (s : SZ) : Bool :=
  match uncons s.r with
  | none => false
  | some (b,_) => (m (s.q,b)).isNone

theorem haltCheck_sound (m : Machine) (s : SZ) (h : haltCheck m s=true)
    (u v w : Nat) (L R : Side) : m ((zi u v w L R s).q,(zi u v w L R s).r 0)=none := by
  cases hr : uncons s.r with
  | none => simp [haltCheck,hr] at h
  | some p =>
    rcases p with ⟨b,t⟩
    have he := uncons_sound _ _ _ hr u v w L R
    simp only [zi,he,push_head]
    simpa [haltCheck,hr] using h

theorem checkHalt (m : Machine) (fuel : Nat) (s t : SZ) (n : Lin)
    (h : srun m fuel (normZ s)=some (n,normZ t))
    (hh : haltCheck m (normZ t)=true) (u v w : Nat) (L R : Side) :
    ∃ z, zrun m (ev n u v w) (zi u v w L R s)=some z ∧ m (z.q,z.r 0)=none := by
  refine ⟨zi u v w L R t,check m fuel s t n h u v w L R,?_⟩
  simpa only [normZ_sound] using haltCheck_sound m (normZ t) hh u v w L R

#print axioms checkHalt
end G16SymbolicTape
