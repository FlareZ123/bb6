import CompleteHistory
import Lean.Elab.Tactic.Omega

/-! Dyadic windows and exact composition of complete small-boundary histories.
The certificate is independent of the window selection heuristic. -/
namespace BB6.Agent2F321Window
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart
open BB6.Agent31F321ResetHistory

structure Window where
  lo : Int
  hi : Int
  s : Nat
  deriving Repr, DecidableEq

def Window.scale (w : Window) : Int := 2^w.s
def Window.mem (w : Window) (u : Int) : Prop :=
  w.lo*w.scale≤u ∧ u≤w.hi*w.scale

theorem scale_pos (w : Window) : 0<w.scale := by
  unfold Window.scale
  exact Int.pow_pos (by decide)

def ge (a b t : Int) (s : Nat) : Prop :=
  ceilDiv (t-b) (2^s)≤a

theorem ge_iff (a b t : Int) (s : Nat) :
    ge a b t s ↔ t≤a*2^s+b := by
  unfold ge
  rw [ceilDiv_le_iff (Int.pow_pos (by decide : 0<(2:Int)))]
  rw [Int.mul_comm (2^s) a]
  omega

structure Batch where
  g : Nat
  b : Int
  l : Int
  phase : Nat
  steps : Nat
  count : Nat
  deriving Repr, DecidableEq

def Batch.eval (f : Batch) (w : Window) (u : Int) : Int :=
  (f.g:Int)*u+f.b*w.scale+f.l

def Batch.image (f : Batch) (w : Window) : Window :=
  ⟨(f.g:Int)*w.lo+f.b+f.l/w.scale,
   (f.g:Int)*w.hi+f.b+ceilDiv f.l w.scale,w.s⟩

private theorem floor_le (l p : Int) (hp : 0<p) : (l/p)*p≤l := by
  exact (Int.le_ediv_iff_mul_le hp).mp (Int.le_refl _)

private theorem ceil_ge (l p : Int) (hp : 0<p) : l≤ceilDiv l p*p := by
  have h := (ceilDiv_le_iff (n:=l) (s:=p) (r:=ceilDiv l p) hp).mp (Int.le_refl _)
  simpa [Int.mul_comm] using h

/-- Outward-rounded bounds contain the exact affine image. -/
theorem image_mem {f : Batch} {w : Window} {u : Int} (hu : w.mem u) :
    (f.image w).mem (f.eval w u) := by
  have hp := scale_pos w
  have hf := floor_le f.l w.scale hp
  have hc := ceil_ge f.l w.scale hp
  have hlo := Int.mul_le_mul_of_nonneg_left hu.1 (Int.natCast_nonneg f.g)
  have hhi := Int.mul_le_mul_of_nonneg_left hu.2 (Int.natCast_nonneg f.g)
  unfold Window.mem Batch.image Batch.eval Window.scale at *
  simp only [Int.add_mul,Int.mul_assoc]
  simp only [Int.mul_assoc] at hlo hhi
  omega

def Window.coarse (w : Window) (t : Nat) : Window :=
  ⟨w.lo/2^t,ceilDiv w.hi (2^t),w.s+t⟩

theorem coarse_scale (w : Window) (t : Nat) :
    (w.coarse t).scale=w.scale*2^t := by
  simp [Window.coarse,Window.scale,Int.pow_add]

/-- Dropping additional bits only enlarges the certified domain. -/
theorem coarse_mem {w : Window} {u : Int} (hu : w.mem u) (t : Nat) :
    (w.coarse t).mem u := by
  have hp : 0<(2:Int)^t := Int.pow_pos (by decide)
  have hs := scale_pos w
  have h1 := Int.mul_le_mul_of_nonneg_right (floor_le w.lo (2^t) hp) (Int.le_of_lt hs)
  have h2 := Int.mul_le_mul_of_nonneg_right (ceil_ge w.hi (2^t) hp) (Int.le_of_lt hs)
  unfold Window.mem Window.coarse at *
  change (w.lo/2^t)*(2:Int)^(w.s+t)≤u ∧ u≤ceilDiv w.hi (2^t)*2^(w.s+t)
  change w.lo*(2:Int)^w.s≤u ∧ u≤w.hi*2^w.s at hu
  rw [Int.pow_add,Int.mul_comm (2^w.s) (2^t),←Int.mul_assoc,←Int.mul_assoc]
  change ((w.lo/2^t)*2^t)*w.scale≤u ∧ u≤(ceilDiv w.hi (2^t)*2^t)*w.scale
  exact ⟨Int.le_trans h1 hu.1,Int.le_trans hu.2 h2⟩

def Batch.refineScale (f : Batch) (t : Nat) : Batch :=
  {f with b:=f.b*2^t}

theorem eval_refineScale (f : Batch) (w : Window) (t : Nat) (u : Int) :
    (f.refineScale t).eval w u=f.eval (w.coarse t) u := by
  unfold Batch.eval Batch.refineScale
  rw [coarse_scale]
  simp only
  rw [Int.mul_assoc,Int.mul_comm (2^t) w.scale]

def Batch.comp (f g : Batch) : Batch :=
  ⟨g.g*f.g,(g.g:Int)*f.b+g.b,(g.g:Int)*f.l+g.l,
   g.phase,f.steps+g.steps,f.count+g.count⟩

theorem eval_comp (f g : Batch) (w : Window) (u : Int) :
    (f.comp g).eval w u=g.eval (f.image w) (f.eval w u) := by
  simp only [Batch.comp,Batch.eval,Batch.image,Window.scale,Int.natCast_mul,Int.mul_add,Int.add_mul,Int.mul_assoc]
  omega

theorem complete_append {xs ys a d A D B C}
    (h : CompleteHistory xs a d A D) (h' : CompleteHistory ys A D B C) :
    CompleteHistory (xs++ys) a d B C := by
  induction h with
  | nil => exact h'
  | cons he ht ih => exact CompleteHistory.cons he (ih h')

theorem historyLength_append (xs ys : List EpochCode) :
    historyLength (xs++ys)=historyLength xs+historyLength ys := by
  induction xs with
  | nil => simp [historyLength]
  | cons z zs ih => simp [historyLength,ih,Nat.add_assoc]

/-- Soundness of a batch, including the number of literal source moves
and the exact number of complete returns to second coordinate 1 or 2. -/
def Cert (w : Window) (c : Nat) (f : Batch) : Prop :=
  (f.phase=1∨f.phase=2) ∧
  ∀ a : Nat, a%2=0 → w.mem ((a:Int)+2) →
    ∃ A : Nat, ∃ zs : List EpochCode,
      A%2=0 ∧ f.eval w ((a:Int)+2)=(A:Int)+2 ∧
      CompleteHistory zs a c A f.phase ∧
      historyLength zs=f.steps ∧ zs.length=f.count

theorem cert_refineScale {f w c} (h : Cert (w.coarse t) c f) :
    Cert w c (f.refineScale t) := by
  refine ⟨h.1,?_⟩
  intro a ha hw
  obtain ⟨A,zs,hA,he,hr,hl,hn⟩ := h.2 a ha (coarse_mem hw t)
  exact ⟨A,zs,hA,(eval_refineScale f w t ((a:Int)+2)).trans he,hr,hl,hn⟩

/-- The balanced recursion composes certificates, never rounded states. -/
theorem cert_comp {f g w c} (hf : Cert w c f)
    (hg : Cert (f.image w) f.phase g) : Cert w c (f.comp g) := by
  refine ⟨hg.1,?_⟩
  intro a ha hw
  obtain ⟨A,xs,hA,he,hr,hl,hn⟩ := hf.2 a ha hw
  have him := image_mem (f:=f) hw
  rw [he] at him
  obtain ⟨B,ys,hB,he',hr',hl',hn'⟩ := hg.2 A hA him
  refine ⟨B,xs++ys,hB,?_,complete_append hr hr',?_,?_⟩
  · rw [eval_comp,he,he']
  · simp [Batch.comp,historyLength_append,hl,hl']
  · simp [Batch.comp,hn,hn']

theorem cert_source {f w c a} (hf : Cert w c f) (ha : a%2=0)
    (hw : w.mem ((a:Int)+2)) :
    ∃ A, f.eval w ((a:Int)+2)=(A:Int)+2 ∧
      SourceRun f.steps a c A f.phase := by
  obtain ⟨A,zs,_,he,hr,hl,_⟩ := hf.2 a ha hw
  refine ⟨A,he,?_⟩
  rw [←hl]
  exact history_source (complete_history_forget hr)

#print axioms ge_iff
#print axioms image_mem
#print axioms coarse_mem
#print axioms eval_comp
#print axioms cert_comp
#print axioms cert_source
end BB6.Agent2F321Window
