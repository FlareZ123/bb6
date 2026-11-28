import BlockFARBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent3F067
open BB6BlockFAR

def machine : Table := fun q b => ([some ⟨true,true,1⟩, some ⟨false,true,2⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨true,false,3⟩, some ⟨true,true,0⟩, some ⟨true,false,5⟩, some ⟨false,false,4⟩, none, some ⟨false,true,3⟩, some ⟨true,false,1⟩, some ⟨false,false,0⟩] : List (Option Move))[2*q.val+b.toNat]?.getD none
def ones : Nat → Ray → Ray
  | 0,r => r
  | n+1,r => cons true (ones n r)
def enc : List Nat → Ray
  | [] => blankRay
  | n::ns => ones (n+1) (cons false (enc ns))
def bump : List Nat → List Nat
  | [] => [0]
  | n::ns => (n+1)::ns
@[simp] theorem bump_ray (s : List Nat) : enc (bump s) = cons true (enc s) := by
  cases s with
  | nil => simp [bump,enc,ones,blank_cons]
  | cons n ns => rfl
def F (L R : List Nat) : Prim := ⟨5,enc L,cons false (enc R)⟩
def AR (L R : List Nat) : Prim := ⟨0,enc L,enc R⟩
def halt (L R : List Nat) : Prim := ⟨4,enc L,cons false (cons false (cons false (enc (bump R))))⟩
def Steps (n : Nat) (s t : Prim) : Prop := run machine n s = some t
theorem trans {a b c : Prim} {m n : Nat} (h : Steps m a b) (g : Steps n b c) : Steps (m+n) a c := by
  unfold Steps at *
  rw [run_add,h]; exact g

theorem f_nil (R : List Nat) : Steps 3 (F [] R) (AR [1] R) := by
  unfold Steps F AR
  simp only [enc,ones,blank_cons]
  rfl
theorem f_zero_nil (R : List Nat) : Steps 3 (F [0] R) (F [] (0::bump R)) := by
  simp only [Steps,F,enc,bump_ray,ones,blank_cons]; rfl
theorem f_zero_zero (L R : List Nat) : Steps 12 (F (0::0::L) R) (F (bump (bump L)) (0::R)) := by
  simp only [Steps,F,enc,bump_ray,ones,blank_cons]; rfl
theorem f_zero_one (L R : List Nat) : Steps 7 (F (0::1::L) R) (F L (2::bump R)) := by
  simp only [Steps,F,enc,bump_ray,ones,blank_cons]; rfl
theorem f_zero_big (L R : List Nat) (b : Nat) : Steps 4 (F (0::(b+2)::L) R) (AR (b::L) (0::0::bump R)) := by
  simp only [Steps,F,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem f_one (L R : List Nat) : Steps 3 (F (1::L) R) (halt L R) := by
  simp only [Steps,F,halt,enc,bump_ray,ones,blank_cons]; rfl
theorem halt_none (L R : List Nat) : primStep machine (halt L R) = none := rfl
theorem f_two (L R : List Nat) : Steps 8 (F (2::L) R) (AR (bump (bump L)) (0::bump R)) := by
  simp only [Steps,F,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem f_big (L R : List Nat) (a : Nat) : Steps 5 (F ((a+3)::L) R) (F (a::L) (0::bump R)) := by
  simp only [Steps,F,enc,bump_ray,ones,blank_cons]; rfl
theorem ar_nil (L : List Nat) : Steps 6 (AR L []) (F L [1]) := by
  simp only [Steps,F,AR,enc,ones,blank_cons]; rfl
theorem ar_nil_zero (R : List Nat) : Steps 3 (AR [] (0::R)) (F [] (bump (bump R))) := by
  simp only [Steps,F,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem ar_zero_zero (L R : List Nat) : Steps 7 (AR (0::L) (0::R)) (AR (bump (bump (bump L))) (bump R)) := by
  simp only [Steps,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem ar_one_zero (L R : List Nat) : Steps 7 (AR (1::L) (0::R)) (F L (bump (bump (bump (bump R))))) := by
  simp only [Steps,F,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem ar_big_zero (L R : List Nat) (a : Nat) : Steps 4 (AR ((a+2)::L) (0::R)) (AR (a::L) (0::bump (bump R))) := by
  simp only [Steps,AR,enc,bump_ray,ones,blank_cons]; rfl
theorem ar_one_nil (L : List Nat) : Steps 2 (AR L [1]) (AR (0::L) []) := by
  simp only [Steps,AR,enc,ones,blank_cons]; rfl
theorem ar_one_cons (L R : List Nat) (e : Nat) : Steps 14 (AR L (1::e::R)) (AR L (0::(e+1)::R)) := by
  simp only [Steps,AR,enc,ones,blank_cons]; rfl
theorem ar_big (L R : List Nat) (d : Nat) : Steps 2 (AR L ((d+2)::R)) (AR (0::L) (d::R)) := by
  simp only [Steps,AR,enc,ones,blank_cons]; rfl
#print axioms f_one
#print axioms ar_one_cons
end BB6.Agent3F067
