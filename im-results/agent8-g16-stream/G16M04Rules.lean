import G16SymbolicTape
import G16PackedTape

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace G16M04Rules
open BB6Coverage G16TapeKernel

def literal (xs : List Transition) : Machine := fun s => xs[2*s.1.val+(if s.2 then 1 else 0)]?.getD none

def m04Original : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,false,2⟩,some ⟨false,true,3⟩,some ⟨true,false,0⟩,some ⟨true,false,2⟩,none,some ⟨false,true,4⟩,some ⟨true,false,0⟩,some ⟨true,true,4⟩,some ⟨false,false,0⟩,some ⟨true,false,2⟩]
def m04 : Machine := reflectTable m04Original

private theorem mergeRep (b : Bool) (n k u : Nat) (s : Side) (h : n+k=u) : rep b n (rep b k s)=rep b u s := by rw [← rep_add,h]

theorem round_source (p n y : Nat) (L R : Side) :
    zrun m04 (n+n+11) (⟨4,(rep true (n+2) (rep false 1 (rep true p L))),(rep true 1 (rep false 2 (rep true y R)))⟩ : Z) = some (⟨4,(rep true n (rep false 1 (rep true (p+1) L))),(rep true 1 (rep false 2 (rep true (y+1) R)))⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 9 ⟨4,(.run true ⟨2,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨0,1,0,0⟩ .lvar))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨0,0,0,1⟩ .rvar)))⟩ ⟨4,(.run true ⟨0,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ .lvar))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,1⟩ .rvar)))⟩ ⟨11,0,2,0⟩ (by decide +kernel) p n y L R)

theorem even_source (q p y : Nat) (L R : Side) :
    zrun m04 (p+p+24) (⟨4,(rep true 1 (rep false 1 (rep true (p+3) (rep false 1 (rep true q L))))),(rep true 1 (rep false 2 (rep true y R)))⟩ : Z) = some (⟨4,(rep true p (rep false 1 (rep true (q+1) L))),(rep true 1 (rep false 2 (rep true 2 (rep false 1 (rep true (y+1) R)))))⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 21 ⟨4,(.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨3,1,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨0,0,0,1⟩ .lvar))))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨0,0,1,0⟩ .rvar)))⟩ ⟨4,(.run true ⟨0,1,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,0,1⟩ .lvar))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨2,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,1,0⟩ .rvar)))))⟩ ⟨24,2,0,0⟩ (by decide +kernel) p y q L R)

theorem odd_source (p y : Nat) (L R : Side) :
    zrun m04 (y+19) (⟨4,(rep true 2 (rep false 1 (rep true p L))),(rep true 1 (rep false 2 (rep true y R)))⟩ : Z) = some (⟨2,(rep true (y+3) (rep false 1 (rep true (p+2) L))),R⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 16 ⟨4,(.run true ⟨2,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨0,1,0,0⟩ .lvar))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨0,0,1,0⟩ .rvar)))⟩ ⟨2,(.run true ⟨3,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨2,1,0,0⟩ .lvar))),.rvar⟩ ⟨19,0,1,0⟩ (by decide +kernel) p y 0 L R)

theorem cross_source (cur e : Nat) (L R : Side) :
    zrun m04 (e+3) (⟨2,(rep true cur L),(rep false 1 (rep true (e+2) R))⟩ : Z) = some (⟨2,(rep true (e+1) (rep false 1 (rep true (cur+1) L))),R⟩ : Z) := by
  cases e with
  | zero =>
    simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 3 ⟨2,(.run true ⟨0,1,0,0⟩ .lvar),(.run false ⟨1,0,0,0⟩ (.run true ⟨2,0,0,0⟩ .rvar))⟩ ⟨2,(.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ .lvar))),.rvar⟩ ⟨3,0,0,0⟩ (by decide +kernel) cur 0 0 L R)
  | succ e =>
    simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 4 ⟨2,(.run true ⟨0,1,0,0⟩ .lvar),(.run false ⟨1,0,0,0⟩ (.run true ⟨3,0,1,0⟩ .rvar))⟩ ⟨2,(.run true ⟨2,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ .lvar))),.rvar⟩ ⟨4,0,1,0⟩ (by decide +kernel) cur e 0 L R)

theorem tail_source (x q : Nat) (L : Side) :
    zrun m04 (x+x+214) (⟨2,(rep true 1 (rep false 1 (rep true 4 (rep false 1 (rep true 6 (rep false 1 (rep true (x+3) (rep false 1 (rep true q L))))))))),zero⟩ : Z) = some (⟨4,(rep true (x+4) (rep false 1 (rep true (q+1) L))),(rep true 1 (rep false 2 (rep true 2 (rep false 1 (rep true 6 (rep false 1 (rep true 4 (rep false 1 (rep true 2 zero)))))))))⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 144 ⟨2,(.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨4,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨6,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨3,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨0,1,0,0⟩ .lvar))))))))),.blank⟩ ⟨4,(.run true ⟨4,0,1,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ .lvar))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨2,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨6,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨4,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨2,0,0,0⟩ .blank)))))))))⟩ ⟨214,0,2,0⟩ (by decide +kernel) q x 0 L zero)

theorem top_source (p y : Nat) (R : Side) :
    zrun m04 (p+14) (⟨4,(rep true 1 (rep false 1 (rep true (p+1) zero))),(rep true 1 (rep false 2 (rep true y R)))⟩ : Z) = some (⟨4,zero,(rep false 1 (rep true (p+1) (rep false 2 (rep true 1 (rep false 1 (rep true (y+1) R))))))⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 13 ⟨4,(.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ .blank))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨0,0,1,0⟩ .rvar)))⟩ ⟨4,.blank,(.run false ⟨1,0,0,0⟩ (.run true ⟨1,1,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,1,0⟩ .rvar))))))⟩ ⟨14,1,0,0⟩ (by decide +kernel) p y 0 zero R)

theorem ls_source (n : Nat) (R : Side) :
    zrun m04 (n+9) (⟨4,zero,(rep false 1 (rep true (n+4) (rep false 2 (rep true 1 R))))⟩ : Z) = some (⟨4,(rep true (n+1) (rep false 1 (rep true 1 zero))),(rep true 1 (rep false 2 (rep true 2 R)))⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 8 ⟨4,.blank,(.run false ⟨1,0,0,0⟩ (.run true ⟨4,1,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .rvar))))⟩ ⟨4,(.run true ⟨1,1,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .blank))),(.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨2,0,0,0⟩ .rvar)))⟩ ⟨9,1,0,0⟩ (by decide +kernel) n 0 0 zero R)

theorem ls1_source (R : Side) :
    zrun m04 7 (⟨4,zero,(rep false 1 (rep true 1 (rep false 2 (rep true 1 R))))⟩ : Z) = some (⟨2,(rep true 3 (rep false 1 (rep true 1 zero))),R⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 6 ⟨4,.blank,(.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .rvar))))⟩ ⟨2,(.run true ⟨3,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .blank))),.rvar⟩ ⟨7,0,0,0⟩ (by decide +kernel) 0 0 0 zero R)

theorem ls2_source (R : Side) :
    ∃ w, zrun m04 14 (⟨4,zero,(rep false 1 (rep true 2 (rep false 2 (rep true 1 R))))⟩ : Z) = some w ∧ m04 (w.q,w.r 0)=none := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.checkHalt m04 14 ⟨4,.blank,(.run false ⟨1,0,0,0⟩ (.run true ⟨2,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .rvar))))⟩ ⟨3,.blank,(.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨1,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨2,0,0,0⟩ .rvar))))))⟩ ⟨14,0,0,0⟩ (by decide +kernel) (by decide +kernel) 0 0 0 zero R)

theorem ls3_source (R : Side) :
    zrun m04 17 (⟨4,zero,(rep false 1 (rep true 3 (rep false 2 (rep true 1 R))))⟩ : Z) = some (⟨2,(rep true 4 (rep false 1 (rep true 2 zero))),R⟩ : Z) := by
  simpa only [G16SymbolicTape.zi,G16SymbolicTape.interp,G16SymbolicTape.ev,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (G16SymbolicTape.check m04 15 ⟨4,.blank,(.run false ⟨1,0,0,0⟩ (.run true ⟨3,0,0,0⟩ (.run false ⟨2,0,0,0⟩ (.run true ⟨1,0,0,0⟩ .rvar))))⟩ ⟨2,(.run true ⟨4,0,0,0⟩ (.run false ⟨1,0,0,0⟩ (.run true ⟨2,0,0,0⟩ .blank))),.rvar⟩ ⟨17,0,0,0⟩ (by decide +kernel) 0 0 0 zero R)

theorem start_source :
    zrun m04 777 (⟨0,zero,zero⟩ : Z) = some (⟨2,(rep true 1 (rep false 1 (rep true 4 (rep false 1 (rep true 6 (rep false 1 (rep true 9 (rep false 1 (rep true 10 zero))))))))),zero⟩ : Z) := by
  exact G16PackedTape.start_checked m04 777 2 true (by decide +kernel)

#print axioms round_source
#print axioms even_source
#print axioms odd_source
#print axioms cross_source
#print axioms tail_source
#print axioms top_source
#print axioms ls_source
#print axioms ls1_source
#print axioms ls2_source
#print axioms ls3_source
#print axioms start_source
end G16M04Rules
