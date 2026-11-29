import SegmentCalls

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

def bits : List Nat → List Bool
  | [] => []
  | b::bs => digit b ++ bits bs

def tailBits (bs : List Nat) (L : List Bool) : List Bool := (bits bs).tail ++ L

def Call (q q' : Fin 6) (s t : List Bool) : Prop := ∀ b r,
  Exec ⟨q,s,b::r⟩ ⟨q',b::t,r⟩

/-- Complete finite mode A growth, consuming exactly 3^n successful G calls. -/
theorem fp_empty (n : Nat) (s t : List Bool) (h : GPath (3^n) s t) :
    Exec (ent B 6 (sixes n ++ false::s) []) (outR B 2 (sixes n ++ false::t) [] false) := by
  cases n with
  | zero =>
    have g := Path.single h
    calc
      ent B 6 (false::s) [] ⟹₅₀ outL D 13 (false::s) [] := enterP' _ _
      _ ⟹₅₀ leftIn F 13 (false::t) [] := g true [false,true,true]
      _ ⟹₅₀ _ := ⟨4,by decide,rfl⟩
  | succ n =>
    have h' : GPath (2*3^n+3^n) s t := by
      rw [show 2*3^n+3^n=3^(n+1) by rw [Nat.pow_succ]; omega]; exact h
    obtain ⟨u,hu,ht⟩ := Path.split (2*3^n) (3^n) h'
    have hq := (finite_all_sizes n).2.1
    have hr := (finite_all_sizes n).2.2
    calc
      ent B 6 (digit 6 ++ (sixes n ++ false::s)) [] ⟹₅₀
        outL D 13 (digit 6 ++ (sixes n ++ false::s)) [] := enterP' (true::true::false::(sixes n ++ false::s)) []
      _ ⟹₅₀ leftIn B 13 (digit 2 ++ (sixes n ++ false::u)) [] := hq s u hu true [false,true,true]
      _ ⟹₅₀ outL C 12 (digit 2 ++ (sixes n ++ false::u)) [] := bridgeP' _ _
      _ ⟹₅₀ leftIn B 12 (digit 2 ++ (sixes n ++ false::t)) [] := hr u t ht false [false,true,true]
      _ ⟹₅₀ _ := ⟨12,by decide,rfl⟩

theorem finite_frontierA (n : Nat) (s t : List Bool) (h : GPath (3^n) s t) :
    Exec (ent B 6 (sixes n ++ false::s) []) (ent B 6 (sixes (n+1) ++ false::t) []) :=
  compose (fp_empty n s t h) ⟨11,by decide,rfl⟩

/-- Shifted frontier B1 on 330 6^(n+1) S, blank exterior. The zero MSB
of the leading 3 is implicit, so the actual zipper right list is empty. -/
def frontB (n : Nat) (s : List Bool) : Z0 :=
  ⟨B, [false,true,true] ++ digit 3 ++ digit 0 ++ digit 6 ++ sixes n ++ false::s,[]⟩

def bRight : List Bool := (digit 14).reverse ++ [false,true,true]

theorem b_enter (n : Nat) (s : List Bool) :
    Exec (frontB n s) (outL D 13 (digit 6++sixes n++false::s) bRight) :=
  ⟨41,by decide,rfl⟩

theorem b_finish (n : Nat) (t : List Bool) :
    Exec (leftIn B 12 (digit 2++sixes n++false::t) bRight) (frontB (n+1) t) :=
  ⟨38,by decide,rfl⟩

theorem finite_frontierB (n : Nat) (s t : List Bool) (h : GPath (3^(n+1)) s t) :
    Exec (frontB n s) (frontB (n+1) t) := by
  have h' : GPath (2*3^n+3^n) s t := by
    rw [show 2*3^n+3^n=3^(n+1) by rw [Nat.pow_succ]; omega]; exact h
  obtain ⟨u,hu,ht⟩ := Path.split (2*3^n) (3^n) h'
  calc
    frontB n s ⟹₅₀ outL D 13 (digit 6++sixes n++false::s) bRight := b_enter n s
    _ ⟹₅₀ leftIn B 13 (digit 2++sixes n++false::u) bRight :=
      (finite_all_sizes n).2.1 s u hu true (false::true::true::bRight)
    _ ⟹₅₀ outL C 12 (digit 2++sixes n++false::u) bRight := bridgeP' _ _
    _ ⟹₅₀ leftIn B 12 (digit 2++sixes n++false::t) bRight :=
      (finite_all_sizes n).2.2 u t ht false (false::true::true::bRight)
    _ ⟹₅₀ frontB (n+1) t := b_finish n t

#print axioms finite_frontierA
#print axioms finite_frontierB
end BB6.Agent50F344Finite
