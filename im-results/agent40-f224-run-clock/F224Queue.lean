import F224Clock
namespace BB6.Agent40F224Clock
open BB6.Agent46Raw131F224
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Each complete word macro strictly increases the explicit right word. -/
theorem WordClock.length_growth {g R S d} (h : WordClock g R S d) :
    R.length + 1 ≤ S.length ∧ S.length ≤ R.length + 6 := by
  induction h <;> simp_all <;> omega

theorem macro_length_growth {R S n} (h : Macro R S n) :
    R.length + 1 ≤ S.length ∧ S.length ≤ R.length + 6 := by
  obtain ⟨g,d,hg,_⟩ := macro_word_clock h
  exact hg.length_growth

/-- Include the mode correction in the bound so the block case telescopes. -/
theorem WordClock.cost_bound {g R S d} (h : WordClock g R S d) :
    d + modeNat g ≤ 3*R.length + 12 := by
  induction h <;> simp_all [modeNat] <;> try omega
  case block g R S n h ih => cases g <;> simp_all <;> omega

theorem macro_clock_bound {R S n} (h : Macro R S n) : n ≤ 3*R.length+16 := by
  obtain ⟨g,d,hg,hn⟩ := macro_word_clock h
  have := hg.cost_bound
  cases g <;> simp [modeNat] at * <;> omega

def cleanQueue (bs : List Bool) : List Bool := runWord (tileRuns bs ++ [3])
def zeroQueue (bs : List Bool) : List Bool := runWord (0::1::tileRuns bs ++ [4,1,3])

theorem runWord_append (xs ys : List Nat) : runWord (xs++ys)=runWord xs++runWord ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [runWord,ih,List.append_assoc]

theorem tileRuns_append (xs ys : List Bool) : tileRuns (xs++ys)=tileRuns xs++tileRuns ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [tileRuns,ih]

theorem pairWord_eq_runs (bs : List Bool) : pairWord (bs.map tileCount) = runWord (tileRuns bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [pairWord,runWord,tileRuns,tileCount,modeNat,ih]

theorem tail3_clock : WordClock false [true,true,true,false] [true,false,true,false,true,true,true,false] 14 := by
  exact .oneG (.oneE (.oneG .short1))

theorem queueA_first (bs : List Bool) :
    Macro (cleanQueue (false::bs)) (zeroQueue bs) (16*(bs.length+1)+17) := by
  have h := macro_count_tiles tail3_clock (false::bs)
  rw [pairWord_eq_runs] at h
  have he := normal_span 0 false bs [true,false,true,false,true,true,true,false]
  simp only [List.replicate_zero,List.nil_append,modeNat,Bool.false_eq_true,if_false,Nat.zero_add] at he
  rw [he] at h
  simpa [cleanQueue,zeroQueue,runWord_append,tileRuns,runWord,tileCount,modeNat,List.append_assoc,Nat.add_comm] using h

theorem queueA_second (bs : List Bool) :
    Macro (zeroQueue bs) (cleanQueue (bs++[true,true])) (16*(bs.length+1)+25) := by
  have h := macro_count_pairs tail3_clock (0::(bs++[true]).map tileCount)
  have he : pairWeight (0::(bs++[true]).map tileCount) = 8+16*(bs.length+1) := by
    change 0+8+0+pairWeight ((bs++[true]).map tileCount) = _
    rw [normal_weight]
    simp
  rw [he] at h
  change Macro ([false,true,false]++(pairWord ((bs++[true]).map tileCount)++[true,true,true,false]))
    (List.replicate 3 true++(pairOut ((bs++[true]).map tileCount)++[true,false,true,false,true,true,true,false])) _ at h
  rw [pairWord_eq_runs, normal_span_body] at h
  have hc : cleanQueue (bs++[true,true]) = runWord (tileRuns (bs++[true])) ++ [true,true,true,true,false,true,false,true,true,true,false] := by
    simp [cleanQueue,tileRuns_append,runWord_append,tileRuns,tileCount,modeNat,runWord,List.append_assoc]
  rw [hc]
  have hz : zeroQueue bs = [false,true,false] ++ (runWord (tileRuns (bs++[true])) ++ [true,true,true,false]) := by
    simp [zeroQueue,runWord_append,tileRuns_append,runWord,tileRuns,tileCount,modeNat,List.append_assoc]
  rw [hz]
  have hcost : 14 + 3 + 2 * modeNat false + (8 + 16 * (bs.length + 1)) = 16 * (bs.length + 1) + 25 := by simp [modeNat]; omega
  rw [hcost] at h
  exact h

/-- A chain counts both completed root sweeps and the original primitive moves. -/
inductive MacroChain : List Bool → List Bool → Nat → Nat → Prop
  | nil (R) : MacroChain R R 0 0
  | cons {R S T k c d} : Macro R S c → MacroChain S T k d → MacroChain R T (k+1) (c+d)

def aClock : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,n => 32*(m+1+n)+42+aClock m (n+2)

/-- Consume an arbitrary initial run of A tiles in pairs of sweeps, appending
    two B tiles per consumed A. Exact clock independent of the tile types in bs. -/
theorem queueA_iter (m : Nat) (bs : List Bool) :
    MacroChain (cleanQueue (List.replicate m false ++ bs))
      (cleanQueue (bs ++ List.replicate (2*m) true)) (2*m) (aClock m bs.length) := by
  induction m generalizing bs with
  | zero => simpa [aClock] using MacroChain.nil (cleanQueue bs)
  | succ m ih =>
    let t := List.replicate m false ++ bs
    have h1 := queueA_first t
    have h2 := queueA_second t
    have hc := ih (bs++[true,true])
    have he : t++[true,true] = List.replicate m false ++ (bs++[true,true]) := by simp [t,List.append_assoc]
    rw [←he] at hc
    have he2 : (bs++[true,true]) ++ List.replicate (2*m) true = bs++List.replicate (2*(m+1)) true := by
      rw [List.append_assoc, show 2*(m+1) = 2+2*m by omega]
      rw [show 2+2*m = (2*m+1)+1 by omega]
      rfl
    rw [he2] at hc
    have hh := MacroChain.cons h1 (MacroChain.cons h2 hc)
    have hlen : t.length = m+bs.length := by simp [t]
    have hbs : (bs++[true,true]).length = bs.length+2 := by simp
    rw [hlen,hbs] at hh
    have he3 : 2*m+1+1=2*(m+1) := by omega
    have he4 : (16*(m+bs.length+1)+17) + ((16*(m+bs.length+1)+25) + aClock m (bs.length+2)) = aClock (m+1) bs.length := by
      simp [aClock]; omega
    rw [he3,he4] at hh
    simpa [t,List.replicate_succ] using hh

theorem aClock_closed (m n : Nat) :
    aClock m n = 48*m*m+32*m*n+26*m := by
  induction m generalizing n with
  | zero => simp [aClock]
  | succ m ih =>
    rw [aClock, ih]
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

/-- A closed-form primitive clock for consuming m leading A tiles. -/
theorem queueA_closed (m : Nat) (bs : List Bool) :
    MacroChain (cleanQueue (List.replicate m false ++ bs))
      (cleanQueue (bs ++ List.replicate (2*m) true)) (2*m)
      (48*m*m+32*m*bs.length+26*m) := by
  rw [←aClock_closed]
  exact queueA_iter m bs

#print axioms queueA_closed
#print axioms queueA_iter
#print axioms macro_length_growth
#print axioms macro_clock_bound
#print axioms queueA_first
#print axioms queueA_second
end BB6.Agent40F224Clock
