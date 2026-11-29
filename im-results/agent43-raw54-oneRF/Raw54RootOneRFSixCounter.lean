import ZipAuditCore
import SweepPumping
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.SixCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

/-- A1-hole: 1RB---_1RC0LB_0RD1RE_1LD0LE_0RE1RF_1LB1RA. -/
def p : PartialMachine := FAR.fromCodes [7,24,11,4,13,19,14,16,17,23,6,3]
inductive Digit | zero | one | two | three | four | five
  deriving DecidableEq, Repr

def digit : Digit → List Bool
  | .zero => [false,false,false,false,false]
  | .one => [true,true,true,false,false]
  | .two => [false,true,true,false,false]
  | .three => [false,false,false,true,false]
  | .four => [true,true,true,true,false]
  | .five => [false,true,true,true,false]
def encode : List Digit → List Bool
  | [] => []
  | d::ds => digit d ++ encode ds
abbrev F5 : List Bool := [false,false,false,false,false]
abbrev T5 : List Bool := [true,true,true,true,true]
abbrev marker : List Bool := [true,true,false,false,true]
def A (k : Nat) (L R : List Bool) : Z0 := ⟨0,false::(rep T5 k ++ marker ++ L),R⟩

theorem pre0 (L R : List Bool) : run0 p 8 ⟨0,false::L,digit .zero++R⟩ = some ⟨1,true::L,digit .one++R⟩ := by rfl
theorem pre1 (L R : List Bool) : run0 p 2 ⟨0,false::L,digit .one++R⟩ = some ⟨1,true::L,digit .two++R⟩ := by rfl
theorem pre2 (L R : List Bool) : run0 p 8 ⟨0,false::L,digit .two++R⟩ = some ⟨1,true::L,digit .three++R⟩ := by rfl
theorem pre3 (L R : List Bool) : run0 p 8 ⟨0,false::L,digit .three++R⟩ = some ⟨1,true::L,digit .four++R⟩ := by rfl
theorem pre4 (L R : List Bool) : run0 p 2 ⟨0,false::L,digit .four++R⟩ = some ⟨1,true::L,digit .five++R⟩ := by rfl

theorem carry (k : Nat) (L R : List Bool) : run0 p 5 (A k L (digit .five++R)) = some (A (k+1) L R) := by
  unfold A
  simp only [rep,List.append_assoc]
  rfl

theorem sweep (k : Nat) (L R : List Bool) :
    run0 p (5*k) ⟨1,true::(rep T5 k ++ marker ++ L),R⟩ =
      some ⟨1,true::marker++L,rep F5 k++R⟩ := by
  -- Move the extra leading one to the trailing frame, using commutation of identical symbols.
  have commute (n : Nat) : true::rep T5 n = rep T5 n ++ [true] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rep,List.append_assoc]
      change true::true::true::true::true::true::rep T5 n = true::true::true::true::true::(rep T5 n ++ [true])
      rw [ih]
  have h := sweepL p 1 [] [] T5 F5 5 (by intro L R; rfl) k (true::marker++L) R
  simp only [List.nil_append] at h
  have he : true::(rep T5 k ++ marker ++ L) = rep T5 k ++ (true::marker++L) := by
    calc
      _ = (true::rep T5 k) ++ marker ++ L := by simp only [List.cons_append]
      _ = _ := by rw [commute]; simp only [List.append_assoc,List.singleton_append]
  rw [he]
  exact h

theorem finish (L R : List Bool) : run0 p 12 ⟨1,true::marker++L,R⟩ = some (A 0 L R) := by rfl

theorem reset {d e : Digit} {c : Nat} (pre : ∀ L R : List Bool, run0 p c ⟨0,false::L,digit d++R⟩ = some ⟨1,true::L,digit e++R⟩) (k : Nat) (L R : List Bool) :
    run0 p (c+5*k+12) (A k L (digit d++R)) = some (A 0 L (rep F5 k++digit e++R)) := by
  have h := pre (rep T5 k++marker++L) R
  have h2 := sweep k L (digit e++R)
  have h3 := finish L (rep F5 k++(digit e++R))
  simpa only [A,List.append_assoc] using join0 (join0 h h2) h3

theorem encode_append (a b : List Digit) : encode (a++b)=encode a++encode b := by
  induction a with
  | nil => rfl
  | cons d ds ih => simp [encode,ih,List.append_assoc]
theorem encode_zeros (k : Nat) : encode (List.replicate k Digit.zero) = rep F5 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encode,digit,rep,ih]

/-- One macro step either consumes a carry digit or resets the carry and
increments the next digit, restoring its zeroed predecessors. -/
theorem advance (k : Nat) (d : Digit) (ds : List Digit) (L R : List Bool) :
    ∃ t k' ds', 0<t ∧ ds.length ≤ ds'.length ∧
      run0 p t (A k L (encode (d::ds)++R)) = some (A k' L (encode ds'++R)) := by
  cases d with
  | five => exact ⟨5,k+1,ds,by decide,Nat.le_refl _,by simpa only [encode,List.append_assoc] using carry k L (encode ds++R)⟩
  | zero =>
    refine ⟨8+5*k+12,0,List.replicate k .zero ++ .one::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre0 k L (encode ds++R)
  | one =>
    refine ⟨2+5*k+12,0,List.replicate k .zero ++ .two::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre1 k L (encode ds++R)
  | two =>
    refine ⟨8+5*k+12,0,List.replicate k .zero ++ .three::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre2 k L (encode ds++R)
  | three =>
    refine ⟨8+5*k+12,0,List.replicate k .zero ++ .four::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre3 k L (encode ds++R)
  | four =>
    refine ⟨2+5*k+12,0,List.replicate k .zero ++ .five::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre4 k L (encode ds++R)

theorem many (n k : Nat) (ds : List Digit) (L R : List Bool) (h : n ≤ ds.length) :
    ∃ t k' ds', n≤t ∧ run0 p t (A k L (encode ds++R)) = some (A k' L (encode ds'++R)) := by
  induction n generalizing k ds with
  | zero => exact ⟨0,k,ds,by omega,rfl⟩
  | succ n ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      obtain ⟨t,k',ds',ht,hlen,hr⟩ := advance k d ds L R
      obtain ⟨u,k'',ds'',hu,hs⟩ := ih k' ds' (by simp at h; omega)
      exact ⟨t+u,k'',ds'',by omega,join0 hr hs⟩

theorem seed (R : List Bool) : run0 p 16 ⟨0,[],[false,false,false,false]++R⟩ = some (A 0 [] R) := by rfl

theorem encode_zero_cells (k : Nat) : (encode (List.replicate k Digit.zero)).all (!·) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encode,digit,ih]

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  let ds := List.replicate n Digit.zero
  obtain ⟨t,k',ds',ht,hr⟩ := many n 0 ds [] [] (by simp [ds])
  simp only [List.append_nil] at hr
  have hs := join0 (seed (encode ds)) hr
  let z : Z := ⟨0,0,[],[false,false,false,false]++encode ds⟩
  have hz := (run_project p (16+t) z).trans hs
  cases he : zrun p (16+t) z with
  | none => simp [he] at hz
  | some w =>
    have hrun := zrun_sound p m hm (16+t) z w he
    have hb : embed z = blank := by
      unfold embed blank
      congr 1
      funext x
      change (if x ≤ 0 then ([] : List Bool).getD (0-x).toNat false else ([false,false,false,false]++encode ds).getD (x-0-1).toNat false) = false
      have hall : ([false,false,false,false]++encode ds).all (!·) = true := by simp [ds,encode_zero_cells]
      split
      · rfl
      · exact BB6Coverage.Agent10ZipAudit.zeros_getD _ hall _
    rw [hb,show 16+t=n+(16+t-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (16+t-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.SixCounter
