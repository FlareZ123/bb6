import ZeroRC2065Language
import SweepPumping
import FARCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.ZeroRC2065
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,17,18,12,23,14,3,9]
def ones (n : Nat) : List Bool := List.replicate n true
def zeros (n : Nat) : List Bool := List.replicate n false
def E (l r : List Bool) : Z0 := ⟨4,l,r⟩
def D (l r : List Bool) : Z0 := ⟨3,l,r⟩
def bits : Word → List Bool
  | [] => []
  | (r,a)::xs => zeros r ++ ones a ++ bits xs
def root (w : Word) : Z0 := E [] (ones 4 ++ bits w)

theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := by rfl
theorem zeros_succ (n : Nat) : zeros (n+1) = false::zeros n := by rfl
theorem ones_add (n m : Nat) : ones (n+m) = ones n ++ ones m := by
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,ones_succ,ih,ones_succ]; rfl
theorem zeros_add (n m : Nat) : zeros (n+m) = zeros n ++ zeros m := by
  induction n with
  | zero => simp [zeros]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,zeros_succ,ih,zeros_succ]; rfl
theorem bits_head (w : Word) (h : Good w) : (bits w).headD false = false := by
  cases w with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hx,_⟩ := good_cons h
    rcases x with ⟨r,a⟩
    change 0<r ∧ 3≤a at hx
    cases r with
    | zero => omega
    | succ r => rfl

theorem bits_tail (r a : Nat) (xs : Word) (hr : 0<r) :
    (bits ((r,a)::xs)).tail = zeros (r-1) ++ ones a ++ bits xs := by
  cases r with
  | zero => omega
  | succ r => rfl

theorem scan1step (l R : List Bool) (hl : l.headD false = false) :
    run0 table 5 (E l (true::true::true::R)) = some (E (false::true::l.tail) (true::true::R)) := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> first | rfl | contradiction

theorem scan1end (l S : List Bool) (hl : l.headD false = false) (hs : S.headD false = false) :
    run0 table 3 (E l (true::true::S)) = some (E (false::false::false::true::l.tail) S.tail) := by
  cases l with
  | nil => cases S with | nil => rfl | cons b S => cases b <;> first | rfl | contradiction
  | cons b l =>
    cases b with
    | true => contradiction
    | false => cases S with | nil => rfl | cons b S => cases b <;> first | rfl | contradiction

theorem scan2step (l R : List Bool) (hl : l.headD false = false) :
    run0 table 6 (E l (false::true::true::true::R)) = some (E (false::true::true::l.tail) (true::true::R)) := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> first | rfl | contradiction

theorem scan2end (l S : List Bool) (hl : l.headD false = false) (hs : S.headD false = false) :
    run0 table 4 (E l (false::true::true::S)) = some (E (false::false::false::true::true::l.tail) S.tail) := by
  cases l with
  | nil => cases S with | nil => rfl | cons b S => cases b <;> first | rfl | contradiction
  | cons b l =>
    cases b with
    | true => contradiction
    | false => cases S with | nil => rfl | cons b S => cases b <;> first | rfl | contradiction

theorem scan_one (n : Nat) (l S : List Bool) (hl : l.headD false = false) (hs : S.headD false = false) :
    run0 table (5*n+3) (E l (ones (n+2)++S)) =
    some (E (false::false::false::(ones (n+1)++l.tail)) S.tail) := by
  induction n generalizing l with
  | zero => exact scan1end l S hl hs
  | succ n ih =>
    have h1 := scan1step l (ones n++S) hl
    have h2 := ih (false::true::l.tail) rfl
    have h := join0 h1 h2
    rw [show 5*(n+1)+3=5+(5*n+3) by omega]
    have he : ones (n+1) ++ true::l.tail = ones (n+2) ++ l.tail := by
      rw [show true::l.tail=ones 1++l.tail by rfl,←List.append_assoc,←ones_add]
    simp only [List.tail_cons] at h
    rw [he] at h
    exact h

theorem scan_two (n : Nat) (l S : List Bool) (hl : l.headD false = false) (hs : S.headD false = false) :
    run0 table (5*n+4) (E l (false::(ones (n+2)++S))) =
    some (E (false::false::false::(ones (n+2)++l.tail)) S.tail) := by
  cases n with
  | zero => exact scan2end l S hl hs
  | succ n =>
    have h1 := scan2step l (ones n++S) hl
    have h2 := scan_one n (false::true::true::l.tail) S rfl hs
    have h := join0 h1 h2
    rw [show 5*(n+1)+4=6+(5*n+3) by omega]
    have he : ones (n+1) ++ true::true::l.tail = ones (n+3) ++ l.tail := by
      rw [show true::true::l.tail=ones 2++l.tail by rfl,←List.append_assoc,←ones_add]
    simp only [List.tail_cons] at h
    rw [he] at h
    exact h

theorem scan_pair (r a : Nat) (l : List Bool) (xs : Word) (hr : 0<r ∧ r≤2) (ha : 3≤a)
    (hl : l.headD false = false) (hx : Good xs) :
    run0 table (5*a+r-8) (E l (bits ((r,a)::xs)).tail) =
    some (E (false::false::false::(ones (a+r-2)++l.tail)) (bits xs).tail) := by
  have hs := bits_head xs hx
  rw [bits_tail r a xs hr.1]
  have h : r=1 ∨ r=2 := by omega
  rcases h with rfl|rfl
  · have H := scan_one (a-2) l (bits xs) hl hs
    rw [show a-2+2=a by omega,show a-2+1=a+1-2 by omega,show 5*(a-2)+3=5*a+1-8 by omega] at H
    exact H
  · have H := scan_two (a-2) l (bits xs) hl hs
    rw [show a-2+2=a by omega,show 5*(a-2)+4=5*a+2-8 by omega] at H
    rw [show a+2-2=a by omega]
    exact H

theorem sweep (k : Nat) (L R : List Bool) :
    run0 table k (D (ones k++L) R) = some (D L (zeros k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 table 1 (D (true::(ones k++L)) R) = some (D (ones k++L) (false::R)) := rfl
    have h := join0 h1 (ih (false::R))
    rw [show k+1=1+k by omega]
    have he : zeros k ++ false::R = zeros (k+1) ++ R := by
      rw [show false::R=zeros 1++R by rfl,←List.append_assoc,←zeros_add]
    rw [show k+1=1+k by omega] at he
    rw [he] at h
    simpa only [show 1+k=k+1 by omega,ones_succ,List.cons_append] using h

theorem turn (L S : List Bool) :
    run0 table 10 (E (false::false::false::L) (false::false::false::S)) =
    some (E (false::L) (true::false::true::true::true::S)) := rfl

theorem turnBlank (L : List Bool) :
    run0 table 10 (E (false::false::false::L) []) =
    some (E (false::L) [true,false,true,true,true]) := rfl

theorem popPrefix (L T : List Bool) :
    run0 table 5 (E (false::L) (true::false::T)) = some (D L (true::true::true::T)) := rfl

theorem popExplicit (k : Nat) (L T : List Bool) :
    run0 table (k+6) (E (false::(ones k++false::false::L)) (true::false::T)) =
    some (E (false::L) (true::(zeros k++ones 3++T))) := by
  have h1 := popPrefix (ones k++false::false::L) T
  have h2 := sweep k (false::false::L) (ones 3++T)
  have h3 : run0 table 1 (D (false::false::L) (zeros k++ones 3++T)) = some (E (false::L) (true::(zeros k++ones 3++T))) := rfl
  rw [show k+6=5+k+1 by omega]
  exact join0 (join0 h1 h2) (by simpa only [List.append_assoc] using h3)

theorem popBlank (k : Nat) (T : List Bool) :
    run0 table (k+6) (E (false::ones k) (true::false::T)) =
    some (E [] (true::(zeros k++ones 3++T))) := by
  have h1 := popPrefix (ones k) T
  have h2 := sweep k [] (ones 3++T)
  have h3 : run0 table 1 (D [] (zeros k++ones 3++T)) = some (E [] (true::(zeros k++ones 3++T))) := rfl
  rw [show k+6=5+k+1 by omega]
  have h2' : run0 table k (D (ones k) (true::true::true::T)) = some (D [] (zeros k++(ones 3++T))) := by
    rw [List.append_nil] at h2
    exact h2
  exact join0 (join0 h1 h2') (by simpa only [List.append_assoc] using h3)

theorem norm (T : List Bool) : run0 table 6 (E [] (true::false::T)) = some (E [] (ones 4++T)) := rfl

theorem trans_none (w : Word) : trans none w = some w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [trans,emit,ih]

theorem unwind (w : Word) (p : Nat) (L : List Bool) (v : Word)
    (hw : Good w) (hp : 0<p) (ht : trans (some p) w = some v) :
    ∃ a tail t, v=(p,a)::tail ∧ 3≤a ∧ 0<t ∧
    run0 table t (E (false::false::false::(ones (p+1)++L)) (bits w).tail) =
    some (E (false::(ones (p+1)++L)) (true::false::(ones (a-3)++bits tail))) := by
  induction w generalizing p L v with
  | nil =>
    simp [trans,finish] at ht
    subst v
    exact ⟨6,[],10,rfl,by omega,by omega,turnBlank _⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons hw
    rcases x with ⟨r,a⟩
    change 0<r ∧ 3≤a at hx
    by_cases hr : r≤2
    · let p' := r+a-3
      have hp' : 0<p' := by dsimp [p']; omega
      cases htr : trans (some p') xs with
      | none => simp [trans,emit,hr,show r+a-3=p' from rfl,htr] at ht
      | some zs =>
        have hv : v=(p,3)::zs := by simpa [trans,emit,hr,show r+a-3=p' from rfl,htr] using ht.symm
        subst v
        let L' := false::false::(ones (p+1)++L)
        obtain ⟨b,ys,t,hzs,hb,hpos,hu⟩ := ih p' L' zs hxs hp' htr
        have hscan := scan_pair r a (false::L') xs ⟨hx.1,hr⟩ hx.2 rfl hxs
        rw [show a+r-2=p'+1 by dsimp [p']; omega] at hscan
        have hpop := popExplicit (p'+1) (ones (p+1)++L) (ones (b-3)++bits ys)
        have hrun := join0 (join0 hscan hu) hpop
        refine ⟨3,zs,5*a+r-8+t+(p'+1+6),rfl,by omega,by omega,?_⟩
        rw [hzs]
        have he : ones 3 ++ (ones (b-3) ++ bits ys) = ones b ++ bits ys := by
          rw [←List.append_assoc,←ones_add,show 3+(b-3)=b by omega]
        rw [show ones (3-3)=[] by rfl]
        simpa only [L',List.append_assoc,zeros_succ,List.cons_append,bits,he,List.nil_append] using hrun
    · by_cases h3 : r=3
      · simp [trans,emit,h3] at ht
      · by_cases h4 : r=4
        · subst r
          have hv : v=(p,6+a)::xs := by simpa [trans,emit,trans_none] using ht.symm
          subst v
          refine ⟨6+a,xs,10,rfl,by omega,by omega,?_⟩
          rw [bits_tail 4 a xs (by omega)]
          have H := turn (ones (p+1)++L) (ones a++bits xs)
          have he : ones 3 ++ (ones a ++ bits xs) = ones (6+a-3) ++ bits xs := by
            rw [←List.append_assoc,←ones_add,show 3+a=6+a-3 by omega]
          change run0 table 10 (E (false::false::false::(ones (p+1)++L)) (false::false::false::(ones a++bits xs))) = _
          rw [←he]
          exact H
        · have hv : v=(p,6)::(r-4,a)::xs := by simpa [trans,emit,hr,h3,h4,trans_none] using ht.symm
          subst v
          refine ⟨6,(r-4,a)::xs,10,rfl,by omega,by omega,?_⟩
          rw [bits_tail r a xs hx.1,show r-1=3+(r-4) by omega,zeros_add]
          have H := turn (ones (p+1)++L) (zeros (r-4)++ones a++bits xs)
          simp only [bits,List.append_assoc]
          rw [show zeros 3=[false,false,false] by rfl,show ones (6-3)=[true,true,true] by rfl]
          simpa only [List.cons_append,List.nil_append,List.append_assoc] using H

theorem root_return (w v : Word) (hw : Good w) (ht : trans (some 2) w = some v) :
    ∃ t, 0<t ∧ run0 table t (root w) = some (root v) := by
  have hs := scan_one 2 [] (bits w) rfl (bits_head w hw)
  obtain ⟨a,ys,t,hv,ha,hpos,hu⟩ := unwind w 2 [] v hw (by omega) ht
  subst v
  have hpop := popBlank 3 (ones (a-3)++bits ys)
  have hnorm := norm (zeros 2++ones 3++(ones (a-3)++bits ys))
  have H := join0 (join0 (join0 hs hu) hpop) hnorm
  refine ⟨13+t+9+6,by omega,?_⟩
  have he : ones 3 ++ (ones (a-3) ++ bits ys) = ones a ++ bits ys := by
    rw [←List.append_assoc,←ones_add,show 3+(a-3)=a by omega]
  simpa only [root,bits,List.append_nil,List.append_assoc,he] using H

theorem first : run0 table 105 ⟨0,[],[]⟩ = some (root [(8,6)]) := rfl

theorem live (n : Nat) : ∃ t w, n≤t ∧ Admitted w ∧ run0 table t ⟨0,[],[]⟩=some (root w) := by
  induction n with
  | zero => exact ⟨105,[(8,6)],by omega,seed_admitted,first⟩
  | succ n ih =>
    obtain ⟨t,w,ht,hw,hr⟩ := ih
    obtain ⟨v,htr,hv⟩ := root_closed w hw
    obtain ⟨k,hk,hret⟩ := root_return w v hw.1 htr
    exact ⟨t+k,v,by omega,hv,join0 hr hret⟩

#print axioms root_return
#print axioms live
end BB6.Agent34F344F1.ZeroRC2065
