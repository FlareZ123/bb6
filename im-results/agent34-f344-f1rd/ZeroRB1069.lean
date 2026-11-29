import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.ZeroRB1069
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,11,14,22,18,23,23,8,24,5]
def E (L R : List Bool) : Z0 := ⟨2,L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def two : List Bool := [true,true]
def four : List Bool := [true,true,true,true]
def block : List Bool := [false,true,true]
def Exec (a b : Z0) : Prop := ∃ k, 0<k ∧ run0 (table) k a = some b

theorem Exec.of {k a b} (hk : 0<k) (h : run0 (table) k a = some b) : Exec a b := ⟨k,hk,h⟩
theorem Exec.trans {a b c} (h : Exec a b) (g : Exec b c) : Exec a c := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩
theorem Exec.prefix {a b c k} (h : run0 (table) k a = some b) (g : Exec b c) : Exec a c := by
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 h hs⟩

theorem rep_add (b : Bool) (m n : Nat) : List.replicate (m+n) b = List.replicate m b ++ List.replicate n b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]
theorem rep_cons (b : Bool) (n : Nat) (L : List Bool) : List.replicate n b ++ b::L = b::List.replicate n b ++ L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]
theorem z_add (m n : Nat) : z (m+n) = z m ++ z n := rep_add false m n
theorem o_add (m n : Nat) : o (m+n) = o m ++ o n := rep_add true m n

def frame (k : Nat) : List Bool := z k ++ [true]
def stack : List Nat → List Bool
  | [] => []
  | k::ks => frame k ++ stack ks

def right : List Nat → List Bool
  | [] => []
  | k::ks => false::(o k ++ right ks)

theorem stack_append (xs ys : List Nat) : stack (xs++ys)=stack xs++stack ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [stack,ih,List.append_assoc]

theorem startScan (L R : List Bool) :
    run0 table 4 (E (false::true::L) (true::true::R)) = some (E (true::true::false::true::L) R) := rfl

theorem scanOnes (j : Nat) (L R : List Bool) :
    run0 table (3*j) (E (true::true::L) (o j++R)) = some (E (true::true::(z j++L)) R) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have a : run0 table 3 (E (true::true::L) (true::(o j++R))) = some (E (true::true::false::L) (o j++R)) := rfl
    have h := join0 a (ih (false::L))
    rw [show 3*(j+1)=3+3*j by omega]
    rw [show z j++false::L=z (j+1)++L from rep_cons false j L] at h
    exact h

theorem loadFrame (j : Nat) (L R : List Bool) :
    Exec (E (false::true::L) (o (j+2)++false::R))
      (E (false::true::(frame (j+2)++L)) R) := by
  have a := startScan L (o j++false::R)
  have b := scanOnes j (false::true::L) (false::R)
  have c : run0 table 3 (E (true::true::(z j++false::true::L)) (false::R)) =
      some (E (false::true::false::(z j++false::true::L)) R) := rfl
  have h := join0 (join0 a b) c
  rw [show z j++false::true::L=z (j+1)++true::L from rep_cons false j (true::L)] at h
  apply Exec.of (by omega : 0<4+3*j+3)
  simpa only [frame,show o (j+2)=true::true::o j by rfl,show z (j+2)=false::z (j+1) by rfl,List.append_assoc,List.cons_append,List.nil_append] using h

theorem loadLast (j : Nat) (L : List Bool) :
    Exec (E (false::true::L) (o (j+2)))
      (E (false::true::(frame (j+2)++L)) []) := by
  have a := startScan L (o j)
  have b := scanOnes j (false::true::L) []
  simp only [List.append_nil] at b
  have c : run0 table 3 (E (true::true::(z j++false::true::L)) []) =
      some (E (false::true::false::(z j++false::true::L)) []) := rfl
  have h := join0 (join0 a b) c
  rw [show z j++false::true::L=z (j+1)++true::L from rep_cons false j (true::L)] at h
  apply Exec.of (by omega : 0<4+3*j+3)
  simpa only [frame,show o (j+2)=true::true::o j by rfl,show z (j+2)=false::z (j+1) by rfl,List.append_assoc,List.cons_append,List.nil_append] using h

theorem loadAll (xs : List Nat) (hs : ∀ k∈xs, 2≤k) (L : List Bool) :
    Exec (E (false::true::L) (right xs).tail) (E (stack xs.reverse++L) (right [2])) := by
  induction xs generalizing L with
  | nil => exact Exec.of (by decide : 0<10) rfl
  | cons x xs ih =>
    have hx : 2≤x := hs x (by simp)
    have he : x=(x-2)+2 := by omega
    have htail : ∀ k∈xs, 2≤k := fun k hk => hs k (by simp [hk])
    have a : Exec (E (false::true::L) (right (x::xs)).tail)
        (E (false::true::(frame x++L)) (right xs).tail) := by
      cases xs with
      | nil => simpa only [right,List.tail_cons,List.tail_nil,List.append_nil,← he] using loadLast (x-2) L
      | cons y ys => simpa only [right,List.tail_cons,← he] using loadFrame (x-2) L (o y++right ys)
    have b := ih htail (frame x++L)
    have H := a.trans b
    simpa only [List.reverse_cons,stack_append,stack,List.append_nil,List.append_assoc] using H

inductive Kind | two | four | six | eight

def Kind.val : Kind → Nat
  | .two => 2 | .four => 4 | .six => 6 | .eight => 8

def Plain (xs : List Nat) : Prop := ∀ k∈xs, k=2 ∨ k=8

def cfg (ks : List Nat) (k : Kind) (xs : List Nat) : Z0 := E (stack ks) (right (k.val::xs))

inductive Frame : Nat → Kind → Kind → Prop
  | one24 : Frame 1 .two .four
  | one46 : Frame 1 .four .six
  | one68 : Frame 1 .six .eight
  | two22 : Frame 2 .two .two
  | two82 : Frame 2 .eight .two
  | four26 : Frame 4 .two .six
  | five42 : Frame 5 .four .two
  | eight22 : Frame 8 .two .two

inductive Typed : List Nat → Kind → Kind → Prop
  | nil (k : Kind) : Typed [] k k
  | cons : Frame f i j → Typed fs j k → Typed (f::fs) i k

theorem typed_append {xs ys i j k} (h : Typed xs i j) (g : Typed ys j k) : Typed (xs++ys) i k := by
  induction h with
  | nil => exact g
  | cons hf _ ih => exact Typed.cons hf (ih g)

theorem plain_typed (xs : List Nat) (h : Plain xs) : Typed xs.reverse .two .two := by
  induction xs with
  | nil => exact Typed.nil _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    rw [List.reverse_cons]
    rcases hx with rfl | rfl
    · exact typed_append ht (Typed.cons Frame.two22 (Typed.nil _))
    · exact typed_append ht (Typed.cons Frame.eight22 (Typed.nil _))

theorem plain_ge (xs : List Nat) (h : Plain xs) : ∀ k∈xs, 2≤k := by
  intro k hk; rcases h k hk with rfl|rfl <;> decide

theorem startNested (k : Nat) (L R : List Bool) :
    run0 table 5 (E (frame (k+3)++L) (false::R)) =
      some (E (false::true::(frame 1++frame k++L)) R) := rfl

theorem startRoot (R : List Bool) : run0 table 5 (E [] (false::R)) = some (E (false::true::frame 1) R) := rfl

theorem nested (k x : Nat) (xs fs : List Nat) (h : ∀ y∈x::xs, 2≤y) :
    Exec (E (stack ((k+3)::fs)) (right (x::xs)))
      (cfg ((x::xs).reverse++1::k::fs) .two []) := by
  have a := startNested k (stack fs) (o x++right xs)
  have b := loadAll (x::xs) h (frame 1++frame k++stack fs)
  have H := Exec.prefix a b
  simpa only [cfg,stack_append,stack,List.append_assoc,Kind.val,List.append_nil,right] using H

theorem root (x : Nat) (xs : List Nat) (h : ∀ y∈x::xs, 2≤y) :
    Exec (E [] (right (x::xs))) (cfg ((x::xs).reverse++[1]) .two []) := by
  have a := startRoot (o x++right xs)
  have b := loadAll (x::xs) h (frame 1)
  have H := Exec.prefix a b
  simpa only [cfg,stack_append,stack,List.append_nil,Kind.val,right] using H

def Terminal (k : Kind) : Prop := k=.four ∨ k=.eight

def Safe (c : Z0) : Prop := ∃ fs k xs t, Plain xs ∧ Typed fs k t ∧ Terminal t ∧ c=cfg fs k xs

theorem advance {c : Z0} (h : Safe c) : ∃ d, Exec c d ∧ Safe d := by
  obtain ⟨fs,k,xs,t,hp,ht,hend,rfl⟩ := h
  cases ht with
  | nil k =>
    rcases hend with rfl | rfl
    · have a := root 4 xs (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; decide; exact plain_ge xs hp y hy)
      refine ⟨_,a, (4::xs).reverse++[1],.two,[],.eight,by simp [Plain],?_,Or.inr rfl,rfl⟩
      rw [List.reverse_cons,List.append_assoc]
      exact typed_append (plain_typed xs hp) (Typed.cons Frame.four26 (Typed.cons Frame.one68 (Typed.nil _)))
    · have a := root 8 xs (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; decide; exact plain_ge xs hp y hy)
      refine ⟨_,a, (8::xs).reverse++[1],.two,[],.four,by simp [Plain],?_,Or.inl rfl,rfl⟩
      rw [List.reverse_cons,List.append_assoc]
      exact typed_append (plain_typed xs hp) (Typed.cons Frame.eight22 (Typed.cons Frame.one24 (Typed.nil _)))
  | @cons f i j fs t hf ht =>
    cases hf with
    | one24 => exact ⟨cfg fs .four xs,Exec.of (by decide : 0<10) rfl,fs,.four,xs,t,hp,ht,hend,rfl⟩
    | one46 => exact ⟨cfg fs .six xs,Exec.of (by decide : 0<10) rfl,fs,.six,xs,t,hp,ht,hend,rfl⟩
    | one68 => exact ⟨cfg fs .eight xs,Exec.of (by decide : 0<10) rfl,fs,.eight,xs,t,hp,ht,hend,rfl⟩
    | two22 =>
      refine ⟨cfg fs .two (2::xs),Exec.of (by decide : 0<3) rfl,fs,.two,2::xs,t,?_,ht,hend,rfl⟩
      intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; exact Or.inl rfl; exact hp y hy
    | two82 =>
      refine ⟨cfg fs .two (8::xs),Exec.of (by decide : 0<3) rfl,fs,.two,8::xs,t,?_,ht,hend,rfl⟩
      intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; exact Or.inr rfl; exact hp y hy
    | four26 =>
      have a := nested 1 2 xs fs (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; decide; exact plain_ge xs hp y hy)
      refine ⟨_,a,(2::xs).reverse++1::1::fs,.two,[],t,by simp [Plain],?_,hend,rfl⟩
      rw [List.reverse_cons,List.append_assoc]
      exact typed_append (plain_typed xs hp) (Typed.cons Frame.two22 (Typed.cons Frame.one24 (Typed.cons Frame.one46 ht)))
    | five42 =>
      have a := nested 2 4 xs fs (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; decide; exact plain_ge xs hp y hy)
      refine ⟨_,a,(4::xs).reverse++1::2::fs,.two,[],t,by simp [Plain],?_,hend,rfl⟩
      rw [List.reverse_cons,List.append_assoc]
      exact typed_append (plain_typed xs hp) (Typed.cons Frame.four26 (Typed.cons Frame.one68 (Typed.cons Frame.two82 ht)))
    | eight22 =>
      have a := nested 5 2 xs fs (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl|hy; decide; exact plain_ge xs hp y hy)
      refine ⟨_,a,(2::xs).reverse++1::5::fs,.two,[],t,by simp [Plain],?_,hend,rfl⟩
      rw [List.reverse_cons,List.append_assoc]
      exact typed_append (plain_typed xs hp) (Typed.cons Frame.two22 (Typed.cons Frame.one24 (Typed.cons Frame.five42 ht)))

theorem first : run0 table 28 ⟨0,[],[]⟩ = some (cfg [] .four []) := rfl

theorem live (n : Nat) : ∃ t c, n≤t ∧ run0 table t ⟨0,[],[]⟩=some c ∧ Safe c := by
  induction n with
  | zero => exact ⟨28,_,by omega,first,[],.four,[],.four,by simp [Plain],Typed.nil _,Or.inl rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,c,ht,h,hs⟩ := ih
    obtain ⟨d,⟨j,hj,hcd⟩,hd⟩ := advance hs
    exact ⟨t+j,d,by omega,join0 h hcd,hd⟩
#print axioms live
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,c,ht,hr,_⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some c :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some d => rfl
#print axioms never
end BB6.Agent34F344F1.ZeroRB1069
