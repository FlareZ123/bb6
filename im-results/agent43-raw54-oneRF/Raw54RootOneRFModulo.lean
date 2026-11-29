import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.Modulo
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper

def p : PartialMachine := FAR.fromCodes [7,6,11,4,13,9,14,16,20,23,3,24]
-- F1-hole 1RB1LB_1RC0LB_0RD0RC_1LD0LE_0LF1RF_1RA---.
abbrev F := [false]
abbrev T := [true]
abbrev z (n : Nat) := rep F n
abbrev o (n : Nat) := rep T n
abbrev fr := [false,true]
abbrev O3 := [true,true,true]
abbrev O4 := [true,true,true,true]
abbrev O5 := [true,true,true,true,true]

def Adv (a b : Z0) : Prop := ∃ n, 0<n ∧ run0 p n a = some b
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
theorem trans {a b c : Z0} (h : Adv a b) (g : Adv b c) : Adv a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem enterD (n : Nat) (b : Bool) (L R : List Bool) :
    run0 p (2+n+2) (A (fr++L) ([false,true]++o n++[false,b]++R)) =
      some ⟨3,b::(z (n+2)++O3++L),R⟩ := by
  have h0 : run0 p 2 (A (fr++L) ([false,true]++o n++[false,b]++R)) = some ⟨2,[true]++O3++L,o n++[false,b]++R⟩ := by rfl
  have hstep : ∀ U V : List Bool, run0 p 1 ⟨2,T++U,T++V⟩ = some ⟨2,T++F++U,V⟩ := by intro U V; rfl
  have h1 := sweepR p 2 T [] T F 1 hstep n (O3++L) ([false,b]++R)
  have h2 : run0 p 2 ⟨2,T++z n++O3++L,[false,b]++R⟩ = some ⟨3,b::(z (n+2)++O3++L),R⟩ := by
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h1' : run0 p n ⟨2,T++O3++L,o n++[false,b]++R⟩ = some ⟨2,T++z n++O3++L,[false,b]++R⟩ := by simpa only [Nat.one_mul,List.nil_append,List.append_assoc] using h1
  exact join0 (join0 h0 h1') h2

theorem gap1 (n : Nat) (L R : List Bool) : Adv (A (fr++L) ([false,true]++o n++[false,true]++R)) (A (fr++z n++O3++L) (false::R)) := by
  have h := enterD n true L R
  have h2 : run0 p 3 ⟨3,true::(z (n+2)++O3++L),R⟩ = some (A (fr++z n++O3++L) (false::R)) := by
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  exact ⟨2+n+2+3,by omega,join0 h h2⟩

theorem gap2 (n : Nat) (L R : List Bool) : Adv (A (fr++L) ([false,true]++o n++[false,false]++R)) (A (O4++L) (o (n+2)++R)) := by
  have h := enterD n false L R
  have hs : ∀ U V : List Bool, run0 p 1 ⟨3,F++U,V⟩ = some ⟨3,U,T++V⟩ := by intro U V; rfl
  have h1 := sweepL p 3 [] [] F T 1 hs (n+3) (O3++L) R
  have h1' : run0 p (n+3) ⟨3,false::(z (n+2)++O3++L),R⟩ = some ⟨3,O3++L,o (n+3)++R⟩ := by
    simpa only [Nat.one_mul,List.nil_append,List.append_assoc,rep,List.cons_append] using h1
  have h2 : run0 p 3 ⟨3,O3++L,o (n+3)++R⟩ = some (A (O4++L) (o (n+2)++R)) := by
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  exact ⟨2+n+2+(n+3)+3,by omega,join0 (join0 h h1') h2⟩

theorem b4one (L R : List Bool) : Adv (A (O4++[false]++O3++L) R) (A (O5++L) (true::false::true::R)) := ⟨11,by decide,by rfl⟩
theorem b5one (L R : List Bool) : Adv (A (O5++[false]++O3++L) R) (A (O5++L) (true::false::false::true::R)) := ⟨12,by decide,by rfl⟩
theorem b4zero (L R : List Bool) : Adv (A (O4++[false,false,false]++L) R) (A (fr++L) ([false,true,true,false,true]++R)) := ⟨11,by decide,by rfl⟩
theorem b5zero (L R : List Bool) : Adv (A (O5++[false,false,false]++L) R) (A (fr++L) ([false,true,true,false,false,true]++R)) := ⟨12,by decide,by rfl⟩

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a++rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

def lblock (k : Nat) : List Bool := z (3*k+1)++O3
def lword : List Nat → List Bool
  | [] => []
  | k::ks => lblock k++lword ks
inductive RTok | short | long (k : Nat)
  deriving DecidableEq, Repr

def rtok : RTok → List Bool
  | .short => [false,false,true,true]
  | .long k => false::o (3*k+3)
def rword : List RTok → List Bool
  | [] => []
  | t::ts => rtok t++rword ts

def Lstack (ls : List Nat) (l : Nat) : List Bool := lword ls++z l
def Tail (rs : List RTok) (a r : Nat) : List Bool := rword rs++F++o (a+3)++z r

def Normal (ls : List Nat) (k : Nat) (rs : List RTok) (a l r : Nat) : Z0 := A (fr++Lstack ls l) (F++o (3*k+2)++Tail rs a r)
def Terminal (ls : List Nat) (a l r : Nat) : Z0 := A (fr++Lstack ls l) (F++o (a+2)++z r)

theorem Lnil (l : Nat) : Lstack [] (l+3) = [false,false,false]++z l := by simp only [Lstack,lword,List.nil_append,rep,List.append_assoc,List.cons_append]
theorem Lone (ls : List Nat) (l : Nat) : Lstack (0::ls) l = F++O3++Lstack ls l := by simp only [Lstack,lword,lblock,rep,List.append_assoc,List.nil_append]
theorem Lmore (ls : List Nat) (k l : Nat) : Lstack ((k+1)::ls) l = [false,false,false]++Lstack (k::ls) l := by
  simp only [Lstack,lword,lblock]
  change (rep F (3*(k+1)+1)++O3)++lword ls++z l = [false,false,false]++((rep F (3*k+1)++O3)++lword ls++z l)
  rw [show 3*(k+1)+1=3+(3*k+1) by omega,rep_add F 3 (3*k+1)]
  simp only [List.append_assoc]
  rfl

theorem back5 (ls : List Nat) (rs : List RTok) (a l r : Nat) :
    ∃ ls' rs' l', l ≤ l' ∧ Adv (A (O5++Lstack ls (l+3)) (true::Tail rs a r)) (Normal ls' 0 rs' a l' r) := by
  induction ls generalizing rs with
  | nil =>
    refine ⟨[],.short::rs,l,by omega,?_⟩
    have h := b5zero (z l) (true::Tail rs a r)
    simpa only [Lnil,Normal,Lstack,lword,rep,Tail,rword,rtok,List.append_assoc,List.nil_append,List.cons_append] using h
  | cons k ls ih =>
    cases k with
    | zero =>
      obtain ⟨ls',rs',l',hl,h⟩ := ih (.short::rs)
      refine ⟨ls',rs',l',hl,?_⟩
      have g := b5one (Lstack ls (l+3)) (true::Tail rs a r)
      rw [Lone]
      have g' : Adv (A (O5++(F++O3++Lstack ls (l+3))) (true::Tail rs a r)) (A (O5++Lstack ls (l+3)) (true::Tail (.short::rs) a r)) := by
        simpa only [Tail,rword,rtok,List.append_assoc,List.cons_append,List.nil_append] using g
      exact trans g' h
    | succ k =>
      refine ⟨k::ls,.short::rs,l+3,by omega,?_⟩
      have g := b5zero (Lstack (k::ls) (l+3)) (true::Tail rs a r)
      simpa only [Lmore,Normal,rep,Tail,rword,rtok,List.append_assoc,List.cons_append,List.nil_append] using g

theorem back4 (ls : List Nat) (rs : List RTok) (a l r : Nat) (R : List Bool)
    (hR : false::true::R = Tail rs a r) :
    ∃ ls' rs' l', l ≤ l' ∧ Adv (A (O4++Lstack ls (l+3)) R) (Normal ls' 0 rs' a l' r) := by
  induction ls with
  | nil =>
    refine ⟨[],rs,l,by omega,?_⟩
    have g := b4zero (z l) R
    have g' : Adv (A (O4++Lstack [] (l+3)) R) (A (fr++z l) ([false,true,true]++(false::true::R))) := by
      simpa only [Lnil,List.append_assoc,List.cons_append,List.nil_append] using g
    rw [hR] at g'
    exact g'
  | cons k ls _ =>
    cases k with
    | zero =>
      have g := b4one (Lstack ls (l+3)) R
      have g' : Adv (A (O4++Lstack (0::ls) (l+3)) R) (A (O5++Lstack ls (l+3)) (true::Tail rs a r)) := by
        rw [← hR]
        simpa only [Lone,List.append_assoc] using g
      obtain ⟨ls',rs',l',hl,h⟩ := back5 ls rs a l r
      exact ⟨ls',rs',l',hl,trans g' h⟩
    | succ k =>
      refine ⟨k::ls,rs,l+3,by omega,?_⟩
      have g := b4zero (Lstack (k::ls) (l+3)) R
      have g' : Adv (A (O4++Lstack ((k+1)::ls) (l+3)) R) (A (fr++Lstack (k::ls) (l+3)) ([false,true,true]++(false::true::R))) := by
        simpa only [Lmore,List.append_assoc,List.cons_append,List.nil_append] using g
      rw [hR] at g'
      exact g'

inductive Mode | normal (k : Nat) (rs : List RTok) (a : Nat) | terminal (a : Nat)
def Config (ls : List Nat) (s : Mode) (l r : Nat) : Z0 :=
  match s with
  | .normal k rs a => Normal ls k rs a l r
  | .terminal a => Terminal ls a l r

theorem advance (ls : List Nat) (s : Mode) (l r : Nat) :
    ∃ ls' s' l' r', l ≤ l' ∧ r ≤ r' ∧ Adv (Config ls s (l+3) (r+2)) (Config ls' s' l' r') := by
  cases s with
  | normal k rs a =>
    cases rs with
    | nil =>
      refine ⟨k::ls,.terminal a,l+3,r+2,by omega,by omega,?_⟩
      have h := gap1 (3*k+1) (Lstack ls (l+3)) (o (a+2)++z (r+2))
      simpa only [Config,Normal,Terminal,Lstack,lword,lblock,Tail,rword,rep,List.append_assoc,List.cons_append,List.nil_append] using h
    | cons t rs =>
      cases t with
      | long b =>
        refine ⟨k::ls,.normal b rs a,l+3,r+2,by omega,by omega,?_⟩
        have h := gap1 (3*k+1) (Lstack ls (l+3)) (o (3*b+2)++Tail rs a (r+2))
        simpa only [Config,Normal,Lstack,lword,lblock,Tail,rword,rtok,rep,List.append_assoc,List.cons_append,List.nil_append] using h
      | short =>
        let R := o (3*k+3)++[true,true]++Tail rs a (r+2)
        have h : Adv (Normal ls k (.short::rs) a (l+3) (r+2)) (A (O4++Lstack ls (l+3)) R) := by
          have g := gap2 (3*k+1) (Lstack ls (l+3)) ([true,true]++Tail rs a (r+2))
          simpa only [Normal,Tail,rword,rtok,R,rep,List.append_assoc,List.cons_append,List.nil_append] using g
        have hR : false::true::R = Tail (.long (k+1)::rs) a (r+2) := by
          simp only [R,Tail,rword,rtok,List.append_assoc]
          rw [show 3*(k+1)+3 = (3*k+3)+3 by omega]
          change false::true::(rep T (3*k+3) ++ ([true,true] ++ _)) = (false::rep T ((3*k+3)+3)) ++ _
          rw [rep_add T (3*k+3) 3]
          let U := rword rs ++ (F ++ (o (a+3) ++ z (r+2)))
          change false::(T++(rep T (3*k+3) ++ ([true,true]++U))) = false::((rep T (3*k+3)++rep T 3)++U)
          rw [← List.append_assoc T (rep T (3*k+3)) _, ← rep_snoc T (3*k+3)]
          simp only [List.append_assoc]
          rfl
        obtain ⟨ls',rs',l',hl,g⟩ := back4 ls (.long (k+1)::rs) a l (r+2) R hR
        exact ⟨ls',.normal 0 rs' a,l',r+2,hl,by omega,trans h g⟩
  | terminal a =>
    let R := o (a+3)++z r
    have h : Adv (Terminal ls a (l+3) (r+2)) (A (O4++Lstack ls (l+3)) R) := by
      have g := gap2 (a+1) (Lstack ls (l+3)) (z r)
      simpa only [Terminal,R,rep,List.append_assoc,List.cons_append,List.nil_append] using g
    have hR : false::true::R = Tail [] (a+1) r := by
      simp only [R,Tail,rword,List.nil_append,rep,List.append_assoc,List.cons_append]
    obtain ⟨ls',rs',l',hl,g⟩ := back4 ls [] (a+1) l r R hR
    exact ⟨ls',.normal 0 rs' (a+1),l',r,hl,by omega,trans h g⟩

theorem grow (n : Nat) (ls : List Nat) (s : Mode) (l r : Nat) (hl : 3*n ≤ l) (hr : 2*n ≤ r) :
    ∃ t ls' s' l' r', n ≤ t ∧ run0 p t (Config ls s l r) = some (Config ls' s' l' r') := by
  induction n generalizing ls s l r with
  | zero => exact ⟨0,ls,s,l,r,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨ls',s',l',r',hl',hr',t,ht,h⟩ := advance ls s (l-3) (r-2)
    rw [show l-3+3=l by omega,show r-2+2=r by omega] at h
    obtain ⟨u,ls'',s'',l'',r'',hu,h'⟩ := ih ls' s' l' r' (by omega) (by omega)
    exact ⟨t+u,ls'',s'',l'',r'',by omega,join0 h h'⟩

theorem seed (l r : Nat) : run0 p 18 (A (z (l+4)) (z (r+3))) = some (Config [] (.terminal 2) l r) := by
  simp only [rep,Config,Terminal,Lstack,lword,List.nil_append,List.append_assoc,List.cons_append]
  rfl

theorem zeros (n : Nat) : (z n).all (!·) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep,ih]

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ls,s,l,r,ht,h⟩ := grow n [] (.terminal 2) (3*n) (2*n) (by omega) (by omega)
  let zz : Z := ⟨0,0,z (3*n+4),z (2*n+3)⟩
  have he := join0 (seed (3*n) (2*n)) h
  have hz := (run_project p (18+t) zz).trans he
  cases hrun : zrun p (18+t) zz with
  | none => simp [hrun] at hz
  | some w =>
    have H := zrun_sound p m hm (18+t) zz w hrun
    have hb : embed zz = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (zeros _) (zeros _)
    rw [hb,show 18+t=n+(18+t-n) by omega,run_append] at H
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (18+t-n)) = some (embed w) at H
      rw [hn] at H
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.Modulo
