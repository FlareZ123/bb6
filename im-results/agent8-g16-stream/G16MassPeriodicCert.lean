import G16MassRoot

namespace G16MassPeriodicCert
open G16MassWords G16MassBridge G16MassRoot

def repeatWord (q : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => repeatWord q n++q

theorem repeat_add (q : List Nat) (a b : Nat) :
    repeatWord q (a+b)=repeatWord q a++repeatWord q b := by
  induction b with
  | zero => simp [repeatWord]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,repeatWord,repeatWord,ih,List.append_assoc]

theorem repeat_mul (q : List Nat) (a b : Nat) :
    repeatWord (repeatWord q a) b=repeatWord q (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [repeatWord,Nat.mul_succ,repeat_add,ih]

def Pref (w v : List Nat) : Prop := ∃ t,v=w++t

theorem pref_refl (w : List Nat) : Pref w w := ⟨[],by simp⟩

theorem pref_trans {w v z : List Nat} (h : Pref w v) (g : Pref v z) :
    Pref w z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a++b,by rw [hb,ha,List.append_assoc]⟩

theorem pref_run (x a : Nat) {w v : List Nat} (h : Pref w v) :
    Pref (G16MassWords.run x a w).2.2 (G16MassWords.run x a v).2.2 := by
  obtain ⟨t,rfl⟩ := h
  rw [G16MassWords.run_append]
  rcases hw : G16MassWords.run x a w with ⟨y,b,ws⟩
  rcases ht : G16MassWords.run y b t with ⟨z,c,ts⟩
  exact ⟨ts,by simp [ht]⟩

theorem pref_repeat (p q : List Nat) (a b : Nat) (h : a≤b) :
    Pref (p++repeatWord q a) (p++repeatWord q b) := by
  refine ⟨repeatWord q (b-a),?_⟩
  rw [List.append_assoc,←repeat_add]
  congr 2
  omega

def Represents (p q w : List Nat) : Prop := ∃ k,Pref w (p++repeatWord q k)

theorem cycle_repeat (x a : Nat) (q r : List Nat)
    (h : G16MassWords.run x a q=(x,a,r)) (m : Nat) :
    G16MassWords.run x a (repeatWord q m)=(x,a,repeatWord r m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatWord,G16MassWords.run_append,ih]
    simp [h,repeatWord]

theorem lift_rep {p q p' q' w : List Nat} {s c x a : Nat}
    (hc : 0<c)
    (hseed : G16MassWords.run 0 0 (p++repeatWord q s)=(x,a,p'))
    (hcycle : G16MassWords.run x a (repeatWord q c)=(x,a,q'))
    (hw : Represents p q w) : Represents p' q' (massNext w) := by
  obtain ⟨k,hk⟩ := hw
  have hm : k≤s+c*k := by
    have hh := Nat.mul_le_mul_right k (show 1≤c by omega)
    simp only [Nat.one_mul] at hh
    omega
  have hpre := pref_trans hk (pref_repeat p q k (s+c*k) hm)
  have hrun := pref_run 0 0 hpre
  rw [repeat_add,←List.append_assoc,←repeat_mul,G16MassWords.run_append,hseed] at hrun
  have hh := cycle_repeat x a (repeatWord q c) q' hcycle k
  simp only [hh] at hrun
  exact ⟨k,hrun⟩

theorem represented_head {p q w : List Nat} {u : Nat}
    (hp : p.head?=some u) (hu : u≠6)
    (hw : Represents p q w) : w.head?≠some 6 := by
  intro h
  obtain ⟨k,t,ht⟩ := hw
  cases p with
  | nil => simp at hp
  | cons v vs =>
    cases w with
    | nil => simp at h
    | cons a as =>
      simp only [List.head?_cons,Option.some.injEq] at hp h
      simp only [List.cons_append,List.cons.injEq] at ht
      omega

/-- Each layer certificate checks a concrete seed and a closed period in
the exact virgin mass transducer. This is a finite depth theorem valid
for arbitrarily long prefixes of the infinite input. -/
inductive DepthCert : Nat → List Nat → List Nat → Prop
  | zero (p q : List Nat) : DepthCert 0 p q
  | cons {d : Nat} {p q p' q' : List Nat} {s c x a u : Nat}
      (hp : p.head?=some u) (hu : u≠6) (hc : 0<c)
      (hseed : G16MassWords.run 0 0 (p++repeatWord q s)=(x,a,p'))
      (hcycle : G16MassWords.run x a (repeatWord q c)=(x,a,q'))
      (tail : DepthCert d p' q') : DepthCert (d+1) p q

theorem DepthCert.safe {d : Nat} {p q : List Nat} (h : DepthCert d p q)
    (w : List Nat) (hw : Represents p q w) : sixAvoid d w := by
  induction h generalizing w with
  | zero => trivial
  | cons hp hu hc hs hcy ht ih =>
    exact ⟨represented_head hp hu hw,ih _ (lift_rep hc hs hcy hw)⟩

theorem root_repr (k : Nat) : Represents [25,18,75] [64] (rootPrefix k) := by
  have h : rootPrefix k=[25,18,75]++repeatWord [64] k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [rootPrefix,repeatWord,ih,List.append_assoc]
  exact ⟨k,h ▸ pref_refl _⟩

theorem cert_root_safe (d : Nat) (h : DepthCert d [25,18,75] [64]) :
    ∀ k,sixAvoid d (rootPrefix k) :=
  fun k => h.safe _ (root_repr k)

#print axioms cert_root_safe
end G16MassPeriodicCert
