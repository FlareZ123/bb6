import H272CanonicalAncestry

namespace H272CanonicalAncestry
open H272Region

def base (k : Nat) : Int := 84*(2:Int)^k-3*(k:Int)
def stride (k j : Nat) : Int := 3*(k:Int)+44+24*(j:Int)
def middle (k : Nat) (q : Int) : Point :=
  ⟨84*(2:Int)^k+3-q,28*(2:Int)^k+9-q⟩

theorem dPoint_reset (a s : Int) (k : Nat) :
    dPoint (resetPoint a s) k =
      ⟨s+3*(k:Int),s+3*(k:Int)-((a+6)*(2:Int)^k-6)⟩ := by
  simp [dPoint,dTr,Tr.app,resetPoint,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem middle_dev (k : Nat) (q : Int) : dev (middle k q)=24-2*q := by
  simp [dev,middle]; omega

/-- A genuine canonical-reset predecessor, via D^(k+1) (UDVD)^j UDVX.
    This is exact source arithmetic reachability, not a residue abstraction.
    Both offsets are measured backwards from the divergent reset rank. -/
theorem canonical_predecessor (k j : Nat) (δ q : Int)
    (hk : (k:Int)%4=0) (hp : 4≤(2:Int)^k)
    (hδ : 0≤δ) (hm : δ%4=0)
    (hq : q=δ+stride k j) (hqmax : q≤28*(2:Int)^k+8)
    (hl : 8*q*(16:Int)^j≤base k-δ-14)
    (hh : base k-δ+10≤32*q*(16:Int)^j) :
    Rch (resetPoint 22 (base k-q)) (resetPoint 22 (base k-δ)) := by
  have hqpos : 1≤q := by simp [stride] at hq; omega
  have hqmod : q%4=0 := by simp [stride] at hq; omega
  let p := resetPoint 22 (base k-q)
  let m := middle k q
  have ha : 6≤p.a := by simp [p,Point.a,resetPoint]; omega
  have hd : Rch p (dPoint p (k+1)) := by
    apply d_path p ha
    intro _
    rw [show k+1-1=k by omega]
    simp [p,dPoint_reset,validD,Lin.val,base]
    omega
  have hdm : dPoint p (k+1)=m := by
    simp [p,m,dPoint_reset,middle,base,Int.pow_succ,Int.natCast_add,Int.mul_add]
    constructor <;> omega
  rw [hdm] at hd
  have hs : m.s%4=3 := by simp [m,middle]; omega
  have hb : m.b%4=1 := by simp [m,middle]; omega
  have hS : 100≤m.s := by simp [m,middle]; omega
  have he : dev m≤22 := by rw [show m=middle k q by rfl,middle_dev]; omega
  have hfs : (cyPoint m j).s=base k-δ-41 := by
    rw [cyPoint_s]
    simp [m,middle,base,stride] at *
    omega
  have hfe : dev (cyPoint m j)=24-2*(q*(16:Int)^j) := by
    rw [cyPoint_dev,show m=middle k q by rfl,middle_dev]
    simp [Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have hfl : 69≤(cyPoint m j).s+4*dev (cyPoint m j) := by
    rw [hfs,hfe]
    simp [Int.mul_assoc] at hl
    omega
  have hfh : (cyPoint m j).s+16*dev (cyPoint m j)≤333 := by
    rw [hfs,hfe]
    simp [Int.mul_assoc] at hh
    omega
  have hc : Rch m (cyPoint m j) := by
    apply cyPoint_path m hs hb hS he
    intro hj
    have e : j-1+1=j := by omega
    have hguard := hfl
    rw [←e,cyPoint_succ,cycle_dev] at hguard
    -- Rewrite only the rank projection of the cycle; retain the deviation.
    have hS' : 100≤(cyPoint m (j-1)).s := by rw [cyPoint_s]; omega
    simp only [cycle] at hguard
    omega
  obtain ⟨hs',hb'⟩ := cyPoint_mod m hs hb j
  have hS' : 100≤(cyPoint m j).s := by rw [cyPoint_s]; omega
  have he' : dev (cyPoint m j)≤24 := by have h:=cyPoint_dev_le22 m he j; omega
  have ht := tail_sound (cyPoint m j) hs' hb' hS' he' hfl hfh
  rw [hfs,show base k-δ-41+41=base k-δ by omega] at ht
  exact rch_trans hd (rch_trans hc ht)

#print axioms canonical_predecessor
end H272CanonicalAncestry
