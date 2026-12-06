import Raw55OLF990Gap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9OLF990Gap
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45Pad
open BB6.Agent9Raw55OLF1LE990 (table)
inductive Trace : Cfg → Nat → Cfg → Prop where
  | edge {a b k} : Edge a k b → Trace a k b
  | join {a b c j k} : Trace a j b → Trace b k c → Trace a (j+k) c
theorem Trace.sound {a b k} (h : Trace a k b) : Reach table k (phys a) (phys b) := by
  induction h with
  | edge h => exact BB6.Agent9OLF990Gap.sound h
  | join _ _ h g => exact joinR h g
theorem Trace.joinCast {a b c d x y : Cfg} {j k n : Nat}
    (h : Trace a j b) (g : Trace c k d)
    (hm : b = c) (hx : a = x) (hy : d = y) (hn : j+k = n) :
    Trace x n y := by
  subst c; subst x; subst y; subst n
  exact Trace.join h g
end BB6.Agent9OLF990Gap
