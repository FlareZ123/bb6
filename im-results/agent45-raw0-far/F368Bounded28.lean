import F368BoundedPending
namespace F368.Grammar.Bounded
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def roster28 : Array Nat := #[0x0, 0x3, 0x4, 0xc, 0x13, 0x14, 0xcb, 0xcc, 0x28c, 0x48c, 0x493, 0x494, 0x228c, 0x3254, 0x328b, 0x328c, 0x1324c, 0x13253, 0x13254, 0x1928c, 0x92494, 0xcb24b, 0xcb24c, 0x28a28b, 0x28a28c, 0x48a28c, 0x892493, 0x892494, 0x228a28c, 0x2452254, 0x3252253, 0x3252254, 0x1324a24b, 0x1324a24c, 0x1944a24c, 0xcb249494, 0x49324928c, 0x328b249254, 0x1325324924c, 0x8a28a28a28c, 0xa2492492494, 0x652252252254, 0x264a24a24a24c, 0x19649492249494, 0x9264928a24928c, 0x651649252249254, 0x264a64924a24924c, 0x19649649249492494, 0x51451649249252254, 0x11249264924928a28c, 0x64a44a64924924a24c, 0x2649449649249249494]

theorem roster28_root : AtBoundary roster28 [] := ⟨0,rfl⟩

theorem roster28_checked : roster28.toList.all (fun c => checkRow roster28 28 (unpack c)) = true := by decide +kernel

theorem roster28_closed : checkAll roster28 28 := by
  intro i c hi
  have hm := Array.mem_of_getElem? hi
  exact List.all_eq_true.mp roster28_checked c (by simpa using hm)

theorem cap28_safe_block {s : List Tok} (hs : AtBoundary roster28 s) (k : Nat) (hk : k ≤ 28) :
    ∃ t u, pendingIter k s = some t ∧ next false t = some u ∧ AtBoundary roster28 u :=
  boundary_block roster28_closed hs k hk

#print axioms cap28_safe_block
end F368.Grammar.Bounded
