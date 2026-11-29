import BlankPadding
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller
theorem word_of_pad_eq (a b : List Bool)
    (h : a ++ List.replicate (b.length-a.length) false =
      b ++ List.replicate (a.length-b.length) false) : WordEq a b := by
  have ha := word_append_zeros a (b.length-a.length)
  have hb := word_append_zeros b (a.length-b.length)
  rw [h] at ha
  exact word_trans ha (word_symm hb)
theorem zeq_of_pad_eq (a b : Z0) (hq : a.q=b.q)
    (hl : a.l ++ List.replicate (b.l.length-a.l.length) false =
      b.l ++ List.replicate (a.l.length-b.l.length) false)
    (hr : a.r ++ List.replicate (b.r.length-a.r.length) false =
      b.r ++ List.replicate (a.r.length-b.r.length) false) :
    ZEq a b :=
  ⟨hq, word_of_pad_eq a.l b.l hl, word_of_pad_eq a.r b.r hr⟩
#print axioms zeq_of_pad_eq
end BB6.Agent50F344Finite
