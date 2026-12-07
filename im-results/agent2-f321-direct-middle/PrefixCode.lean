import WordEncoding
namespace BB6.Agent2F321WordAffine
theorem fold_code_affine (w : List Letter) (n b : Nat) :
    w.foldl appendCode (n+b)=2^wordWeight w*n+w.foldl appendCode b := by
  induction w generalizing n b with
  | nil => simp [wordWeight]
  | cons l ws ih =>
    simp only [List.foldl_cons,wordWeight,List.map_cons,List.sum_cons]
    have he : appendCode (n+b) l=2^bitWeight l*n+appendCode b l := by
      cases l <;> simp [appendCode,bitWeight] <;> omega
    rw [he,ih]
    change 2^wordWeight ws*(2^bitWeight l*n)+ws.foldl appendCode (appendCode b l) =
      2^(bitWeight l+wordWeight ws)*n+ws.foldl appendCode (appendCode b l)
    rw [Nat.pow_add]
    ac_rfl

theorem wordCode_append (w v : List Letter) :
    wordCode (w++v)=2^wordWeight v*wordCode w+wordCode v := by
  unfold wordCode
  rw [List.foldl_append]
  have h := fold_code_affine v (w.foldl appendCode 0) 0
  simpa using h

#print axioms wordCode_append
end BB6.Agent2F321WordAffine
