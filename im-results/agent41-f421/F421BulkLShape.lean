import F421BulkCollapse
namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard F421BulkProfile
open F421DrainPlan (Row)
theorem collapseFinishShape (ks : List PC) (t M : Nat) (hm : 4≤M) (he : M%2=0) :
    F421StrictCarryPlan.finish (4*M-9) (collapseRows ks t M) =
    [⟨32*M+8,38*M-5,false⟩,⟨16*M+4,65*M-5,false⟩,⟨1,t+3*M+M/2-1,false⟩]++
    F421StrictCarryPlan.finish (M/2-2) (MergedDrain.rows true (dec ks).reverse) := by
  have h1 : 4*M-9-(4*M-9+1)/2=2*M-5 := by omega
  have h2 : 2*M-5-(2*M-5+1)/2=M-3 := by omega
  have h3 : M-3-(M-3+1)/2=M/2-2 := by omega
  simp only [collapseRows,List.cons_append,List.nil_append,F421StrictCarryPlan.finish,F421StrictCarryPlan.borrows,F421StrictCarryPlan.hits,F421StrictCarryPlan.update,F421DrainPlan.bit,ite_true,h1,h2,h3]
  have hA : 36*M-1-(4*M-9)=32*M+8 := by omega
  have hB : 36*M-1+(4*M-9+1)/2=38*M-5 := by omega
  have hC : 18*M-1-(2*M-5)=16*M+4 := by omega
  have hD : 64*M-3+(2*M-5+1)/2=65*M-5 := by omega
  have hE : M-2-(M-3)=1 := by omega
  have hF : t+3*M+(M-3+1)/2=t+3*M+M/2-1 := by omega
  simp only [hA,hB,hC,hD,hE,hF,show ¬(4*M-9+1)%2=1 by omega,show ¬(2*M-5+1)%2=1 by omega,show ¬(M-3+1)%2=1 by omega,decide_false]
#print axioms collapseFinishShape
end BB6Coverage.Agent41F421.EpochWords
