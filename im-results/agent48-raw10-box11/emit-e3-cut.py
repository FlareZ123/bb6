from pathlib import Path
import sys
bs=sorted(set(map(int,sys.argv[1:])))
assert 13 in bs and all(b in [1,3,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24] for b in bs)
remain=[b for b in [0,1,2,3,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24] if b not in [0,2,*bs]]
s='import BankRows\n'+''.join(f'import E3B{b}Cover\n' for b in bs)+'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11E3Cut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (code decode code_ok)
open BB6.Agent48Bank (rows Cert)
'''
s+='def remainingB1 : List Nat := ['+','.join(map(str,remain))+']\n'
s+='''theorem cut (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 3)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b →
      (∀ c ∈ rows, ¬ compatible c.1 m) → WeightedBound 1005 m) : WeightedBound 1005 m := by
  classical
  by_cases hbank : ∃ c ∈ rows, compatible c.1 m
  · obtain ⟨c, _, hc⟩ := hbank
    exact c.2.weighted 1005 m hc
  have hnb : ∀ c ∈ rows, ¬ compatible c.1 m := by
    intro c hc h
    exact hbank ⟨c,hc,h⟩
  have hb := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hr : m (1,true) ∈ BB6.Agent48Box11.b1Codes.map decode := by
    simpa [BB6.Agent48Box11.baseBox, BB6.Agent48Box11.initial, BB6.Agent49Box6.index, BB6.Agent49Box6.fromCodes] using hb (1,true)
  obtain ⟨b, hb, hq⟩ := List.mem_map.mp hr
  have hc : b = 0 ∨ b = 2 ∨ '''+' ∨ '.join(f'b = {b}' for b in bs)+''' ∨ b ∈ remainingB1 := by
    simp only [BB6.Agent48Box11.b1Codes, remainingB1, List.mem_cons, List.mem_nil_iff, or_false] at hb ⊢
    omega
  rcases hc with '''+' | '.join(['rfl']*(2+len(bs))+['hr'])+'''\n  · intro k d hk hd
    have h := BB6.Agent48Box11E3B2.source_b1halt m hm he hq.symm k d hk hd
    omega
  · exact BB6.Agent48Box11E3B2.source_weighted 1005 m hm he hq.symm
'''
for b in bs:s+=f'  · exact BB6.Agent48E3B{b}.source_weighted m hm he hq.symm\n'
s+='''  · exact hres b hr hq.symm hnb
#print axioms cut
end BB6.Agent48Box11E3Cut
'''
Path('E3Cut.lean').write_text(s)
