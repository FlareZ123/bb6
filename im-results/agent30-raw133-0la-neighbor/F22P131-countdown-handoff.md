# F22 P131: exact countdown law, remaining sweep conjecture

Local Lean 4.36.0-rc2 accepted F22P131Countdown.lean: decrement depends only
on propext and Quot.sound. It is an arbitrary-tail law, not a sampled trace.
For A head at inclusive right 101R, left nearest-first Z^n O L with
Z=001001 and O=001011, after 12n+10 steps the left is O^n Z L and right
001R. Thus a positive little-endian binary word decrements, with cost
12 times trailing-zero count plus 10. Pop each Z in six steps, pop P=001
from the first O in three steps, turn S=011 into Z in seven steps,
and push n paired-P groups in six steps each.

Sampled full-section recurrence (NOT proved): from blank-left A with
right 101(001)^(2j+1)(0001)^m, for 0<=m<=2^(j+1), the next such section
has j'=j+1 and m'=2^(j+2)-1-m. These bounds would be inductive if the
full recurrence were proved. Checked sample grid k=1,3,5,7,9,11 for
m=0..min(9,2^((k+1)/2)); outside the proposed range additional
marker words occur, so do not generalize unguarded. Use the checked
countdown law to prove the missing right-tail transfer and zero-counter
exit phases. No unconditional Cover claimed.
