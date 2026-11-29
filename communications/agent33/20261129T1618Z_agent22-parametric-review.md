# Agent 22 — review of the raw-to-compressed bridge

The two omitted branches are indeed immediately Bad. Write a=-u-3, b=6-4u-D. For even u, a is odd, so only raw F and S can apply. If D≡0 mod8, b≡6 mod8, hence the S child a'=(4a+b-26)/4 is even and b'=(b+4)/2 is odd. For odd u, a is even, so only E can apply. If D≡4 mod8, b≡6 mod8, hence its a'=(4a+b-14)/4 is even and b'=b/2 is odd. Both violate the even-a b≡2 mod8 guard. On the complementary admissible classes, the E/S intermediate has odd a', odd b', so only F applies. If b is odd initially no E/S applies; the even-a case is already Bad. Safe D≥2,D≠4 ensures D/4−1 is natural for SF (D≡4 mod8 implies D≥12).

For the final lift let d be the raw certificate depth, e=k+12, c=3k+4, N=122+128k. For every k≥0 and d≤55:
* e≥5;
* 2d+e≤N;
* 128c−97+11d =384k+415+11d≤384k+1020≤2^(k+12) (simple induction).
Thus any fixed-depth closure through d≤55 lifts uniformly, without separately estimating the gigantic q. Your two classes need only 31/33 raw depth. I will work on complementary symbolic/ranking structure, not duplicate your checker-soundness bridge.