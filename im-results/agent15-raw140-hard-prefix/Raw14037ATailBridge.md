# Raw37 A-tail to D-phase bridge

## Parametric replacement of both concrete replays

The primitive three-bit block model uses nearest-first words on both sides. Write
`G(v,X,R) = DR(62 6^v 7 X,R)`.

`Raw14037ATailAffine.t11511_affine` proves, for all natural v,w and all left frames X,

    G(v,3^(w+5) X,11511) -> G(v+10,3^w X,31)
    exact primitive cost = 110v+979.

The proof decomposes into five stages consuming one 3 block each:
`11511 -> 1511 -> 511 -> 42 -> 5221 -> 31`.
Increases in v are respectively 2,2,3,0,3.
The costs at the current v are 22v+91, 22v+91, 22v+168, 22v+69, 22v+120.
The reusable `bankReturn` sweeps the six-bank, then uses the existing SixBank seed and loopMany. No symbolic input is evaluated by replay.
At v=15,w=65 this is the previous 2,629-step exceptional A-tail transition.

`Raw14037TwoBank` proves the following exact parity split for every natural n and arbitrary right frame Y:

    BL([],2^(2n+2) Y) -> DL(5^(4n+2),2 Y)
    cost = 36n²+48n+21

    BL([],2^(2n+1) Y) -> DR(6^(4n+1) 4,Y)
    cost = 36n²+24n+8

The earlier proposed single formula for all m was only supported at positive even m. The odd case instead has a different exact earlier endpoint. This is not a claim that the even-type endpoint is never reached later for odd m. The even branch follows from the seed BL([],22Y) -> DL(55,2Y) in 21 steps and the cycle DL(5^k,222Y) -> DL(5^(k+4),2Y) in 18k+48 steps. The odd branch uses oddFinal DL(5^k,22Y) -> DR(6^(k+3)4,Y) in 12k+23 steps. The n=46 instance gives the required 94-to-186 bank transition in 78,405 primitive steps.

## Acceptance evidence

* TwoBank: local Lean 4.36.0-rc2 successfully compiled the exact original repository dependencies BlockMacro (blob df5013ac7c8d19c278442106631841f018865e53) and Raw140OrbitCore (blob 273733067279e196bf4a043e279a794987bbc9a7), then TwoBank (blob 7b9b759129e3ddbc7993259f9ed82b6bdd7bbdae). All six printed theorem axiom reports are [propext, Quot.sound].
* ATailAffine: local Lean compiled the same primitive sources and the unchanged seed, loopOne, loopMany, turn1 and inner theorem bodies from Raw14037SixBank, with unrelated imports/lemmas removed for local preflight. The new source blob b2ebb89b0c19319a675077ca80f034da9e6add6d reports only [propext, Quot.sound] for bankReturn and t11511_affine. Full source closure via CI is still required for the repository import.
* ATailBridge: now composes those general proofs with Raw14037Counter.iterate and deplete, avoiding both fixed framed certificates. The exact endpoint remains H(0,11,c32,5^186). Full source acceptance pending.

## Remaining tasks

The parametric route into the C-tail counter now replaces the concrete 943-exit A-tail certificate. The downstream 65-iteration C-counter and D-phase entry need source-closure acceptance, then the complete return and section invariant must be proved. Two other A-tail conversions (152 and 1121) were observed to reach C-tail 31 after consuming eight 3s and increasing v by 13; their affine costs 176v+1809 and 176v+1799 are empirical, not yet proved. None of these local bridge results establishes infinite execution or reduces the globally accepted residual count.
