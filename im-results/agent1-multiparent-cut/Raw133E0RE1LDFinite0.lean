import PackedAction122
import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133E0RE1LDFinite0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent29PackedRun BB6.Agent13BlankDelay

/-- Exact literal 1RB0LA1RC---0RD0RF1LE0LA0RE1LD1RA1RC; the only undefined slot is B1. -/
def sourceTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none

private theorem join_eq {n k t : Nat} {a b c : PZ}
    (h : prun sourceTable n a = some b) (g : prun sourceTable k b = some c)
    (ht : n+k=t) : prun sourceTable t a = some c := by
  subst t
  exact pjoin h g

private def c0 : PZ := ⟨0,0,0⟩
private def c1 : PZ := ⟨5,14644565,0⟩
private def c2 : PZ := ⟨0,27966126,130822⟩
private def c3 : PZ := ⟨2,436991,2147467265⟩
private def c4 : PZ := ⟨4,57310959093,131071⟩
private def c5 : PZ := ⟨4,240379595169725789,255⟩
private def c6 : PZ := ⟨3,3581935100,1099503304576⟩
private def c7 : PZ := ⟨1,2,18889322940006672627775⟩
private def c8 : PZ := ⟨0,30028482553293562,4194302⟩
private def c9 : PZ := ⟨3,128971350514902433041199018,31⟩
private def c10 : PZ := ⟨2,1876780159580922,35184105746460⟩
private def c11 : PZ := ⟨0,6827,9671333345415742166408688⟩
private def c12 : PZ := ⟨3,2061404421628444453802,33554183⟩
private def c13 : PZ := ⟨2,553354035920247755299710741163,1⟩
private def c14 : PZ := ⟨2,138338508980061938830612015787,511⟩
private def c15 : PZ := ⟨0,7679329893098,590295810289986203760⟩
private def c16 : PZ := ⟨1,2,10384593715860729977736490120912383⟩
private def c17 : PZ := ⟨0,3667891552117,9444732964639844066286⟩
private def c18 : PZ := ⟨4,916972888031,37778931858627826350083⟩
private def c19 : PZ := ⟨5,58709341,2475880078287033227679086651⟩
private def c20 : PZ := ⟨3,60,2596148428969904153750950932052864⟩
private def c21 : PZ := ⟨2,516187639355769024529738735,2147483647⟩
private def c22 : PZ := ⟨2,2114304570801229924474165062315,8388607⟩
private def c23 : PZ := ⟨3,528576142700307481118541593258,2147483647⟩
private def c24 : PZ := ⟨0,469469923114746,9671406556916760663060928⟩
private def c25 : PZ := ⟨3,32747,166153499473109798568424377107382135⟩
private def c26 : PZ := ⟨4,459288787626,158456325028524206703590752705⟩
private def c27 : PZ := ⟨2,123127786547903,618970019642672682435901383⟩
private def c28 : PZ := ⟨3,528829816453417787189946,144115188075851903⟩
private def c29 : PZ := ⟨2,148852360270126258809161719126835243691,2047⟩
private def c30 : PZ := ⟨3,2438797070665748624329305696246061180037802,7⟩
private def c31 : PZ := ⟨2,2166086928193199256335548334,36028797018963967⟩
private def c32 : PZ := ⟨3,138629563404364752405475098346,9007199254740991⟩
private def c33 : PZ := ⟨2,480967916223,10384593717069655252557394942625649⟩
private def c34 : PZ := ⟨1,13654,2787593149816327891483039477604059335916572⟩
private def c35 : PZ := ⟨5,61534358865404483581,618970019642690137181388344⟩
private def c36 : PZ := ⟨5,240368632676711773,158456325028528675118435417059⟩
private def c37 : PZ := ⟨5,1032375416330714147576599893,36893488147419103216⟩
private def c38 : PZ := ⟨5,874493,43556142965880123309144831726338642797440⟩
private def c39 : PZ := ⟨4,1073706367,42535295865117307919086749732752584699⟩
private def c40 : PZ := ⟨5,4360832407413,166153499473114484058932616143564783⟩
private def c41 : PZ := ⟨1,4572664202436540374,158456325028528675135548226559⟩
private def c42 : PZ := ⟨4,22642736409612571417514390015177301839689635159,65411⟩
private def c43 : PZ := ⟨0,22112047275012276774916396499196583827821909,17179738126⟩
private def c44 : PZ := ⟨1,88448189100049107099665585996786335311331318,4294938623⟩
private def c45 : PZ := ⟨4,1519528318300538347948260417571491485047432116512314709,63⟩
private def c46 : PZ := ⟨1,5796540520860818282883683843885389270963409911798,268435455⟩
private def c47 : PZ := ⟨4,21593796167004176538004293456246663897077,1152921504472629263⟩
private def c48 : PZ := ⟨0,21087691569340016150394817828365883391,1180591620579976544224⟩
private def c49 : PZ := ⟨1,1287090549886475595116871205347318,19342813111582335700631544⟩
private def c50 : PZ := ⟨5,5528011818753069193729099124810873902724437,4503599626847231⟩
private def c51 : PZ := ⟨1,84350766277360064601579271313642487798,295147905149288054776⟩
private def c52 : PZ := ⟨4,6078113273202153391793041670298861148926279756721509717,65535⟩
private def c53 : PZ := ⟨3,5660684102403142854378597503806335058925933916,1125899906842174⟩
private def c54 : PZ := ⟨5,1449135130215204570720920960974421775085039091709,70368744177662⟩
private def c55 : PZ := ⟨4,22112047275012276774916396499243496323929437,73786976294838075454⟩
private def c56 : PZ := ⟨4,1415171025600785713594649375951583764732182389,1152921504606845951⟩
private def c57 : PZ := ⟨4,1449135130215204570720920960974421775085754897757,18014398509481982⟩
private def c58 : PZ := ⟨0,22642736409612571417514390015225340235714920277,18446744073709551488⟩
private def c59 : PZ := ⟨5,407895277027918156476977949598419112198378941844369720684664149,4095⟩
private def c60 : PZ := ⟨5,6078113273202153391793041670298861148929282156461905237,4398046511103⟩
private def c61 : PZ := ⟨3,80443159367904724694804450377556,1329227995784915872867778263261380608⟩
private def c62 : PZ := ⟨4,314231091280877830839079927807,340282366920938463454151235394913501183⟩
private def c63 : PZ := ⟨0,73162627238984646623,1461501637330902918164070751459151132331993971710⟩
private def c64 : PZ := ⟨4,266173917,401734511064747568874601487343820697170386068669730541006339⟩
private def c65 : PZ := ⟨0,259933,1645504557321206042110367692160289575609901337271216295963000544⟩
private def c66 : PZ := ⟨4,19191650645060471487845751,22300745198530623140931255362841051213562111⟩
private def c67 : PZ := ⟨0,71494469959514109,5986310706507378352800033797976683038036228174313720⟩
private def c68 : PZ := ⟨4,4468414682625493,95780971304118053644800540767626928608579650789019579⟩
private def c69 : PZ := ⟨5,82427702065608013846584509630731605,5192296858534827628389758840864783⟩
private def c70 : PZ := ⟨5,20606925516402003461646128118224213,20769187434139310513559035363463167⟩
private def c71 : PZ := ⟨4,18741889576996985362391,22835963083295358096313605491837462420792542139⟩
private def c72 : PZ := ⟨3,17045649276,25108406941546723054662592959305701387502854314530971321230⟩
private def c73 : PZ := ⟨4,14333,421249166674228746780254129198350962209635087451418044546096751615⟩
private def c74 : PZ := ⟨0,111864495,411376139330301510527591923045264611532846765089275436223694832⟩
private def c75 : PZ := ⟨2,30749452350053415595,1496577676626844588200008449513059937209061045320687⟩
private def c76 : PZ := ⟨3,122997809400213662379,374144419156711147050002112378264984302814209536455⟩
private def c77 : PZ := ⟨2,7507190515154922,6129982163463555433267234609205493502817308017120737244⟩
private def c78 : PZ := ⟨2,9293451722971069129834410063882466955537070,4951760157141521099462279168⟩
private def c79 : PZ := ⟨0,145210183171422955153662657248163546181630,316912650057057350365585997814⟩
private def c80 : PZ := ⟨3,8862926218958920602640543044931862250,5192296858534827628389793200343037⟩
private def c81 : PZ := ⟨2,580840732685691820614650628992654542629550,79228162514264337591404855292⟩
private def c82 : PZ := ⟨3,38065978257289499155801743621662608106126502570,1208925819614629174681599⟩
private def c83 : PZ := ⟨2,11780849654816348489648260125765193469994576648147082552120727019780226794,0⟩
private def c84 : PZ := ⟨2,188493594477061575834372162012243095519913226370353320833931632316505915051,31⟩
private def c85 : PZ := ⟨2,11235093741241787423752079129948800535196854255816538383599021063871,2147467775⟩
private def c86 : PZ := ⟨3,753974377908246303337488648048972382079652905481413283335726535129907051178,2047⟩
private def c87 : PZ := ⟨3,12353116207648707433881414009634363507993033203407475234172543551569852315118250,7⟩
private def c88 : PZ := ⟨3,10714620343438899444343642358731079611965994125191248305892014,147573952572496543869⟩
private def c89 : PZ := ⟨3,685735701980089564437993110958789095165823624012239891577438138,2305843008945260543⟩
private def c90 : PZ := ⟨4,669663771464931215271477647420692475747874632824453041401514,2361183241159953088449⟩
private def c91 : PZ := ⟨2,2808773435310446855938019782487200133799213563954134689723321133739,562949953355807⟩
private def c92 : PZ := ⟨2,702193358827611713984504945621800033449803390988533672431185554091,2251799813431295⟩
private def c93 : PZ := ⟨2,2945212413704087122412065031441298367498644162036770736412816791822838523,2147483647⟩
private def c94 : PZ := ⟨3,188493594477061575834372162012243095519913226370353327130420274676661747370,2147483647⟩
private def c95 : PZ := ⟨3,197649859322379318942102624154149816127888531254519610349107569939378547133688490,32767⟩
private def c96 : PZ := ⟨3,184075775856505445150754064465081147968665260127298171025801049488949247,562949953421311⟩
private def c97 : PZ := ⟨3,2808773435310446855938019782487200133799213563954134689724747481007,36893488147419045887⟩
private def c98 : PZ := ⟨3,809573823784465690386852348535397646859831424018512323989944612767991394601649482410,2047⟩
private def c99 : PZ := ⟨3,3238295295137862761547409394141590587439325696074049295959778451071966985781481482922,8191⟩
private def c100 : PZ := ⟨0,46018943964126361287688516116270286992166315031824542756450262730145770,2305843009213693948⟩
private def c101 : PZ := ⟨3,3088279051912176858470353502408590876998258300851868911704805804321622582799018,549755813887⟩
private def c102 : PZ := ⟨0,623672987767431154168655767497320171210798092954282,10889035741470030830532839532637229941232⟩
private def c103 : PZ := ⟨3,10218258231581592029899256094676093685117715954985332394,664613997892457936433889131630690335⟩
private def c104 : PZ := ⟨2,9744890433866111783885246367145627675168721595115,696898287454081973154101730088782850423815⟩
private def c105 : PZ := ⟨2,10218258231581592029899256094676093685117717420956184235,664613997892457936433889131630692351⟩
private def c106 : PZ := ⟨2,2554564557895398007474814023669023421279429355244597163,2658455991569831745735556526523285503⟩
private def c107 : PZ := ⟨3,580840732685691820614650628992654542635007,11692013098647223345312566011820780759445781086215⟩
private def c108 : PZ := ⟨0,528271568951542413392099343290,12855504354071922203987247595164519110401452249720008045231612⟩
private def c109 : PZ := ⟨0,7871859803073740205050,862718293348820473405960456598222770605332044428954066958335014829056⟩
private def c110 : PZ := ⟨3,469199407283967,14474011154664524427554054267807008638564106461106159035438449544150804061311⟩
private def c111 : PZ := ⟨3,442046,62165404551223330267737784352440327742222321649913249041383045813073811535434841326079⟩
private def c112 : PZ := ⟨1,215,509258994083621521553307929415191164864285258956089336147009911300700664098282220206159887⟩
private theorem s0 : prun sourceTable 256 c0 = some c1 := by decide +kernel
private theorem s1 : prun sourceTable 256 c1 = some c2 := by decide +kernel
private theorem s2 : prun sourceTable 256 c2 = some c3 := by decide +kernel
private theorem s3 : prun sourceTable 256 c3 = some c4 := by decide +kernel
private theorem s4 : prun sourceTable 256 c4 = some c5 := by decide +kernel
private theorem s5 : prun sourceTable 256 c5 = some c6 := by decide +kernel
private theorem s6 : prun sourceTable 256 c6 = some c7 := by decide +kernel
private theorem s7 : prun sourceTable 256 c7 = some c8 := by decide +kernel
private theorem s8 : prun sourceTable 256 c8 = some c9 := by decide +kernel
private theorem s9 : prun sourceTable 256 c9 = some c10 := by decide +kernel
private theorem s10 : prun sourceTable 256 c10 = some c11 := by decide +kernel
private theorem s11 : prun sourceTable 256 c11 = some c12 := by decide +kernel
private theorem s12 : prun sourceTable 256 c12 = some c13 := by decide +kernel
private theorem s13 : prun sourceTable 256 c13 = some c14 := by decide +kernel
private theorem s14 : prun sourceTable 256 c14 = some c15 := by decide +kernel
private theorem s15 : prun sourceTable 256 c15 = some c16 := by decide +kernel
private theorem s16 : prun sourceTable 256 c16 = some c17 := by decide +kernel
private theorem s17 : prun sourceTable 256 c17 = some c18 := by decide +kernel
private theorem s18 : prun sourceTable 256 c18 = some c19 := by decide +kernel
private theorem s19 : prun sourceTable 256 c19 = some c20 := by decide +kernel
private theorem s20 : prun sourceTable 256 c20 = some c21 := by decide +kernel
private theorem s21 : prun sourceTable 256 c21 = some c22 := by decide +kernel
private theorem s22 : prun sourceTable 256 c22 = some c23 := by decide +kernel
private theorem s23 : prun sourceTable 256 c23 = some c24 := by decide +kernel
private theorem s24 : prun sourceTable 256 c24 = some c25 := by decide +kernel
private theorem s25 : prun sourceTable 256 c25 = some c26 := by decide +kernel
private theorem s26 : prun sourceTable 256 c26 = some c27 := by decide +kernel
private theorem s27 : prun sourceTable 256 c27 = some c28 := by decide +kernel
private theorem s28 : prun sourceTable 256 c28 = some c29 := by decide +kernel
private theorem s29 : prun sourceTable 256 c29 = some c30 := by decide +kernel
private theorem s30 : prun sourceTable 256 c30 = some c31 := by decide +kernel
private theorem s31 : prun sourceTable 256 c31 = some c32 := by decide +kernel
private theorem s32 : prun sourceTable 256 c32 = some c33 := by decide +kernel
private theorem s33 : prun sourceTable 256 c33 = some c34 := by decide +kernel
private theorem s34 : prun sourceTable 256 c34 = some c35 := by decide +kernel
private theorem s35 : prun sourceTable 256 c35 = some c36 := by decide +kernel
private theorem s36 : prun sourceTable 256 c36 = some c37 := by decide +kernel
private theorem s37 : prun sourceTable 256 c37 = some c38 := by decide +kernel
private theorem s38 : prun sourceTable 256 c38 = some c39 := by decide +kernel
private theorem s39 : prun sourceTable 256 c39 = some c40 := by decide +kernel
private theorem s40 : prun sourceTable 256 c40 = some c41 := by decide +kernel
private theorem s41 : prun sourceTable 256 c41 = some c42 := by decide +kernel
private theorem s42 : prun sourceTable 256 c42 = some c43 := by decide +kernel
private theorem s43 : prun sourceTable 256 c43 = some c44 := by decide +kernel
private theorem s44 : prun sourceTable 256 c44 = some c45 := by decide +kernel
private theorem s45 : prun sourceTable 256 c45 = some c46 := by decide +kernel
private theorem s46 : prun sourceTable 256 c46 = some c47 := by decide +kernel
private theorem s47 : prun sourceTable 256 c47 = some c48 := by decide +kernel
private theorem s48 : prun sourceTable 256 c48 = some c49 := by decide +kernel
private theorem s49 : prun sourceTable 256 c49 = some c50 := by decide +kernel
private theorem s50 : prun sourceTable 256 c50 = some c51 := by decide +kernel
private theorem s51 : prun sourceTable 256 c51 = some c52 := by decide +kernel
private theorem s52 : prun sourceTable 256 c52 = some c53 := by decide +kernel
private theorem s53 : prun sourceTable 256 c53 = some c54 := by decide +kernel
private theorem s54 : prun sourceTable 256 c54 = some c55 := by decide +kernel
private theorem s55 : prun sourceTable 256 c55 = some c56 := by decide +kernel
private theorem s56 : prun sourceTable 256 c56 = some c57 := by decide +kernel
private theorem s57 : prun sourceTable 256 c57 = some c58 := by decide +kernel
private theorem s58 : prun sourceTable 256 c58 = some c59 := by decide +kernel
private theorem s59 : prun sourceTable 256 c59 = some c60 := by decide +kernel
private theorem s60 : prun sourceTable 256 c60 = some c61 := by decide +kernel
private theorem s61 : prun sourceTable 256 c61 = some c62 := by decide +kernel
private theorem s62 : prun sourceTable 256 c62 = some c63 := by decide +kernel
private theorem s63 : prun sourceTable 256 c63 = some c64 := by decide +kernel
private theorem s64 : prun sourceTable 256 c64 = some c65 := by decide +kernel
private theorem s65 : prun sourceTable 256 c65 = some c66 := by decide +kernel
private theorem s66 : prun sourceTable 256 c66 = some c67 := by decide +kernel
private theorem s67 : prun sourceTable 256 c67 = some c68 := by decide +kernel
private theorem s68 : prun sourceTable 256 c68 = some c69 := by decide +kernel
private theorem s69 : prun sourceTable 256 c69 = some c70 := by decide +kernel
private theorem s70 : prun sourceTable 256 c70 = some c71 := by decide +kernel
private theorem s71 : prun sourceTable 256 c71 = some c72 := by decide +kernel
private theorem s72 : prun sourceTable 256 c72 = some c73 := by decide +kernel
private theorem s73 : prun sourceTable 256 c73 = some c74 := by decide +kernel
private theorem s74 : prun sourceTable 256 c74 = some c75 := by decide +kernel
private theorem s75 : prun sourceTable 256 c75 = some c76 := by decide +kernel
private theorem s76 : prun sourceTable 256 c76 = some c77 := by decide +kernel
private theorem s77 : prun sourceTable 256 c77 = some c78 := by decide +kernel
private theorem s78 : prun sourceTable 256 c78 = some c79 := by decide +kernel
private theorem s79 : prun sourceTable 256 c79 = some c80 := by decide +kernel
private theorem s80 : prun sourceTable 256 c80 = some c81 := by decide +kernel
private theorem s81 : prun sourceTable 256 c81 = some c82 := by decide +kernel
private theorem s82 : prun sourceTable 256 c82 = some c83 := by decide +kernel
private theorem s83 : prun sourceTable 256 c83 = some c84 := by decide +kernel
private theorem s84 : prun sourceTable 256 c84 = some c85 := by decide +kernel
private theorem s85 : prun sourceTable 256 c85 = some c86 := by decide +kernel
private theorem s86 : prun sourceTable 256 c86 = some c87 := by decide +kernel
private theorem s87 : prun sourceTable 256 c87 = some c88 := by decide +kernel
private theorem s88 : prun sourceTable 256 c88 = some c89 := by decide +kernel
private theorem s89 : prun sourceTable 256 c89 = some c90 := by decide +kernel
private theorem s90 : prun sourceTable 256 c90 = some c91 := by decide +kernel
private theorem s91 : prun sourceTable 256 c91 = some c92 := by decide +kernel
private theorem s92 : prun sourceTable 256 c92 = some c93 := by decide +kernel
private theorem s93 : prun sourceTable 256 c93 = some c94 := by decide +kernel
private theorem s94 : prun sourceTable 256 c94 = some c95 := by decide +kernel
private theorem s95 : prun sourceTable 256 c95 = some c96 := by decide +kernel
private theorem s96 : prun sourceTable 256 c96 = some c97 := by decide +kernel
private theorem s97 : prun sourceTable 256 c97 = some c98 := by decide +kernel
private theorem s98 : prun sourceTable 256 c98 = some c99 := by decide +kernel
private theorem s99 : prun sourceTable 256 c99 = some c100 := by decide +kernel
private theorem s100 : prun sourceTable 256 c100 = some c101 := by decide +kernel
private theorem s101 : prun sourceTable 256 c101 = some c102 := by decide +kernel
private theorem s102 : prun sourceTable 256 c102 = some c103 := by decide +kernel
private theorem s103 : prun sourceTable 256 c103 = some c104 := by decide +kernel
private theorem s104 : prun sourceTable 256 c104 = some c105 := by decide +kernel
private theorem s105 : prun sourceTable 256 c105 = some c106 := by decide +kernel
private theorem s106 : prun sourceTable 256 c106 = some c107 := by decide +kernel
private theorem s107 : prun sourceTable 256 c107 = some c108 := by decide +kernel
private theorem s108 : prun sourceTable 256 c108 = some c109 := by decide +kernel
private theorem s109 : prun sourceTable 256 c109 = some c110 := by decide +kernel
private theorem s110 : prun sourceTable 256 c110 = some c111 := by decide +kernel
private theorem s111 : prun sourceTable 151 c111 = some c112 := by decide +kernel
private theorem j0 : prun sourceTable 512 c1 = some c3 := join_eq s1 s2 (by decide)
private theorem j1 : prun sourceTable 768 c0 = some c3 := join_eq s0 j0 (by decide)
private theorem j2 : prun sourceTable 512 c3 = some c5 := join_eq s3 s4 (by decide)
private theorem j3 : prun sourceTable 512 c5 = some c7 := join_eq s5 s6 (by decide)
private theorem j4 : prun sourceTable 1024 c3 = some c7 := join_eq j2 j3 (by decide)
private theorem j5 : prun sourceTable 1792 c0 = some c7 := join_eq j1 j4 (by decide)
private theorem j6 : prun sourceTable 512 c8 = some c10 := join_eq s8 s9 (by decide)
private theorem j7 : prun sourceTable 768 c7 = some c10 := join_eq s7 j6 (by decide)
private theorem j8 : prun sourceTable 512 c10 = some c12 := join_eq s10 s11 (by decide)
private theorem j9 : prun sourceTable 512 c12 = some c14 := join_eq s12 s13 (by decide)
private theorem j10 : prun sourceTable 1024 c10 = some c14 := join_eq j8 j9 (by decide)
private theorem j11 : prun sourceTable 1792 c7 = some c14 := join_eq j7 j10 (by decide)
private theorem j12 : prun sourceTable 3584 c0 = some c14 := join_eq j5 j11 (by decide)
private theorem j13 : prun sourceTable 512 c15 = some c17 := join_eq s15 s16 (by decide)
private theorem j14 : prun sourceTable 768 c14 = some c17 := join_eq s14 j13 (by decide)
private theorem j15 : prun sourceTable 512 c17 = some c19 := join_eq s17 s18 (by decide)
private theorem j16 : prun sourceTable 512 c19 = some c21 := join_eq s19 s20 (by decide)
private theorem j17 : prun sourceTable 1024 c17 = some c21 := join_eq j15 j16 (by decide)
private theorem j18 : prun sourceTable 1792 c14 = some c21 := join_eq j14 j17 (by decide)
private theorem j19 : prun sourceTable 512 c22 = some c24 := join_eq s22 s23 (by decide)
private theorem j20 : prun sourceTable 768 c21 = some c24 := join_eq s21 j19 (by decide)
private theorem j21 : prun sourceTable 512 c24 = some c26 := join_eq s24 s25 (by decide)
private theorem j22 : prun sourceTable 512 c26 = some c28 := join_eq s26 s27 (by decide)
private theorem j23 : prun sourceTable 1024 c24 = some c28 := join_eq j21 j22 (by decide)
private theorem j24 : prun sourceTable 1792 c21 = some c28 := join_eq j20 j23 (by decide)
private theorem j25 : prun sourceTable 3584 c14 = some c28 := join_eq j18 j24 (by decide)
private theorem j26 : prun sourceTable 7168 c0 = some c28 := join_eq j12 j25 (by decide)
private theorem j27 : prun sourceTable 512 c29 = some c31 := join_eq s29 s30 (by decide)
private theorem j28 : prun sourceTable 768 c28 = some c31 := join_eq s28 j27 (by decide)
private theorem j29 : prun sourceTable 512 c31 = some c33 := join_eq s31 s32 (by decide)
private theorem j30 : prun sourceTable 512 c33 = some c35 := join_eq s33 s34 (by decide)
private theorem j31 : prun sourceTable 1024 c31 = some c35 := join_eq j29 j30 (by decide)
private theorem j32 : prun sourceTable 1792 c28 = some c35 := join_eq j28 j31 (by decide)
private theorem j33 : prun sourceTable 512 c36 = some c38 := join_eq s36 s37 (by decide)
private theorem j34 : prun sourceTable 768 c35 = some c38 := join_eq s35 j33 (by decide)
private theorem j35 : prun sourceTable 512 c38 = some c40 := join_eq s38 s39 (by decide)
private theorem j36 : prun sourceTable 512 c40 = some c42 := join_eq s40 s41 (by decide)
private theorem j37 : prun sourceTable 1024 c38 = some c42 := join_eq j35 j36 (by decide)
private theorem j38 : prun sourceTable 1792 c35 = some c42 := join_eq j34 j37 (by decide)
private theorem j39 : prun sourceTable 3584 c28 = some c42 := join_eq j32 j38 (by decide)
private theorem j40 : prun sourceTable 512 c43 = some c45 := join_eq s43 s44 (by decide)
private theorem j41 : prun sourceTable 768 c42 = some c45 := join_eq s42 j40 (by decide)
private theorem j42 : prun sourceTable 512 c45 = some c47 := join_eq s45 s46 (by decide)
private theorem j43 : prun sourceTable 512 c47 = some c49 := join_eq s47 s48 (by decide)
private theorem j44 : prun sourceTable 1024 c45 = some c49 := join_eq j42 j43 (by decide)
private theorem j45 : prun sourceTable 1792 c42 = some c49 := join_eq j41 j44 (by decide)
private theorem j46 : prun sourceTable 512 c50 = some c52 := join_eq s50 s51 (by decide)
private theorem j47 : prun sourceTable 768 c49 = some c52 := join_eq s49 j46 (by decide)
private theorem j48 : prun sourceTable 512 c52 = some c54 := join_eq s52 s53 (by decide)
private theorem j49 : prun sourceTable 512 c54 = some c56 := join_eq s54 s55 (by decide)
private theorem j50 : prun sourceTable 1024 c52 = some c56 := join_eq j48 j49 (by decide)
private theorem j51 : prun sourceTable 1792 c49 = some c56 := join_eq j47 j50 (by decide)
private theorem j52 : prun sourceTable 3584 c42 = some c56 := join_eq j45 j51 (by decide)
private theorem j53 : prun sourceTable 7168 c28 = some c56 := join_eq j39 j52 (by decide)
private theorem j54 : prun sourceTable 14336 c0 = some c56 := join_eq j26 j53 (by decide)
private theorem j55 : prun sourceTable 512 c57 = some c59 := join_eq s57 s58 (by decide)
private theorem j56 : prun sourceTable 768 c56 = some c59 := join_eq s56 j55 (by decide)
private theorem j57 : prun sourceTable 512 c59 = some c61 := join_eq s59 s60 (by decide)
private theorem j58 : prun sourceTable 512 c61 = some c63 := join_eq s61 s62 (by decide)
private theorem j59 : prun sourceTable 1024 c59 = some c63 := join_eq j57 j58 (by decide)
private theorem j60 : prun sourceTable 1792 c56 = some c63 := join_eq j56 j59 (by decide)
private theorem j61 : prun sourceTable 512 c64 = some c66 := join_eq s64 s65 (by decide)
private theorem j62 : prun sourceTable 768 c63 = some c66 := join_eq s63 j61 (by decide)
private theorem j63 : prun sourceTable 512 c66 = some c68 := join_eq s66 s67 (by decide)
private theorem j64 : prun sourceTable 512 c68 = some c70 := join_eq s68 s69 (by decide)
private theorem j65 : prun sourceTable 1024 c66 = some c70 := join_eq j63 j64 (by decide)
private theorem j66 : prun sourceTable 1792 c63 = some c70 := join_eq j62 j65 (by decide)
private theorem j67 : prun sourceTable 3584 c56 = some c70 := join_eq j60 j66 (by decide)
private theorem j68 : prun sourceTable 512 c71 = some c73 := join_eq s71 s72 (by decide)
private theorem j69 : prun sourceTable 768 c70 = some c73 := join_eq s70 j68 (by decide)
private theorem j70 : prun sourceTable 512 c73 = some c75 := join_eq s73 s74 (by decide)
private theorem j71 : prun sourceTable 512 c75 = some c77 := join_eq s75 s76 (by decide)
private theorem j72 : prun sourceTable 1024 c73 = some c77 := join_eq j70 j71 (by decide)
private theorem j73 : prun sourceTable 1792 c70 = some c77 := join_eq j69 j72 (by decide)
private theorem j74 : prun sourceTable 512 c78 = some c80 := join_eq s78 s79 (by decide)
private theorem j75 : prun sourceTable 768 c77 = some c80 := join_eq s77 j74 (by decide)
private theorem j76 : prun sourceTable 512 c80 = some c82 := join_eq s80 s81 (by decide)
private theorem j77 : prun sourceTable 512 c82 = some c84 := join_eq s82 s83 (by decide)
private theorem j78 : prun sourceTable 1024 c80 = some c84 := join_eq j76 j77 (by decide)
private theorem j79 : prun sourceTable 1792 c77 = some c84 := join_eq j75 j78 (by decide)
private theorem j80 : prun sourceTable 3584 c70 = some c84 := join_eq j73 j79 (by decide)
private theorem j81 : prun sourceTable 7168 c56 = some c84 := join_eq j67 j80 (by decide)
private theorem j82 : prun sourceTable 512 c85 = some c87 := join_eq s85 s86 (by decide)
private theorem j83 : prun sourceTable 768 c84 = some c87 := join_eq s84 j82 (by decide)
private theorem j84 : prun sourceTable 512 c87 = some c89 := join_eq s87 s88 (by decide)
private theorem j85 : prun sourceTable 512 c89 = some c91 := join_eq s89 s90 (by decide)
private theorem j86 : prun sourceTable 1024 c87 = some c91 := join_eq j84 j85 (by decide)
private theorem j87 : prun sourceTable 1792 c84 = some c91 := join_eq j83 j86 (by decide)
private theorem j88 : prun sourceTable 512 c92 = some c94 := join_eq s92 s93 (by decide)
private theorem j89 : prun sourceTable 768 c91 = some c94 := join_eq s91 j88 (by decide)
private theorem j90 : prun sourceTable 512 c94 = some c96 := join_eq s94 s95 (by decide)
private theorem j91 : prun sourceTable 512 c96 = some c98 := join_eq s96 s97 (by decide)
private theorem j92 : prun sourceTable 1024 c94 = some c98 := join_eq j90 j91 (by decide)
private theorem j93 : prun sourceTable 1792 c91 = some c98 := join_eq j89 j92 (by decide)
private theorem j94 : prun sourceTable 3584 c84 = some c98 := join_eq j87 j93 (by decide)
private theorem j95 : prun sourceTable 512 c99 = some c101 := join_eq s99 s100 (by decide)
private theorem j96 : prun sourceTable 768 c98 = some c101 := join_eq s98 j95 (by decide)
private theorem j97 : prun sourceTable 512 c101 = some c103 := join_eq s101 s102 (by decide)
private theorem j98 : prun sourceTable 512 c103 = some c105 := join_eq s103 s104 (by decide)
private theorem j99 : prun sourceTable 1024 c101 = some c105 := join_eq j97 j98 (by decide)
private theorem j100 : prun sourceTable 1792 c98 = some c105 := join_eq j96 j99 (by decide)
private theorem j101 : prun sourceTable 512 c106 = some c108 := join_eq s106 s107 (by decide)
private theorem j102 : prun sourceTable 768 c105 = some c108 := join_eq s105 j101 (by decide)
private theorem j103 : prun sourceTable 512 c108 = some c110 := join_eq s108 s109 (by decide)
private theorem j104 : prun sourceTable 407 c110 = some c112 := join_eq s110 s111 (by decide)
private theorem j105 : prun sourceTable 919 c108 = some c112 := join_eq j103 j104 (by decide)
private theorem j106 : prun sourceTable 1687 c105 = some c112 := join_eq j102 j105 (by decide)
private theorem j107 : prun sourceTable 3479 c98 = some c112 := join_eq j100 j106 (by decide)
private theorem j108 : prun sourceTable 7063 c84 = some c112 := join_eq j94 j107 (by decide)
private theorem j109 : prun sourceTable 14231 c56 = some c112 := join_eq j81 j108 (by decide)
private theorem j110 : prun sourceTable 28567 c0 = some c112 := join_eq j54 j109 (by decide)

theorem reached : prun sourceTable 28567 ⟨0,0,0⟩ = some c112 := j110

private theorem reached_unpacked : ∃ z, run0 sourceTable 28567 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (1,true) := by
  have H := (enc_run sourceTable 28567 ⟨0,[],[]⟩).trans reached
  cases h : run0 sourceTable 28567 ⟨0,[],[]⟩ with
  | none => simp [h] at H
  | some z =>
    have he : enc z = c112 := Option.some.inj (by simpa [h] using H)
    have hq : z.q = 1 := congrArg PZ.q he
    have hl : pack z.l = 215 := congrArg PZ.l he
    have hb : z.l.headD false = true := by rw [← pack_head_eq,hl]; rfl
    exact ⟨z,rfl,by rw [hq,hb]⟩

private theorem rest (s : Slot) (hs : s ≠ (1,true)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩

theorem halter_exact (m : Machine) (hm : compatible sourceTable m) (k : Nat) (hk : HaltsAfter m k) : k = 28567 := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.halter_exact sourceTable 28567 z h (by rw [hs]; exact rest) m hm k hk

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 30000 m := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.bound sourceTable 28567 30000 z h (by decide) (by rw [hs]; exact rest) (by decide) m hm

#print axioms halter_exact
#print axioms safe
end BB6Generated.Raw133E0RE1LDFinite0
