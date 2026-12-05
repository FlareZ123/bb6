import PairedGapLocalPacked
import PairedGapShortObstruction
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace BB6.Agent43.PairedGapSweep
open Q

private def badSuffix : List Bool := xs 2 ++ (false :: (xs 7 ++ (true :: xs 142)))

private def c0 : LocalPacked := ⟨D,64504862517933,false,1⟩
private def c1 : LocalPacked := ⟨B,13,false,8184541447930065578⟩
private def c2 : LocalPacked := ⟨C,13658,false,8184529994665776469⟩
private def c3 : LocalPacked := ⟨A,246196779674326357,true,29780650⟩
private def c4 : LocalPacked := ⟨A,55924053,true,33587677886543070598490⟩
private def c5 : LocalPacked := ⟨A,229064922453,true,33587677886543070612650⟩
private def c6 : LocalPacked := ⟨A,853,true,2308127649140558960947852135279274⟩
private def c7 : LocalPacked := ⟨A,3579139413,true,35219232927559411570354509132⟩
private def c8 : LocalPacked := ⟨B,3495253,false,577031912285926609163857788491058⟩
private def c9 : LocalPacked := ⟨C,15372287094595168938,false,8396919471819019605333⟩
private def c10 : LocalPacked := ⟨C,66023493947841523299394431658,true,31280962622805⟩
private def c11 : LocalPacked := ⟨C,1007444331926882215439018,true,32800466319573341525⟩
private def c12 : LocalPacked := ⟨C,66029916366258226016885058218,true,8007925005374805⟩
private def c13 : LocalPacked := ⟨C,284011715099377024843780108546566957738,false,29831893⟩
private def c14 : LocalPacked := ⟨C,15756593896293575338,false,8805009719526549155776648533⟩
private def c15 : LocalPacked := ⟨C,61516458,true,9689518244273792998521710216501928482133⟩
private def c16 : LocalPacked := ⟨B,3665038759253,false,620129167633522751905389453856123422856534⟩
private def c17 : LocalPacked := ⟨A,229064922453,true,10160196282507636767217900811978726160087034538⟩
private def c18 : LocalPacked := ⟨B,853,false,174550843017244307141792195572881895645753477401678621354⟩
private def c19 : LocalPacked := ⟨B,1,false,11439364047978122912844493329064387859847363831952726442027690⟩
private def c20 : LocalPacked := ⟨B,61489146912365172053,false,9922066682136364030486231261697980492327594⟩
private def c21 : LocalPacked := ⟨A,3495253,true,11171253953103635657074700516664544481424040841107124955818⟩
private def c22 : LocalPacked := ⟨A,251859545753047744730453,true,2480516670534091007621557815424860195302058⟩
private def c23 : LocalPacked := ⟨A,4225502000760764671655677351253,true,2365605040105906493779714408331258538⟩
private def c24 : LocalPacked := ⟨A,16505867190471736998654989653,true,9689518244273792998521710216868432358058⟩
private def c25 : LocalPacked := ⟨A,15011998757901653,true,170459807634027643693156441092304146132985288504027818⟩
private def c26 : LocalPacked := ⟨B,218453,false,46855635140518391451011045129557555446461186911549410998353570474⟩
private def c27 : LocalPacked := ⟨B,4430759985949719576346023534267815253,false,36962578751654788965308043356711594⟩
private def c28 : LocalPacked := ⟨A,3935305402391371011413,true,665858623570420483176392141290497916730384908462762⟩
private def c29 : LocalPacked := ⟨B,1007438183012190978921813,false,10404040993287820049631078850631245363745275947690⟩
private def c30 : LocalPacked := ⟨A,64476043712780222650996053,true,2601010248321955012407885769536494345337090779818⟩
private def c31 : LocalPacked := ⟨B,17307656195116092095101654430733653,false,38758072977095171994111436524772659997354⟩
private def c32 : LocalPacked := ⟨A,3579139413,true,2998760648993177052860900865407039011637278317545997149353387141802⟩
private def c33 : LocalPacked := ⟨A,77946753990981488970863191078201761048316402292053,true,550785344118696286763002538⟩
private def c34 : LocalPacked := ⟨B,264093875047547791978479834453,false,650252562080488753207583201985657591036604230314⟩
private def c35 : LocalPacked := ⟨A,54613,true,50310855140458713925807986651820752298607694822113749034136933236445194922⟩
private def c36 : LocalPacked := ⟨A,276922499121857473521626470891738453,true,39688266728545456225106594987240255304411818⟩
private def c37 : LocalPacked := ⟨B,1371253797767671701795807652131125420818946554694649886123840853,false,32059926546568534⟩
private def c38 : LocalPacked := ⟨B,283568639100782052886145506193140176213,false,620129167633522700324554483631945302059690⟩
private def c39 : LocalPacked := ⟨B,240191980126426453,false,2928477196282401414357040066777707576905395848401313775993137834⟩
private def c40 : LocalPacked := ⟨A,213,true,52754755239761566222414262178724361489360668743810268337392400472947710747126442⟩
private def c41 : LocalPacked := ⟨A,3843071682022823253,true,11713908785129722577559146739344286602408200696246827578575989418⟩
private def c42 : LocalPacked := ⟨A,4326914048779023023775413607683413,true,41616163973150394046527331781949593146986733415082⟩
private def c43 : LocalPacked := ⟨A,1189373077254966567548571641207912613652288853,true,605594890267215224077547336887612123818⟩
private def c44 : LocalPacked := ⟨A,20433273878211851444777960362004122448249854962448029013,true,141001048094338211013871708842⟩
private def c45 : LocalPacked := ⟨A,85703362360479481362237978258195338801184159668415617882740053,true,134469078154345089510058⟩
private def c46 : LocalPacked := ⟨A,22466622222625533162222512572516358894697620352117143734253008541013,true,2051835298969201322⟩
private def c47 : LocalPacked := ⟨A,1437863822248034122382240804641046969260647702535497198992192546624853,true,128239706191866538⟩
private def c48 : LocalPacked := ⟨A,5751455288992136489528963218564187877042590810141988795968770186499413,true,128239706175089322⟩
private def c49 : LocalPacked := ⟨A,5616655555656383290555628143129089723674405088029285933563252135253,true,525269836905482726058⟩
private def c50 : LocalPacked := ⟨A,342813449441917925448951913032781355204736638673662471530960213,true,34424083959380121897052842⟩
private def c51 : LocalPacked := ⟨A,5108318469552962861194490090501030612062463740612007253,true,9240644791075367181775365649115818⟩
private def c52 : LocalPacked := ⟨A,4757492309019866270194286564831650454609155413,true,39688265842393458932001009777587192209255082⟩
private def c53 : LocalPacked := ⟨A,1081728512194755755943853401920853,true,698203496783783614137551135672633307607448951853173877418⟩
private def c54 : LocalPacked := ⟨A,15372286728091293013,true,196526707684222405631750296782735060317745888100081114449304022671862442⟩
private def c55 : LocalPacked := ⟨A,53,true,226580596019558275881263546886485362984361598463727556875176804660017449432529219573426858⟩
private def c56 : LocalPacked := ⟨B,60047995031606613,false,201242270270777057341320517224917220980144843928706159573188075071577172650⟩
private def c57 : LocalPacked := ⟨B,70892159775195513221536376548285044053,false,681859447975426985596327581596755813351919636116581034⟩
private def c58 : LocalPacked := ⟨B,5485015191070686807183230608524501683275786218778599544495363413,false,35249042865982901505734912682⟩
private def c59 : LocalPacked := ⟨C,1657744121365955473851274160489402800334853835991159058134879922977198323375111251776858,false,466517⟩

private theorem h0 : packedLocalIter .RD 512 c0=some (.inside c1) := by rfl
private theorem h1 : packedLocalIter .RD 512 c1=some (.inside c2) := by rfl
private theorem h2 : packedLocalIter .RD 512 c2=some (.inside c3) := by rfl
private theorem h3 : packedLocalIter .RD 512 c3=some (.inside c4) := by rfl
private theorem h4 : packedLocalIter .RD 512 c4=some (.inside c5) := by rfl
private theorem h5 : packedLocalIter .RD 512 c5=some (.inside c6) := by rfl
private theorem h6 : packedLocalIter .RD 512 c6=some (.inside c7) := by rfl
private theorem h7 : packedLocalIter .RD 512 c7=some (.inside c8) := by rfl
private theorem h8 : packedLocalIter .RD 512 c8=some (.inside c9) := by rfl
private theorem h9 : packedLocalIter .RD 512 c9=some (.inside c10) := by rfl
private theorem h10 : packedLocalIter .RD 512 c10=some (.inside c11) := by rfl
private theorem h11 : packedLocalIter .RD 512 c11=some (.inside c12) := by rfl
private theorem h12 : packedLocalIter .RD 512 c12=some (.inside c13) := by rfl
private theorem h13 : packedLocalIter .RD 512 c13=some (.inside c14) := by rfl
private theorem h14 : packedLocalIter .RD 512 c14=some (.inside c15) := by rfl
private theorem h15 : packedLocalIter .RD 512 c15=some (.inside c16) := by rfl
private theorem h16 : packedLocalIter .RD 512 c16=some (.inside c17) := by rfl
private theorem h17 : packedLocalIter .RD 512 c17=some (.inside c18) := by rfl
private theorem h18 : packedLocalIter .RD 512 c18=some (.inside c19) := by rfl
private theorem h19 : packedLocalIter .RD 512 c19=some (.inside c20) := by rfl
private theorem h20 : packedLocalIter .RD 512 c20=some (.inside c21) := by rfl
private theorem h21 : packedLocalIter .RD 512 c21=some (.inside c22) := by rfl
private theorem h22 : packedLocalIter .RD 512 c22=some (.inside c23) := by rfl
private theorem h23 : packedLocalIter .RD 512 c23=some (.inside c24) := by rfl
private theorem h24 : packedLocalIter .RD 512 c24=some (.inside c25) := by rfl
private theorem h25 : packedLocalIter .RD 512 c25=some (.inside c26) := by rfl
private theorem h26 : packedLocalIter .RD 512 c26=some (.inside c27) := by rfl
private theorem h27 : packedLocalIter .RD 512 c27=some (.inside c28) := by rfl
private theorem h28 : packedLocalIter .RD 512 c28=some (.inside c29) := by rfl
private theorem h29 : packedLocalIter .RD 512 c29=some (.inside c30) := by rfl
private theorem h30 : packedLocalIter .RD 512 c30=some (.inside c31) := by rfl
private theorem h31 : packedLocalIter .RD 512 c31=some (.inside c32) := by rfl
private theorem h32 : packedLocalIter .RD 512 c32=some (.inside c33) := by rfl
private theorem h33 : packedLocalIter .RD 512 c33=some (.inside c34) := by rfl
private theorem h34 : packedLocalIter .RD 512 c34=some (.inside c35) := by rfl
private theorem h35 : packedLocalIter .RD 512 c35=some (.inside c36) := by rfl
private theorem h36 : packedLocalIter .RD 512 c36=some (.inside c37) := by rfl
private theorem h37 : packedLocalIter .RD 512 c37=some (.inside c38) := by rfl
private theorem h38 : packedLocalIter .RD 512 c38=some (.inside c39) := by rfl
private theorem h39 : packedLocalIter .RD 512 c39=some (.inside c40) := by rfl
private theorem h40 : packedLocalIter .RD 512 c40=some (.inside c41) := by rfl
private theorem h41 : packedLocalIter .RD 512 c41=some (.inside c42) := by rfl
private theorem h42 : packedLocalIter .RD 512 c42=some (.inside c43) := by rfl
private theorem h43 : packedLocalIter .RD 512 c43=some (.inside c44) := by rfl
private theorem h44 : packedLocalIter .RD 512 c44=some (.inside c45) := by rfl
private theorem h45 : packedLocalIter .RD 512 c45=some (.inside c46) := by rfl
private theorem h46 : packedLocalIter .RD 512 c46=some (.inside c47) := by rfl
private theorem h47 : packedLocalIter .RD 512 c47=some (.inside c48) := by rfl
private theorem h48 : packedLocalIter .RD 512 c48=some (.inside c49) := by rfl
private theorem h49 : packedLocalIter .RD 512 c49=some (.inside c50) := by rfl
private theorem h50 : packedLocalIter .RD 512 c50=some (.inside c51) := by rfl
private theorem h51 : packedLocalIter .RD 512 c51=some (.inside c52) := by rfl
private theorem h52 : packedLocalIter .RD 512 c52=some (.inside c53) := by rfl
private theorem h53 : packedLocalIter .RD 512 c53=some (.inside c54) := by rfl
private theorem h54 : packedLocalIter .RD 512 c54=some (.inside c55) := by rfl
private theorem h55 : packedLocalIter .RD 512 c55=some (.inside c56) := by rfl
private theorem h56 : packedLocalIter .RD 512 c56=some (.inside c57) := by rfl
private theorem h57 : packedLocalIter .RD 512 c57=some (.inside c58) := by rfl
private theorem h58 : packedLocalIter .RD 512 c58=some (.inside c59) := by rfl
private theorem h59 : packedLocalIter .RD 37 c59=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) := by rfl
private theorem join1_3 : packedLocalIter .RD 1024 c1=some (.inside c3) :=
  @packedLocalIter_chain .RD 512 512 1024 c1 c2 (.inside c3) h1 h2 (by decide)
private theorem join0_3 : packedLocalIter .RD 1536 c0=some (.inside c3) :=
  @packedLocalIter_chain .RD 512 1024 1536 c0 c1 (.inside c3) h0 join1_3 (by decide)
private theorem join3_5 : packedLocalIter .RD 1024 c3=some (.inside c5) :=
  @packedLocalIter_chain .RD 512 512 1024 c3 c4 (.inside c5) h3 h4 (by decide)
private theorem join5_7 : packedLocalIter .RD 1024 c5=some (.inside c7) :=
  @packedLocalIter_chain .RD 512 512 1024 c5 c6 (.inside c7) h5 h6 (by decide)
private theorem join3_7 : packedLocalIter .RD 2048 c3=some (.inside c7) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c3 c5 (.inside c7) join3_5 join5_7 (by decide)
private theorem join0_7 : packedLocalIter .RD 3584 c0=some (.inside c7) :=
  @packedLocalIter_chain .RD 1536 2048 3584 c0 c3 (.inside c7) join0_3 join3_7 (by decide)
private theorem join7_9 : packedLocalIter .RD 1024 c7=some (.inside c9) :=
  @packedLocalIter_chain .RD 512 512 1024 c7 c8 (.inside c9) h7 h8 (by decide)
private theorem join9_11 : packedLocalIter .RD 1024 c9=some (.inside c11) :=
  @packedLocalIter_chain .RD 512 512 1024 c9 c10 (.inside c11) h9 h10 (by decide)
private theorem join7_11 : packedLocalIter .RD 2048 c7=some (.inside c11) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c7 c9 (.inside c11) join7_9 join9_11 (by decide)
private theorem join11_13 : packedLocalIter .RD 1024 c11=some (.inside c13) :=
  @packedLocalIter_chain .RD 512 512 1024 c11 c12 (.inside c13) h11 h12 (by decide)
private theorem join13_15 : packedLocalIter .RD 1024 c13=some (.inside c15) :=
  @packedLocalIter_chain .RD 512 512 1024 c13 c14 (.inside c15) h13 h14 (by decide)
private theorem join11_15 : packedLocalIter .RD 2048 c11=some (.inside c15) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c11 c13 (.inside c15) join11_13 join13_15 (by decide)
private theorem join7_15 : packedLocalIter .RD 4096 c7=some (.inside c15) :=
  @packedLocalIter_chain .RD 2048 2048 4096 c7 c11 (.inside c15) join7_11 join11_15 (by decide)
private theorem join0_15 : packedLocalIter .RD 7680 c0=some (.inside c15) :=
  @packedLocalIter_chain .RD 3584 4096 7680 c0 c7 (.inside c15) join0_7 join7_15 (by decide)
private theorem join16_18 : packedLocalIter .RD 1024 c16=some (.inside c18) :=
  @packedLocalIter_chain .RD 512 512 1024 c16 c17 (.inside c18) h16 h17 (by decide)
private theorem join15_18 : packedLocalIter .RD 1536 c15=some (.inside c18) :=
  @packedLocalIter_chain .RD 512 1024 1536 c15 c16 (.inside c18) h15 join16_18 (by decide)
private theorem join18_20 : packedLocalIter .RD 1024 c18=some (.inside c20) :=
  @packedLocalIter_chain .RD 512 512 1024 c18 c19 (.inside c20) h18 h19 (by decide)
private theorem join20_22 : packedLocalIter .RD 1024 c20=some (.inside c22) :=
  @packedLocalIter_chain .RD 512 512 1024 c20 c21 (.inside c22) h20 h21 (by decide)
private theorem join18_22 : packedLocalIter .RD 2048 c18=some (.inside c22) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c18 c20 (.inside c22) join18_20 join20_22 (by decide)
private theorem join15_22 : packedLocalIter .RD 3584 c15=some (.inside c22) :=
  @packedLocalIter_chain .RD 1536 2048 3584 c15 c18 (.inside c22) join15_18 join18_22 (by decide)
private theorem join22_24 : packedLocalIter .RD 1024 c22=some (.inside c24) :=
  @packedLocalIter_chain .RD 512 512 1024 c22 c23 (.inside c24) h22 h23 (by decide)
private theorem join24_26 : packedLocalIter .RD 1024 c24=some (.inside c26) :=
  @packedLocalIter_chain .RD 512 512 1024 c24 c25 (.inside c26) h24 h25 (by decide)
private theorem join22_26 : packedLocalIter .RD 2048 c22=some (.inside c26) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c22 c24 (.inside c26) join22_24 join24_26 (by decide)
private theorem join26_28 : packedLocalIter .RD 1024 c26=some (.inside c28) :=
  @packedLocalIter_chain .RD 512 512 1024 c26 c27 (.inside c28) h26 h27 (by decide)
private theorem join28_30 : packedLocalIter .RD 1024 c28=some (.inside c30) :=
  @packedLocalIter_chain .RD 512 512 1024 c28 c29 (.inside c30) h28 h29 (by decide)
private theorem join26_30 : packedLocalIter .RD 2048 c26=some (.inside c30) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c26 c28 (.inside c30) join26_28 join28_30 (by decide)
private theorem join22_30 : packedLocalIter .RD 4096 c22=some (.inside c30) :=
  @packedLocalIter_chain .RD 2048 2048 4096 c22 c26 (.inside c30) join22_26 join26_30 (by decide)
private theorem join15_30 : packedLocalIter .RD 7680 c15=some (.inside c30) :=
  @packedLocalIter_chain .RD 3584 4096 7680 c15 c22 (.inside c30) join15_22 join22_30 (by decide)
private theorem join0_30 : packedLocalIter .RD 15360 c0=some (.inside c30) :=
  @packedLocalIter_chain .RD 7680 7680 15360 c0 c15 (.inside c30) join0_15 join15_30 (by decide)
private theorem join31_33 : packedLocalIter .RD 1024 c31=some (.inside c33) :=
  @packedLocalIter_chain .RD 512 512 1024 c31 c32 (.inside c33) h31 h32 (by decide)
private theorem join30_33 : packedLocalIter .RD 1536 c30=some (.inside c33) :=
  @packedLocalIter_chain .RD 512 1024 1536 c30 c31 (.inside c33) h30 join31_33 (by decide)
private theorem join33_35 : packedLocalIter .RD 1024 c33=some (.inside c35) :=
  @packedLocalIter_chain .RD 512 512 1024 c33 c34 (.inside c35) h33 h34 (by decide)
private theorem join35_37 : packedLocalIter .RD 1024 c35=some (.inside c37) :=
  @packedLocalIter_chain .RD 512 512 1024 c35 c36 (.inside c37) h35 h36 (by decide)
private theorem join33_37 : packedLocalIter .RD 2048 c33=some (.inside c37) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c33 c35 (.inside c37) join33_35 join35_37 (by decide)
private theorem join30_37 : packedLocalIter .RD 3584 c30=some (.inside c37) :=
  @packedLocalIter_chain .RD 1536 2048 3584 c30 c33 (.inside c37) join30_33 join33_37 (by decide)
private theorem join37_39 : packedLocalIter .RD 1024 c37=some (.inside c39) :=
  @packedLocalIter_chain .RD 512 512 1024 c37 c38 (.inside c39) h37 h38 (by decide)
private theorem join39_41 : packedLocalIter .RD 1024 c39=some (.inside c41) :=
  @packedLocalIter_chain .RD 512 512 1024 c39 c40 (.inside c41) h39 h40 (by decide)
private theorem join37_41 : packedLocalIter .RD 2048 c37=some (.inside c41) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c37 c39 (.inside c41) join37_39 join39_41 (by decide)
private theorem join41_43 : packedLocalIter .RD 1024 c41=some (.inside c43) :=
  @packedLocalIter_chain .RD 512 512 1024 c41 c42 (.inside c43) h41 h42 (by decide)
private theorem join43_45 : packedLocalIter .RD 1024 c43=some (.inside c45) :=
  @packedLocalIter_chain .RD 512 512 1024 c43 c44 (.inside c45) h43 h44 (by decide)
private theorem join41_45 : packedLocalIter .RD 2048 c41=some (.inside c45) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c41 c43 (.inside c45) join41_43 join43_45 (by decide)
private theorem join37_45 : packedLocalIter .RD 4096 c37=some (.inside c45) :=
  @packedLocalIter_chain .RD 2048 2048 4096 c37 c41 (.inside c45) join37_41 join41_45 (by decide)
private theorem join30_45 : packedLocalIter .RD 7680 c30=some (.inside c45) :=
  @packedLocalIter_chain .RD 3584 4096 7680 c30 c37 (.inside c45) join30_37 join37_45 (by decide)
private theorem join46_48 : packedLocalIter .RD 1024 c46=some (.inside c48) :=
  @packedLocalIter_chain .RD 512 512 1024 c46 c47 (.inside c48) h46 h47 (by decide)
private theorem join45_48 : packedLocalIter .RD 1536 c45=some (.inside c48) :=
  @packedLocalIter_chain .RD 512 1024 1536 c45 c46 (.inside c48) h45 join46_48 (by decide)
private theorem join48_50 : packedLocalIter .RD 1024 c48=some (.inside c50) :=
  @packedLocalIter_chain .RD 512 512 1024 c48 c49 (.inside c50) h48 h49 (by decide)
private theorem join50_52 : packedLocalIter .RD 1024 c50=some (.inside c52) :=
  @packedLocalIter_chain .RD 512 512 1024 c50 c51 (.inside c52) h50 h51 (by decide)
private theorem join48_52 : packedLocalIter .RD 2048 c48=some (.inside c52) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c48 c50 (.inside c52) join48_50 join50_52 (by decide)
private theorem join45_52 : packedLocalIter .RD 3584 c45=some (.inside c52) :=
  @packedLocalIter_chain .RD 1536 2048 3584 c45 c48 (.inside c52) join45_48 join48_52 (by decide)
private theorem join52_54 : packedLocalIter .RD 1024 c52=some (.inside c54) :=
  @packedLocalIter_chain .RD 512 512 1024 c52 c53 (.inside c54) h52 h53 (by decide)
private theorem join54_56 : packedLocalIter .RD 1024 c54=some (.inside c56) :=
  @packedLocalIter_chain .RD 512 512 1024 c54 c55 (.inside c56) h54 h55 (by decide)
private theorem join52_56 : packedLocalIter .RD 2048 c52=some (.inside c56) :=
  @packedLocalIter_chain .RD 1024 1024 2048 c52 c54 (.inside c56) join52_54 join54_56 (by decide)
private theorem join56_58 : packedLocalIter .RD 1024 c56=some (.inside c58) :=
  @packedLocalIter_chain .RD 512 512 1024 c56 c57 (.inside c58) h56 h57 (by decide)
private theorem join58_60 : packedLocalIter .RD 549 c58=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 512 37 549 c58 c59 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) h58 h59 (by decide)
private theorem join56_60 : packedLocalIter .RD 1573 c56=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 1024 549 1573 c56 c58 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) join56_58 join58_60 (by decide)
private theorem join52_60 : packedLocalIter .RD 3621 c52=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 2048 1573 3621 c52 c56 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) join52_56 join56_60 (by decide)
private theorem join45_60 : packedLocalIter .RD 7205 c45=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 3584 3621 7205 c45 c52 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) join45_52 join52_60 (by decide)
private theorem join30_60 : packedLocalIter .RD 14885 c30=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 7680 7205 14885 c30 c45 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) join30_45 join45_60 (by decide)
private theorem join0_60 : packedLocalIter .RD 30245 c0=some (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) :=
  @packedLocalIter_chain .RD 15360 14885 30245 c0 c30 (.crossed B 869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457) join0_30 join30_60 (by decide)

private theorem packed_start : packLocal (lc D (gaps [0,7,1,5]) [])=c0 := by decide
private theorem packed_finish : senc (mark ++ badSuffix)=869135349902714063474536827054668015381959847964132800271419925057869354565690327971585676457 := by decide
/-- The suffix [2,9,3,7] returns with a short negative gap at the first right crossing, before reading any cell of arbitrary R. -/
theorem rd_bad_suffix_exit (R : List Bool) :
    run .RD 30245 (lc D (gaps [0,7,1,5]) R) =
      some (rc B (mark ++ badSuffix) R) := by
  exact packedLocal_cross .RD 30245 D (gaps [0,7,1,5]) B (mark ++ badSuffix)
    ((congrArg (packedLocalIter .RD 30245) packed_start).trans
      (join0_60.trans (congrArg (fun z => some (PackedLocalResult.crossed B z)) packed_finish.symm))) R

theorem rd_bad_suffix_return (gs : List Nat) :
    run .RD (leftCost gs+rightCost gs+30259)
      (rc B ([true,true] ++ (gaps gs ++ gaps [0,7,1,5])) []) =
    some (rc B ([true,true] ++ (gaps (1::gs) ++ badSuffix)) []) := by
  let R := revCodes gs ++ finish
  have h0 : run .RD 3 (rc B ([true,true] ++ (gaps gs ++ gaps [0,7,1,5])) []) =
      some (lc D (gaps gs ++ gaps [0,7,1,5]) finish) := by rfl
  have h1 := left_gaps .RD gs (gaps [0,7,1,5]) finish
  have h2 := rd_bad_suffix_exit R
  have h3 := right_gaps .RD gs badSuffix finish
  have h4 : run .RD 11 (rc B (mark ++ gaps gs ++ badSuffix) finish) =
      some (rc B ([true,true] ++ (gaps (1::gs) ++ badSuffix)) []) := by rfl
  have h := chain .RD (chain .RD (chain .RD (chain .RD h0 h1) h2) h3) h4
  rw [show 3+leftCost gs+30245+rightCost gs+11=leftCost gs+rightCost gs+30259 by omega] at h
  exact h

/-- An infinite family of all-positive prepared sections with only one
    short gap (if all prefix gaps are >=3) that nevertheless halt. -/
theorem rd_bad_suffix_halts (gs : List Nat) :
    run .RD (3*leftCost gs+2*rightCost gs+30332)
      (rc B ([true,true] ++ (gaps gs ++ gaps [0,7,1,5])) []) = none := by
  have h := rd_bad_suffix_return gs
  have hh := short_negative_halts .RD (1::gs) 6 (true::xs 142)
  have ht : run .RD ((leftCost gs+rightCost gs+30259)+
      (2*leftCost (1::gs)+rightCost (1::gs)+42))
      (rc B ([true,true] ++ (gaps gs ++ gaps [0,7,1,5])) []) = none := by
    change iter (step .RD) _ _ = none
    rw [iter_add]
    change (run .RD (leftCost gs+rightCost gs+30259) _).bind _ = none
    rw [h]
    exact hh
  rw [show (leftCost gs+rightCost gs+30259)+
      (2*leftCost (1::gs)+rightCost (1::gs)+42)=3*leftCost gs+2*rightCost gs+30332
      by simp [leftCost,rightCost]; omega] at ht
  exact ht

#print axioms rd_bad_suffix_exit
#print axioms rd_bad_suffix_halts
end BB6.Agent43.PairedGapSweep
