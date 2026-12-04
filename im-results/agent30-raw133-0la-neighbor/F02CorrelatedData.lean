import HardRootChecks
import CorrelatedPeriodicCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent10F02Correlated
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection BB6.CorrelatedPeriodic

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨true,false,3⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨true,true,5⟩, some ⟨false,false,2⟩])

def tree : Tree :=
  .left
  (.right
    (.right
      (.right
        (.leaf ⟨[false],[false,false,false],[true,true],[false,true],5,true⟩)
        (.leaf ⟨[false],[false,false,true],[false,true,true],[true],4,true⟩))
      (.leaf ⟨[false],[false,true],[true],[true,true],4,true⟩))
    (.right
      (.right
        (.right
          (.leaf ⟨[false],[true,false,false,false],[true,false,true],[false,true],6,true⟩)
          (.leaf ⟨[false],[true,false,false,true],[false,true,false,true],[true],5,true⟩))
        (.leaf ⟨[false],[true,false,true],[false,true],[true,true],5,true⟩))
      (.right
        (.right
          (.right
            (.leaf ⟨[false],[true,true,false,false,false],[true,false,false,true],[false,true],7,true⟩)
            (.leaf ⟨[false],[true,true,false,false,true],[false,true,false,false,true],[true],6,true⟩))
          (.leaf ⟨[false],[true,true,false,true],[false,false,true],[true,true],6,true⟩))
        (.right
          (.right
            (.right
              (.leaf ⟨[false],[true,true,true,false,false,false],[true,false,false,false,true],[false,true],8,true⟩)
              (.leaf ⟨[false],[true,true,true,false,false,true],[false,true,false,false,false,true],[true],7,true⟩))
            (.leaf ⟨[false],[true,true,true,false,true],[false,false,false,true],[true,true],7,true⟩))
          (.right
            (.right
              (.right
                (.leaf ⟨[false],[true,true,true,true,false,false,false],[true,false,false,false,false,true],[false,true],9,true⟩)
                (.leaf ⟨[false],[true,true,true,true,false,false,true],[false,true,false,false,false,false,true],[true],8,true⟩))
              (.leaf ⟨[false],[true,true,true,true,false,true],[false,false,false,false,true],[true,true],8,true⟩))
            (.right
              (.right
                (.right
                  (.leaf ⟨[false],[true,true,true,true,true,false,false,false],[true,false,false,false,false,false,true],[false,true],10,true⟩)
                  (.leaf ⟨[false],[true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,true],[true],9,true⟩))
                (.leaf ⟨[false],[true,true,true,true,true,false,true],[false,false,false,false,false,true],[true,true],9,true⟩))
              (.right
                (.right
                  (.right
                    (.leaf ⟨[false],[true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,true],[false,true],11,true⟩)
                    (.leaf ⟨[false],[true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,true],[true],10,true⟩))
                  (.leaf ⟨[false],[true,true,true,true,true,true,false,true],[false,false,false,false,false,false,true],[true,true],10,true⟩))
                (.right
                  (.right
                    (.right
                      (.leaf ⟨[false],[true,true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,true],[false,true],12,true⟩)
                      (.leaf ⟨[false],[true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,true],[true],11,true⟩))
                    (.leaf ⟨[false],[true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,true],[true,true],11,true⟩))
                  (.right
                    (.right
                      (.right
                        (.leaf ⟨[false],[true,true,true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,true],[false,true],13,true⟩)
                        (.leaf ⟨[false],[true,true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,false,true],[true],12,true⟩))
                      (.leaf ⟨[false],[true,true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,false,true],[true,true],12,true⟩))
                    (.right
                      (.right
                        (.right
                          (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false,true],[false,true],14,true⟩)
                          (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,false,false,true],[true],13,true⟩))
                        (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,false,false,true],[true,true],13,true⟩))
                      (.right
                        (.right
                          (.right
                            (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false,false,true],[false,true],15,true⟩)
                            (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,false,false,false,true],[true],14,true⟩))
                          (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,false,false,false,true],[true,true],14,true⟩))
                        (.right
                          (.right
                            (.right
                              (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false,false,false,true],[false,true],16,true⟩)
                              (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,false,false,false,false,true],[true],15,true⟩))
                            (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,false,false,false,false,true],[true,true],15,true⟩))
                          (.right
                            (.right
                              (.right
                                (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false],[],[],16,false⟩)
                                (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,false,false,true],[false,true,false,false,false,false,false,false,false,false,false,false,false,false,true],[true],16,true⟩))
                              (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,false,true],[false,false,false,false,false,false,false,false,false,false,false,false,true],[true,true],16,true⟩))
                            (.right
                              (.right
                                (.right
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false],[],[],16,false⟩)
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true],[],[],16,false⟩))
                                (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true],[],[],16,false⟩))
                              (.right
                                (.right
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false],[],[],16,false⟩)
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true],[],[],16,false⟩))
                                (.right
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],[],[],16,false⟩)
                                  (.leaf ⟨[false],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],[],[],16,false⟩)))))))))))))))))
  (.left
    (.right
      (.right
        (.right
          (.right
            (.right
              (.right
                (.right
                  (.right
                    (.right
                      (.right
                        (.right
                          (.right
                            (.right
                              (.right
                                (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,false,false,false,false,false],[],[],16,false⟩)
                                (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,false,false,false,false,true],[],[],16,false⟩))
                              (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,false,false,false,true],[],[],16,false⟩))
                            (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,false,false,true],[],[],16,false⟩))
                          (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,false,true],[true,true,true,true,true,true,true,true,true,true],[true,true,false],16,true⟩))
                        (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,false,true],[true,true,true,true,true,true,true,true,true],[true,true,false],15,true⟩))
                      (.leaf ⟨[true,false],[false,false,false,false,false,false,false,false,true],[true,true,true,true,true,true,true,true],[true,true,false],14,true⟩))
                    (.leaf ⟨[true,false],[false,false,false,false,false,false,false,true],[true,true,true,true,true,true,true],[true,true,false],13,true⟩))
                  (.leaf ⟨[true,false],[false,false,false,false,false,false,true],[true,true,true,true,true,true],[true,true,false],12,true⟩))
                (.leaf ⟨[true,false],[false,false,false,false,false,true],[true,true,true,true,true],[true,true,false],11,true⟩))
              (.leaf ⟨[true,false],[false,false,false,false,true],[true,true,true,true],[true,true,false],10,true⟩))
            (.leaf ⟨[true,false],[false,false,false,true],[true,true,true],[true,true,false],9,true⟩))
          (.leaf ⟨[true,false],[false,false,true],[true,true],[true,true,false],8,true⟩))
        (.leaf ⟨[true,false],[false,true],[true],[true,true,false],7,true⟩))
      (.left
        (.leaf ⟨[true,false,false],[true],[false],[true,true,false],6,true⟩)
        (.leaf ⟨[true,false,true],[true],[true],[true,true,false],6,true⟩)))
    (.left
      (.left
        (.leaf ⟨[true,true,false,false],[],[false],[false,true,false],5,true⟩)
        (.leaf ⟨[true,true,false,true],[],[true],[false,true,false],5,true⟩))
      (.left
        (.left
          (.left
            (.leaf ⟨[true,true,true,false,false,false],[],[false],[false,true,true,false,false],5,true⟩)
            (.leaf ⟨[true,true,true,false,false,true],[],[true],[false,true,true,false,false],5,true⟩))
          (.leaf ⟨[true,true,true,false,true],[],[],[],4,false⟩))
        (.left
          (.leaf ⟨[true,true,true,true,false],[],[false],[true,true,false,false],4,true⟩)
          (.leaf ⟨[true,true,true,true,true],[],[true],[true,true,false,false],4,true⟩)))))

def trans : Array (Array (Fin 91)) := #[
  #[0,1,2,3,4],
  #[5,4,4,4,4],
  #[4,6,4,4,4],
  #[7,8,4,4,4],
  #[4,4,4,4,4],
  #[4,9,10,4,4],
  #[4,11,4,4,4],
  #[4,12,4,4,4],
  #[4,13,4,4,4],
  #[14,4,15,16,4],
  #[4,8,4,4,4],
  #[8,4,4,4,4],
  #[16,4,4,4,4],
  #[12,4,4,4,4],
  #[17,4,4,4,4],
  #[18,4,4,4,4],
  #[4,18,4,4,4],
  #[4,19,4,4,4],
  #[4,20,4,4,4],
  #[4,21,16,22,4],
  #[22,4,4,4,4],
  #[23,4,4,4,4],
  #[24,4,4,4,4],
  #[25,4,4,4,4],
  #[4,26,4,4,4],
  #[4,27,4,4,4],
  #[4,28,4,4,4],
  #[4,29,24,4,4],
  #[30,4,4,4,4],
  #[31,4,32,33,4],
  #[33,4,4,4,4],
  #[34,4,4,4,4],
  #[35,4,4,4,4],
  #[4,36,4,4,4],
  #[4,37,4,4,4],
  #[4,38,4,4,4],
  #[4,39,4,4,4],
  #[4,40,33,41,4],
  #[41,4,4,4,4],
  #[42,4,4,4,4],
  #[43,4,4,4,4],
  #[44,4,4,4,4],
  #[45,4,4,4,4],
  #[46,47,48,4,4],
  #[4,49,4,4,4],
  #[4,50,4,4,4],
  #[4,51,4,4,4],
  #[52,4,53,54,4],
  #[4,55,4,4,4],
  #[54,4,4,4,4],
  #[56,4,4,4,4],
  #[4,57,45,4,4],
  #[58,4,4,4,4],
  #[59,4,4,4,4],
  #[4,59,4,4,4],
  #[4,60,4,4,4],
  #[4,61,4,4,4],
  #[4,62,63,4,4],
  #[4,64,4,4,4],
  #[4,65,4,4,4],
  #[66,4,4,4,4],
  #[4,67,4,4,4],
  #[68,4,69,70,4],
  #[4,56,4,4,4],
  #[4,71,70,69,4],
  #[69,4,4,4,4],
  #[70,4,4,4,4],
  #[72,4,4,4,73],
  #[74,4,4,4,4],
  #[45,75,4,4,4],
  #[4,76,4,4,4],
  #[57,4,4,4,4],
  #[45,61,4,4,4],
  #[4,4,4,4,4],
  #[46,77,78,79,4],
  #[4,80,4,4,4],
  #[4,81,4,4,4],
  #[82,4,83,56,4],
  #[4,84,4,4,4],
  #[4,75,4,4,4],
  #[4,4,4,4,73],
  #[56,4,4,4,73],
  #[85,4,4,4,4],
  #[86,75,4,4,4],
  #[4,87,4,4,4],
  #[46,88,78,79,4],
  #[4,89,4,4,4],
  #[66,67,4,4,73],
  #[82,71,90,72,4],
  #[72,4,4,4,4],
  #[86,76,4,4,4]]

def symbolIndex : Sym → Nat
  | .zero => 0
  | .one => 1
  | .a => 2
  | .b => 3
  | .stop => 4

def acceptMask : Nat := 9444732965739290427392
def preMask : Nat := 353179024349753855542182451
def deadMask : Nat := 353188469082719594832609843
def goodMasks : Array Nat := #[
  2475880078570760549798248447,
  2475880078570760549798248447,
  4,
  8,
  2475880078570760549798248447,
  2475880078570760549798248447,
  64,
  128,
  256,
  2475880078570760549798248447,
  1032,
  2048,
  4096,
  8192,
  2475880078570760549798248447,
  32768,
  65536,
  2475880078570760549798248447,
  262144,
  2475880078570760549798248447,
  1048576,
  2475880078570760549798248447,
  4194304,
  2475880078570760549798248447,
  16777216,
  2475880078570760549798248447,
  67108864,
  2475880078570760549798248447,
  268435456,
  2475880078570760549798248447,
  621388018857560836409393152,
  2475880078570760549798248447,
  1247611445851304511846481920,
  19347535570388937577857024,
  2475880078570760549798248447,
  232113760248312666139918336,
  232113760248312631780179968,
  2475880078570760549798248447,
  618970204110131699178799104,
  618970204110131424300892160,
  2475880078570760549798248447,
  1247616758504597133717405696,
  1247616758504594934694150144,
  2475880078570760549798248447,
  232189317535630501638832128,
  232189317535612909452787712,
  2475880078570760549798248447,
  2475880078570760549798248447,
  302231455185132270387200,
  621388018857560835335651328,
  621388018856997885382230016,
  2475880078570760549798248447,
  2475880078570760549798248447,
  1247611445851304507551514624,
  19347535570388928987922432,
  19342813149862863814262784,
  19347535552374530478440448,
  2475880078570760549798248447,
  2475880078570760549798248447,
  232113760248312563060703232,
  154742506063594038969237504,
  154742507216515543576084480,
  2475880078570760549798248447,
  302240678275694148452352,
  2475880078570760549798248447,
  618970204110130874545078272,
  621388092643974180220436480,
  147573952589676412928,
  2475880078570760549798248447,
  1247616758504590536647639040,
  1257288755429375522788868096,
  2475880078570760549798248447,
  4722366482869645213696,
  2475880078570760549798248447,
  2475880078570760549798248447,
  174198657125938481856512000,
  154818065080241457899503616,
  2475880078570760549798248447,
  302231454903657293676544,
  1267867446646813886773198848,
  158369429943469011562921984,
  2417999213181848025825280,
  2475880078570760549798248447,
  1247611445842297308296773632,
  19342813113834066795298816,
  2475880078570760549798248447,
  232113759671851810757279744,
  154742504910672534362390528,
  2475880078570760549798248447,
  618970167216642727125975040,
  1237940039285380274899124224]

def dfa : DFA 91 :=
  ⟨0,fun q s => (trans[q.val]?.getD #[])[symbolIndex s]?.getD 0,
    fun q => acceptMask.testBit q.val⟩

def certificate : Cert 91 :=
  ⟨fun q => preMask.testBit q.val,fun q => deadMask.testBit q.val,
    fun q s => (goodMasks[q.val]?.getD 0).testBit s.val⟩

theorem tree_checked : tree.valid parent [] [] = true := by decide +kernel
theorem shapes_checked : shapesOK tree = true := by decide +kernel
theorem zero_checked : dfa.next dfa.start .zero = dfa.start := by decide +kernel
theorem pre_checked : preOK dfa certificate = true := by decide +kernel
theorem dead_checked : deadOK dfa certificate = true := by decide +kernel
theorem good_checked : goodOK dfa certificate = true := by decide +kernel
theorem rule_rows_checked : (rules tree).all (ruleOK dfa certificate) = true := by decide +kernel
theorem rules_checked : rulesOK dfa certificate (rules tree) = true := by
  simp [rulesOK,pre_checked,dead_checked,good_checked,rule_rows_checked]

#print axioms tree_checked
#print axioms rules_checked
end BB6.Agent10F02Correlated
