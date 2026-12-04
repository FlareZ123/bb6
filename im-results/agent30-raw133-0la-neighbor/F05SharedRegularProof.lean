import CorrelatedBlankCore
import F02CorrelatedProof
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent10F05SharedRegular
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection
open BB6.CorrelatedPeriodic BB6.CorrelatedBlank

def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,none,some ⟨false,true,3⟩,some ⟨false,true,1⟩,some ⟨true,false,4⟩,some ⟨false,true,4⟩,some ⟨false,false,0⟩,some ⟨false,true,4⟩,some ⟨false,false,2⟩,some ⟨false,false,5⟩])
def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,none,some ⟨false,true,3⟩,some ⟨false,true,1⟩,some ⟨true,false,4⟩,some ⟨false,true,4⟩,some ⟨false,false,0⟩,some ⟨true,false,2⟩,some ⟨false,false,2⟩,some ⟨false,false,5⟩])

def tree0 : Tree :=
  .left
  (.right
    (.right
      (.right
        (.left
          (.left
            (.left
              (.leaf ⟨[false,false,false,false],[false,false,false],[false],[false,true,false,false,false,true],11,true⟩)
              (.leaf ⟨[false,false,false,true],[false,false,false],[],[],0,false⟩))
            (.leaf ⟨[false,false,true],[false,false,false],[],[],0,false⟩))
          (.leaf ⟨[false,true],[false,false,false],[],[],0,false⟩))
        (.right
          (.leaf ⟨[false],[false,false,true,false],[false,false,true,true],[false],5,true⟩)
          (.right
            (.leaf ⟨[false],[false,false,true,true,false],[false,false,false,true,true],[false],6,true⟩)
            (.right
              (.leaf ⟨[false],[false,false,true,true,true,false],[false,false,false,false,true,true],[false],7,true⟩)
              (.right
                (.leaf ⟨[false],[false,false,true,true,true,true,false],[false,false,false,false,false,true,true],[false],8,true⟩)
                (.right
                  (.leaf ⟨[false],[false,false,true,true,true,true,true,false],[false,false,false,false,false,false,true,true],[false],9,true⟩)
                  (.right
                    (.leaf ⟨[false],[false,false,true,true,true,true,true,true,false],[false,false,false,false,false,false,false,true,true],[false],10,true⟩)
                    (.leaf ⟨[false],[false,false,true,true,true,true,true,true,true],[],[],0,false⟩))))))))
      (.right
        (.right
          (.right
            (.left
              (.left
                (.leaf ⟨[false,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true],26,true⟩)
                (.left
                  (.left
                    (.leaf ⟨[false,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                    (.left
                      (.leaf ⟨[false,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                      (.left
                        (.left
                          (.leaf ⟨[false,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,true,true,true],45,true⟩)
                          (.left
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                              (.left
                                (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                (.left
                                  (.left
                                    (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],64,true⟩)
                                    (.left
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                          (.left
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                              (.left
                                                (.left
                                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],97,true⟩)
                                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                                (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))))
                                      (.left
                                        (.left
                                          (.left
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],70,true⟩)
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                          (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                        (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                            (.left
                              (.left
                                (.left
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true],51,true⟩)
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                              (.leaf ⟨[false,false,true,false,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                        (.left
                          (.left
                            (.leaf ⟨[false,false,true,false,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,false,false,true,true,true],52,true⟩)
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                              (.left
                                (.left
                                  (.left
                                    (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,true],58,true⟩)
                                    (.left
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                          (.left
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,true],77,true⟩)
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                            (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                      (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,true],[false,true,false,false,false],[],[],0,false⟩)))
                                  (.left
                                    (.left
                                      (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true],65,true⟩)
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.left
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true],71,true⟩)
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                            (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                          (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                    (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,true],[false,true,false,false,false],[],[],0,false⟩)))
                                (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                          (.left
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true,false,false,true,true,true],59,true⟩)
                              (.leaf ⟨[false,false,true,false,true,true,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                            (.leaf ⟨[false,false,true,false,true,true,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))))
                  (.left
                    (.left
                      (.left
                        (.leaf ⟨[false,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true],32,true⟩)
                        (.leaf ⟨[false,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                      (.leaf ⟨[false,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                    (.leaf ⟨[false,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
              (.left
                (.left
                  (.leaf ⟨[false,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true],33,true⟩)
                  (.left
                    (.leaf ⟨[false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                    (.left
                      (.left
                        (.left
                          (.leaf ⟨[false,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,true],39,true⟩)
                          (.leaf ⟨[false,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                        (.leaf ⟨[false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                      (.leaf ⟨[false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                (.left
                  (.left
                    (.leaf ⟨[false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true],40,true⟩)
                    (.leaf ⟨[false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                  (.leaf ⟨[false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
            (.right
              (.leaf ⟨[false],[false,true,false,false,true,false],[false,false,true,false,true,true],[false],7,true⟩)
              (.right
                (.leaf ⟨[false],[false,true,false,false,true,true,false],[false,false,false,true,false,true,true],[false],8,true⟩)
                (.right
                  (.leaf ⟨[false],[false,true,false,false,true,true,true,false],[false,false,false,false,true,false,true,true],[false],9,true⟩)
                  (.right
                    (.leaf ⟨[false],[false,true,false,false,true,true,true,true,false],[false,false,false,false,false,true,false,true,true],[false],10,true⟩)
                    (.right
                      (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,false],[false,false,false,false,false,false,true,false,true,true],[false],11,true⟩)
                      (.right
                        (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,true,false],[false,false,false,false,false,false,false,true,false,true,true],[false],12,true⟩)
                        (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,true,true],[],[],0,false⟩))))))))
          (.leaf ⟨[false],[false,true,false,true],[],[],0,false⟩))
        (.leaf ⟨[false],[false,true,true],[],[],0,false⟩)))
    (.leaf ⟨[false],[true],[],[],0,false⟩))
  (.leaf ⟨[true],[],[],[],0,false⟩)

def tree1 : Tree :=
  .left
  (.right
    (.right
      (.right
        (.left
          (.left
            (.left
              (.leaf ⟨[false,false,false,false],[false,false,false],[false],[false,true,false,false,false,true],11,true⟩)
              (.leaf ⟨[false,false,false,true],[false,false,false],[],[],0,false⟩))
            (.leaf ⟨[false,false,true],[false,false,false],[],[],0,false⟩))
          (.leaf ⟨[false,true],[false,false,false],[],[],0,false⟩))
        (.right
          (.leaf ⟨[false],[false,false,true,false],[false,false,true,true],[false],5,true⟩)
          (.right
            (.leaf ⟨[false],[false,false,true,true,false],[false,false,false,true,true],[false],8,true⟩)
            (.right
              (.leaf ⟨[false],[false,false,true,true,true,false],[false,false,false,false,true,true],[false],11,true⟩)
              (.right
                (.leaf ⟨[false],[false,false,true,true,true,true,false],[false,false,false,false,false,true,true],[false],14,true⟩)
                (.right
                  (.leaf ⟨[false],[false,false,true,true,true,true,true,false],[false,false,false,false,false,false,true,true],[false],17,true⟩)
                  (.right
                    (.leaf ⟨[false],[false,false,true,true,true,true,true,true,false],[false,false,false,false,false,false,false,true,true],[false],20,true⟩)
                    (.leaf ⟨[false],[false,false,true,true,true,true,true,true,true],[],[],0,false⟩))))))))
      (.right
        (.right
          (.right
            (.left
              (.left
                (.leaf ⟨[false,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true],26,true⟩)
                (.left
                  (.left
                    (.leaf ⟨[false,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                    (.left
                      (.leaf ⟨[false,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                      (.left
                        (.left
                          (.leaf ⟨[false,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,true,true,true],45,true⟩)
                          (.left
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                              (.left
                                (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                (.left
                                  (.left
                                    (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],64,true⟩)
                                    (.left
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                          (.left
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                              (.left
                                                (.left
                                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],97,true⟩)
                                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                                (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))))
                                      (.left
                                        (.left
                                          (.left
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true],70,true⟩)
                                            (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                          (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                        (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                            (.left
                              (.left
                                (.left
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true],51,true⟩)
                                  (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                (.leaf ⟨[false,false,true,false,true,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                              (.leaf ⟨[false,false,true,false,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                        (.left
                          (.left
                            (.leaf ⟨[false,false,true,false,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,false,false,true,true,true],52,true⟩)
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                              (.left
                                (.left
                                  (.left
                                    (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,true],58,true⟩)
                                    (.left
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                          (.left
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,true],77,true⟩)
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                            (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                      (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,false,true,true],[false,true,false,false,false],[],[],0,false⟩)))
                                  (.left
                                    (.left
                                      (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true],65,true⟩)
                                      (.left
                                        (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                                        (.left
                                          (.left
                                            (.left
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true],71,true⟩)
                                              (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                            (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                                          (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                                    (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,false,true,true],[false,true,false,false,false],[],[],0,false⟩)))
                                (.leaf ⟨[false,false,true,false,true,true,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                          (.left
                            (.left
                              (.leaf ⟨[false,false,true,false,true,true,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true,false,false,true,true,true],59,true⟩)
                              (.leaf ⟨[false,false,true,false,true,true,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                            (.leaf ⟨[false,false,true,false,true,true,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))))
                  (.left
                    (.left
                      (.left
                        (.leaf ⟨[false,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true],32,true⟩)
                        (.leaf ⟨[false,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                      (.leaf ⟨[false,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                    (.leaf ⟨[false,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
              (.left
                (.left
                  (.leaf ⟨[false,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true],33,true⟩)
                  (.left
                    (.leaf ⟨[false,true,false,true,false],[false,true,false,false,false],[],[],0,false⟩)
                    (.left
                      (.left
                        (.left
                          (.leaf ⟨[false,true,false,true,true,false,false,false],[false,true,false,false,false],[false],[false,true,false,false,false,true,false,false,true,true,true,true],39,true⟩)
                          (.leaf ⟨[false,true,false,true,true,false,false,true],[false,true,false,false,false],[],[],0,false⟩))
                        (.leaf ⟨[false,true,false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                      (.leaf ⟨[false,true,false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
                (.left
                  (.left
                    (.leaf ⟨[false,true,true,false,false],[false,true,false,false,false],[false],[false,true,false,false,true,true,true,true,true],40,true⟩)
                    (.leaf ⟨[false,true,true,false,true],[false,true,false,false,false],[],[],0,false⟩))
                  (.leaf ⟨[false,true,true,true],[false,true,false,false,false],[],[],0,false⟩))))
            (.right
              (.leaf ⟨[false],[false,true,false,false,true,false],[false,false,true,false,true,true],[false],7,true⟩)
              (.right
                (.leaf ⟨[false],[false,true,false,false,true,true,false],[false,false,false,true,false,true,true],[false],10,true⟩)
                (.right
                  (.leaf ⟨[false],[false,true,false,false,true,true,true,false],[false,false,false,false,true,false,true,true],[false],13,true⟩)
                  (.right
                    (.leaf ⟨[false],[false,true,false,false,true,true,true,true,false],[false,false,false,false,false,true,false,true,true],[false],16,true⟩)
                    (.right
                      (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,false],[false,false,false,false,false,false,true,false,true,true],[false],19,true⟩)
                      (.right
                        (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,true,false],[false,false,false,false,false,false,false,true,false,true,true],[false],22,true⟩)
                        (.leaf ⟨[false],[false,true,false,false,true,true,true,true,true,true,true],[],[],0,false⟩))))))))
          (.leaf ⟨[false],[false,true,false,true],[],[],0,false⟩))
        (.leaf ⟨[false],[false,true,true],[],[],0,false⟩)))
    (.leaf ⟨[false],[true],[],[],0,false⟩))
  (.leaf ⟨[true],[],[],[],0,false⟩)

def trans : Array (Array (Fin 360)) := #[
  #[0,1,2,3,359],
  #[3,4,3,3,3],
  #[5,3,3,3,359],
  #[3,3,3,3,3],
  #[6,3,3,3,3],
  #[7,8,3,3,359],
  #[3,9,3,3,3],
  #[10,3,3,3,359],
  #[11,3,3,3,3],
  #[12,3,13,3,3],
  #[14,3,3,3,359],
  #[15,3,3,3,3],
  #[16,17,18,3,3],
  #[19,3,3,3,3],
  #[20,3,3,3,359],
  #[21,22,3,3,3],
  #[23,24,25,3,3],
  #[3,26,3,3,3],
  #[27,3,3,3,3],
  #[3,28,3,3,3],
  #[29,3,3,3,359],
  #[3,30,3,3,3],
  #[3,31,3,3,3],
  #[32,33,34,3,3],
  #[3,35,3,3,3],
  #[36,3,3,3,3],
  #[37,3,3,3,3],
  #[3,38,3,3,3],
  #[39,3,3,3,3],
  #[40,3,3,3,359],
  #[41,3,3,3,359],
  #[3,42,3,3,3],
  #[3,43,30,3,3],
  #[3,44,3,3,3],
  #[45,3,3,3,3],
  #[46,3,3,3,3],
  #[3,47,3,3,3],
  #[3,48,3,3,3],
  #[49,3,3,3,3],
  #[50,3,3,3,3],
  #[51,3,3,3,359],
  #[52,3,3,3,359],
  #[45,30,3,3,3],
  #[3,53,3,3,3],
  #[54,55,56,3,3],
  #[57,3,3,3,3],
  #[3,58,3,3,3],
  #[59,3,3,3,3],
  #[60,61,62,3,3],
  #[63,3,3,3,3],
  #[64,3,3,3,3],
  #[65,3,3,3,359],
  #[10,66,3,3,359],
  #[67,68,69,3,3],
  #[70,3,71,3,3],
  #[3,72,3,3,3],
  #[73,3,3,3,3],
  #[74,75,3,3,3],
  #[76,77,78,3,3],
  #[79,3,3,3,3],
  #[80,3,3,3,3],
  #[3,81,3,3,3],
  #[82,3,3,3,3],
  #[83,84,3,3,3],
  #[3,85,3,3,3],
  #[86,3,3,3,359],
  #[87,88,3,3,3],
  #[89,90,91,3,3],
  #[3,92,3,3,3],
  #[93,3,3,3,3],
  #[94,95,96,3,3],
  #[97,3,3,3,3],
  #[98,3,3,3,3],
  #[3,99,3,3,3],
  #[3,100,3,3,3],
  #[3,101,3,3,3],
  #[102,3,3,3,3],
  #[3,103,3,3,3],
  #[74,3,3,3,3],
  #[3,104,3,3,3],
  #[105,3,106,3,3],
  #[107,3,3,3,3],
  #[3,108,3,3,3],
  #[3,109,3,3,3],
  #[3,110,3,3,3],
  #[111,100,3,3,3],
  #[112,3,3,3,359],
  #[3,113,3,3,3],
  #[3,114,3,3,3],
  #[115,3,116,3,3],
  #[3,117,3,3,3],
  #[118,3,3,3,3],
  #[119,3,3,3,3],
  #[3,120,3,3,3],
  #[121,3,3,3,3],
  #[3,122,3,3,3],
  #[123,3,3,3,3],
  #[3,124,3,3,3],
  #[3,125,3,3,3],
  #[126,3,3,3,3],
  #[127,3,3,3,3],
  #[3,83,3,3,3],
  #[128,3,129,3,3],
  #[130,3,3,3,3],
  #[3,131,3,3,3],
  #[132,3,3,3,3],
  #[133,3,3,3,3],
  #[3,60,3,3,3],
  #[134,3,3,3,3],
  #[135,3,3,3,359],
  #[3,136,3,3,3],
  #[137,3,3,3,3],
  #[138,3,3,3,359],
  #[139,3,3,3,3],
  #[3,140,3,3,3],
  #[141,3,129,3,3],
  #[142,3,3,3,3],
  #[143,3,3,3,3],
  #[3,144,3,3,3],
  #[3,145,3,3,3],
  #[146,3,3,3,3],
  #[3,147,109,3,3],
  #[148,3,3,3,3],
  #[3,149,3,3,3],
  #[150,3,3,3,3],
  #[151,3,3,3,3],
  #[152,3,3,3,3],
  #[153,3,3,3,3],
  #[154,3,3,3,3],
  #[155,3,3,3,3],
  #[3,156,3,3,3],
  #[3,157,3,3,3],
  #[158,3,3,3,3],
  #[3,159,3,3,3],
  #[84,3,3,3,3],
  #[160,3,3,3,359],
  #[3,73,3,3,3],
  #[3,161,3,3,3],
  #[162,3,3,3,359],
  #[163,3,3,3,3],
  #[3,164,3,3,3],
  #[165,3,3,3,3],
  #[3,166,3,3,3],
  #[3,167,3,3,3],
  #[168,3,3,3,3],
  #[169,3,3,3,3],
  #[170,3,3,3,3],
  #[3,171,3,3,3],
  #[3,172,3,3,3],
  #[173,3,3,3,3],
  #[174,3,3,3,3],
  #[175,95,96,3,3],
  #[3,176,3,3,3],
  #[3,177,3,3,3],
  #[178,3,3,3,3],
  #[3,179,3,3,3],
  #[180,3,3,3,3],
  #[3,93,3,3,3],
  #[3,98,99,3,3],
  #[181,3,3,3,3],
  #[10,182,3,3,359],
  #[3,183,3,3,3],
  #[184,3,3,3,359],
  #[3,185,3,3,3],
  #[111,144,3,3,3],
  #[186,187,188,3,3],
  #[189,3,3,3,3],
  #[190,3,3,3,3],
  #[191,3,3,3,3],
  #[192,3,116,3,3],
  #[3,193,3,3,3],
  #[194,3,195,3,3],
  #[196,3,3,3,3],
  #[197,3,3,3,3],
  #[198,3,3,3,3],
  #[199,3,3,3,3],
  #[3,200,3,3,3],
  #[3,201,3,3,3],
  #[3,202,120,3,3],
  #[203,3,3,3,3],
  #[204,3,205,3,3],
  #[56,3,3,3,3],
  #[3,118,3,3,3],
  #[3,198,3,3,3],
  #[206,3,3,3,359],
  #[3,207,3,3,3],
  #[3,208,144,3,3],
  #[3,209,3,3,3],
  #[111,3,3,3,3],
  #[210,3,3,3,3],
  #[211,3,205,3,3],
  #[3,212,3,3,3],
  #[213,3,3,3,3],
  #[3,214,3,3,3],
  #[215,3,3,3,3],
  #[216,3,3,3,3],
  #[217,218,78,3,3],
  #[3,219,3,3,3],
  #[3,220,3,3,3],
  #[3,147,221,3,3],
  #[3,221,3,3,3],
  #[3,222,3,3,3],
  #[3,223,3,3,3],
  #[224,3,3,3,3],
  #[225,3,3,3,3],
  #[226,3,3,3,3],
  #[227,3,3,3,359],
  #[3,82,3,3,3],
  #[3,228,3,3,3],
  #[229,3,3,3,3],
  #[230,3,3,3,3],
  #[231,3,3,3,3],
  #[3,232,3,3,3],
  #[233,3,3,3,3],
  #[3,230,3,3,3],
  #[234,3,3,3,3],
  #[3,235,3,3,3],
  #[236,3,3,3,3],
  #[3,237,3,3,3],
  #[3,238,3,3,3],
  #[239,3,3,3,359],
  #[240,3,3,3,3],
  #[3,241,3,3,3],
  #[242,3,3,3,3],
  #[222,3,3,3,3],
  #[243,3,3,3,3],
  #[3,244,3,3,3],
  #[245,3,3,3,359],
  #[246,3,3,3,3],
  #[247,3,71,3,3],
  #[3,188,3,3,3],
  #[248,3,3,3,3],
  #[3,249,3,3,3],
  #[3,187,188,3,3],
  #[3,143,144,3,3],
  #[250,3,3,3,3],
  #[251,3,129,3,3],
  #[252,3,3,3,3],
  #[3,253,3,3,3],
  #[7,3,3,3,359],
  #[253,3,3,3,3],
  #[254,3,3,3,3],
  #[255,3,256,3,3],
  #[3,257,241,3,3],
  #[258,3,3,3,3],
  #[259,3,3,3,359],
  #[260,3,256,3,3],
  #[261,3,3,3,3],
  #[3,262,263,3,3],
  #[3,263,3,3,3],
  #[91,3,3,3,3],
  #[264,3,3,3,3],
  #[3,265,3,3,3],
  #[3,182,3,3,3],
  #[266,3,3,3,3],
  #[267,3,3,3,3],
  #[268,3,3,3,3],
  #[3,269,3,3,3],
  #[270,3,3,3,3],
  #[271,3,3,3,359],
  #[272,3,3,3,3],
  #[273,3,3,3,3],
  #[3,274,3,3,3],
  #[275,3,3,3,3],
  #[186,3,3,3,3],
  #[276,3,3,3,3],
  #[3,277,3,3,3],
  #[278,3,3,3,3],
  #[3,279,3,3,3],
  #[280,3,3,3,3],
  #[249,3,3,3,3],
  #[281,3,3,3,359],
  #[282,3,3,3,3],
  #[3,3,220,3,3],
  #[283,3,3,3,3],
  #[284,3,3,3,3],
  #[285,3,205,3,3],
  #[3,286,3,3,3],
  #[3,287,188,3,3],
  #[288,3,3,3,3],
  #[289,3,290,3,3],
  #[291,3,3,3,359],
  #[3,292,263,3,3],
  #[293,3,290,3,3],
  #[3,294,3,3,3],
  #[295,3,3,3,3],
  #[3,296,3,3,3],
  #[3,297,3,3,3],
  #[298,3,3,3,3],
  #[299,3,3,3,3],
  #[300,3,3,3,3],
  #[301,3,3,3,359],
  #[3,302,3,3,3],
  #[303,3,3,3,3],
  #[3,304,3,3,3],
  #[305,3,3,3,3],
  #[3,306,3,3,3],
  #[307,3,3,3,3],
  #[296,3,3,3,3],
  #[308,3,3,3,3],
  #[3,309,3,3,3],
  #[0,3,3,3,359],
  #[310,3,3,3,3],
  #[311,3,3,3,3],
  #[3,312,3,3,3],
  #[3,313,241,3,3],
  #[314,3,3,3,3],
  #[247,3,315,3,3],
  #[3,316,306,3,3],
  #[317,3,3,3,3],
  #[293,3,315,3,3],
  #[3,318,319,3,3],
  #[3,319,3,3,3],
  #[3,320,3,3,3],
  #[321,3,3,3,3],
  #[322,3,3,3,3],
  #[3,323,3,3,3],
  #[324,3,3,3,3],
  #[3,325,3,3,3],
  #[326,3,3,3,3],
  #[327,3,3,3,3],
  #[3,328,3,3,3],
  #[3,329,3,3,3],
  #[330,3,3,3,3],
  #[312,3,3,3,3],
  #[331,3,3,3,3],
  #[332,3,3,3,3],
  #[333,3,290,3,3],
  #[3,334,3,3,3],
  #[335,3,3,3,3],
  #[336,3,315,3,3],
  #[337,95,338,3,3],
  #[3,339,3,3,3],
  #[340,3,3,3,3],
  #[3,341,3,3,3],
  #[342,3,3,3,3],
  #[343,3,3,3,3],
  #[344,3,3,3,3],
  #[345,3,3,3,3],
  #[3,346,3,3,3],
  #[347,3,3,3,3],
  #[3,348,3,3,3],
  #[341,3,3,3,3],
  #[349,3,3,3,3],
  #[349,147,221,3,3],
  #[3,350,3,3,3],
  #[3,351,3,3,3],
  #[3,352,306,3,3],
  #[353,3,3,3,359],
  #[3,318,348,3,3],
  #[354,3,3,3,3],
  #[240,348,3,3,3],
  #[3,355,3,3,3],
  #[356,3,3,3,359],
  #[357,3,3,3,3],
  #[358,3,3,3,3],
  #[10,339,3,3,359],
  #[341,219,3,3,3],
  #[336,95,338,3,3],
  #[3,3,3,3,3]]

def symbolIndex : Sym → Nat
  | .zero => 0
  | .one => 1
  | .a => 2
  | .b => 3
  | .stop => 4

def dfa : DFA 360 :=
  ⟨0,fun q s => (trans[q.val]?.getD #[])[symbolIndex s]?.getD 3,
    fun q => q.val == 359⟩

def preMask : Nat := 671191470496219375547803203799708671193398355768784784562461682529019411351232014322940993815489460935266907
def deadMask : Nat := 1845462761883135989492543502194377184881239630222944719916107168295123923908536236054790493007873812451234394
def pre : Fin 360 → Bool := fun q => preMask.testBit q.val
def dead : Fin 360 → Bool := fun q => deadMask.testBit q.val
def pairs : List (Fin 360 × Fin 360) := [
  (0,281),
  (0,291),
  (0,301),
  (10,30),
  (10,109),
  (10,220),
  (10,348),
  (14,41),
  (14,135),
  (14,239),
  (14,353),
  (20,7),
  (20,52),
  (20,160),
  (20,356),
  (21,42),
  (29,10),
  (40,14),
  (51,20),
  (64,140),
  (65,29),
  (73,312),
  (74,85),
  (82,249),
  (84,284),
  (85,164),
  (86,40),
  (87,118),
  (99,319),
  (100,144),
  (108,263),
  (110,294),
  (112,51),
  (113,144),
  (126,326),
  (127,168),
  (134,275),
  (136,304),
  (138,65),
  (139,168),
  (152,332),
  (153,191),
  (162,86),
  (163,191),
  (176,339),
  (177,212),
  (184,112),
  (185,212),
  (200,346),
  (201,232),
  (206,138),
  (207,232),
  (221,351),
  (222,249),
  (227,162),
  (241,263),
  (245,184),
  (249,296),
  (254,275),
  (259,206),
  (263,306),
  (266,284),
  (271,227),
  (275,314),
  (277,294),
  (281,245),
  (284,321),
  (286,304),
  (291,259),
  (294,328),
  (296,312),
  (301,271),
  (304,334),
  (306,319),
  (312,341),
  (314,326),
  (319,348),
  (321,332),
  (326,353),
  (328,339),
  (332,356),
  (334,346),
  (341,351)]
def cert : Cert 360 := sparseCert pre dead pairs

theorem tree0_checked : tree0.valid p0 [] [] = true := by decide +kernel
theorem tree1_checked : tree1.valid p1 [] [] = true := by decide +kernel
theorem shape0_checked : shapesOK tree0 = true := by decide +kernel
theorem shape1_checked : shapesOK tree1 = true := by decide +kernel
theorem pre_checked : preOK dfa cert = true := by decide +kernel
theorem dead_checked : deadOK dfa cert = true := by decide +kernel
theorem pair_checked : pairs.all (pairCheck dfa cert) = true := by decide +kernel
theorem good_checked : goodOK dfa cert = true :=
  sparse_goodOK dfa pre dead pairs dead_checked pair_checked
theorem leftpad_checked : dfa.next dfa.start .zero = dfa.start := by decide +kernel
theorem rightpad_checked : rightPadOK dfa = true := by decide +kernel
theorem rows0_checked : tree0.leaves.all (macroOK dfa cert) = true := by decide +kernel
theorem rows1_checked : tree1.leaves.all (macroOK dfa cert) = true := by decide +kernel

theorem init : BB6.CorrelatedBlank.Section dfa ⟨0,[],[]⟩ := by
  refine ⟨[false],[],by simp,⟨rfl,stack_blank 1,stack_refl _⟩,?_⟩
  decide +kernel

theorem p0_cover (B : Nat) : Cover (WeightedBound B) p0 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  exact BB6.Agent10F02Correlated.never_of_section p0
    (BB6.CorrelatedBlank.Section dfa) 0 ⟨0,[],[]⟩ rfl init
    (BB6.CorrelatedBlank.step dfa cert p0 tree0 tree0_checked shape0_checked
      pre_checked dead_checked good_checked rows0_checked leftpad_checked rightpad_checked) m hm

theorem p1_cover (B : Nat) : Cover (WeightedBound B) p1 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  exact BB6.Agent10F02Correlated.never_of_section p1
    (BB6.CorrelatedBlank.Section dfa) 0 ⟨0,[],[]⟩ rfl init
    (BB6.CorrelatedBlank.step dfa cert p1 tree1 tree1_checked shape1_checked
      pre_checked dead_checked good_checked rows1_checked leftpad_checked rightpad_checked) m hm

#print axioms p0_cover
#print axioms p1_cover
end BB6.Agent10F05SharedRegular
