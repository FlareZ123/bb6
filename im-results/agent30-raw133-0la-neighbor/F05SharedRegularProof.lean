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

/-- Each column is a base-512 natural number. Its q-th digit
is exactly the old transition at state q. Kernel Nat division avoids
rebuilding a 360-row array on every transition. -/
set_option exponentiation.threshold 20000
def packedColumn : Sym → Nat
  | .zero => 15527672691895384268810852098462189345895030012388172677357176274212950644432731584161147236528233788378502811582106045459345885967892873190520219242470559768721688392473530618045831214546689977201597302457746832808035853596074796517104141182116522921367786335319819146657043261882640305631296884630350178184198062963034301843709441430206759951103093242693159474339637751480649279270630769036004739501386973736916764210139697996913817497560284878718652988584243789175091167811323412835955990024246866280132239678796981923938898492074061515584720313625650119673732730245808408707902684566607226936824114483825675121940776807998212972239612657679131400393026725256962078335971000546316439100471816240469568476904650341872469161145503442382296695664752331330414590430997268101228469337469156266796415695313810366034125398601468167385017668348058708232848823369709602683923541698436235830591523012893012273584220872865749576409726938052670273952635283298535244635007966929749504
  | .one => 13527396341242317096795455999032307690364161840302470295944886519158528663065965238051752401317301105356991587632741441306318753405878887414912273775385179362192272373686388338273303073481239701297476636900157875723037002930958656645055896888220286462931763589709872114544328014694695279939048108524399330567019595307192155514931792401661021407421684212528394038476109996849470696401797964660939417923565280421223609643579024402795336687386541517043248309245256730727648256787553265318744075945592172985343392318350341595928301665792253998126526794230246472843734657922201590673025249374360655449820848448775985821437640515777165356508198958535130585636288275036313816578296038070678598172994431136081037684479651400950231003381166244168101433075158917587613421334628547396025044220415955573459397483995102443147330235106380848436265400802083226160204646767586022141884418931074538126717803606760166424696368712667480995405883134157304511066846573422159482218629483985635329
  | .a => 15538782093570571322314277576572122202022527908132634460389320211004641008128236200991881700128405163285104589823673099464319648855367582992088075539384800959052300366635175571046475669551559409990784778546545810508234875552914512730555095621263729039833228277695567115648780195315565841169316043820176239268709315229918083237959370827393300116009435251869775672850603077162354688594698850096432146051953356652875852071360159819871269314916856909172832490047432457806264269549262172716569694864918383780419331864229741621665713710950791672071840094064092764332587509444197240939828110733201015982470291623968005535148198410804326407905217029871569061937654583877824917476603350138817883099575746513733460969049964476303824640361861017832006078264171637377548340088246834434529997019878209246369155762952086458087840254089814612038374599557313420616654609802736242863804129466619321513896130037054399918353178765402181389621492081090330632145025470175898309225740675928819202
  | .b => 12761046931509039152552911041301387902098568227079736112439583985724550056820981348457167254964630153667661924718385557000630779749804679784959884957444420537634417929441945908717355584547954012760166929147795379008645070579064569387988466139556767677858626766281943084753919185653004166645150027597619039756184328634729497416701330807573257180146545270517485442362772711585167087155365994884887472191945233989126031913235635564981152494353181637222064651924338674094135987071666551642718370238862074427551351782240332516527283842232307330889236997316008854359653569051301985218401709001246085619944432433543536573998619172330267342532968258991817595379853305692346727603625754736931836435113651165240509598380554261643352668840469794553870838240466478776414965053670922714866878588073073070378159228160273538190066613385829842098984669569763082422292722224983636448304439246058747103293199525938097979783984823398318422105827745650904417231119144083981916794981917712451075
  | .stop => 12761058191968427334197023852018744145600746820582241154442461057790331644536390173977449131576078284040421871780643459298779946179862331495925159001849456173906373289320704590283144640472982918274311697289397408495953549220411925444503733112235449299463366131049590685134378961595223649701449802058774558862468207809302523324131786224967846431012562174075255037968702787207772711957637014632843563311549338821788508462304621105625881713096820956984026447178652164446262064621982299586535261834909784628560249195628099290212392708729229510787936392314515336954136471106610147089642877244405925300443833527230571304694452830432146570883320284427198743653667129260951367504119602880757759188340858310774882946949367051931244710274019555759345987569022774316478244359367520859802092935628704560542865478530570950997202909858044931734349677374333747656479232595921886305491279663001460929081187468084014156703058577331100151876621287346479718027250052669004358421266125666649959

def dfa : DFA 360 :=
  ⟨0,fun q s => Fin.ofNat 360 ((packedColumn s / (2^(9*q.val))) % 512),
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
