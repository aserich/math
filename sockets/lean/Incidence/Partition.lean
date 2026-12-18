module
public import Incidence.IntervalTree

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


def leftNoise : ℕ := 499730725201000
/-- Split the indicated orbit after n contraction steps. Leaves give either
a contradictory coordinate, the decoding criterion or a sign test. -/
def partition : Certificate :=
  (.cut 5 9 471603828041031
    (.cut 5 1 460950501779223
      (.cut 5 12 238720053705374
        (.cut 5 7 236418316054658
          (.cut 5 1 230475250889611
            (.cut 5 6 166569596095820
              (.cut 5 7 118209158027329
                (.cut 5 7 12722213286571 (.small 1) (.void 1 7))
                (.void 4 7))
              (.cut 5 10 136379240473233
                (.void 1 6)
                (.cut 5 12 214042831171405 (.negative 1) (.negative 1))))
            (.cut 5 6 203530287288731
              (.void 3 1)
              (.cut 5 3 206143338503133
                (.cut 5 10 183884805037564 (.void 1 1) (.void 1 7))
                (.void 1 12))))
          (.cut 5 1 230483011107208
            (.cut 5 6 190125334696578
              (.cut 5 10 141136589252489
                (.void 5 7)
                (.cut 5 12 174080798153127
                  (.void 5 10)
                  (.cut 5 12 206400425929250 (.void 2 10) (.void 3 10))))
              (.cut 5 10 222795138465010
                (.cut 5 1 99891814497647
                  (.cut 5 10 152002121728039 (.void 1 6) (.void 5 6))
                  (.cut 5 10 163161325036299
                    (.void 1 6)
                    (.cut 5 7 297432469564068 (.void 3 1) (.negative 4))))
                (.void 3 12)))
            (.cut 5 9 228487395565101
              (.cut 5 3 211025445221169
                (.cut 5 6 173582742545422
                  (.void 2 1)
                  (.cut 5 10 209024015425433 (.void 2 1) (.void 3 12)))
                (.void 1 12))
              (.cut 5 3 226101572702582
                (.cut 5 10 226878025008966 (.void 3 9) (.void 2 12))
                (.void 1 12)))))
        (.cut 5 7 242820762121177
          (.cut 5 1 230499309366737
            (.cut 5 6 215710761594731
              (.cut 5 7 126755575159835 (.void 3 12) (.void 4 12))
              (.cut 5 10 204609580777855
                (.cut 5 10 143897855631818 (.void 1 6) (.void 3 7))
                (.void 1 7)))
            (.cut 5 3 216403728942709
              (.cut 5 6 210336656787847
                (.void 1 1)
                (.cut 5 10 203298939895001 (.void 2 1) (.void 1 7)))
              (.void 4 7)))
          (.cut 5 9 238123378454765
            (.cut 5 1 235422351341430
              (.cut 5 6 243670312250816
                (.cut 5 10 202659490710364
                  (.cut 5 6 157449936710390
                    (.void 2 12)
                    (.cut 5 10 148269249379884
                      (.void 3 12)
                      (.cut 5 1 79589843488512
                        (.cut 5 7 275896032654560 (.void 3 12) (.void 4 12))
                        (.cut 5 7 281616663848361
                          (.cut 5 7 264362876233015 (.void 1 1) (.void 1 1))
                          (.cut 5 6 189366299206747
                            (.void 4 1)
                            (.cut 5 10 173108741743208 (.negative 2) (.negative 5)))))))
                  (.cut 5 1 163704432707122
                    (.cut 5 10 252633108648411
                      (.cut 5 1 137301127131346
                        (.cut 5 10 227646299679387
                          (.cut 5 12 291204272914205
                            (.cut 5 7 329118761706743
                              (.cut 5 10 215152895194875 (.negative 0) (.negative 0))
                              (.negative 3))
                            (.negative 4))
                          (.negative 2))
                        (.cut 5 10 230249179452834 (.negative 3) (.void 1 6)))
                      (.void 1 6))
                    (.cut 5 10 268814447798558 (.void 3 6) (.void 1 6))))
                (.cut 5 10 272453162666519
                  (.cut 5 9 153424462049932
                    (.cut 5 1 177431928307854
                      (.cut 5 12 338678908343199 (.void 3 1) (.void 2 1))
                      (.cut 5 3 177998961150086 (.void 2 10) (.void 1 10)))
                    (.cut 5 3 168621289355998 (.void 4 10) (.void 2 10)))
                  (.void 5 1)))
              (.cut 5 3 239912121695214
                (.cut 5 6 242398280393458
                  (.cut 5 10 213145664185404
                    (.void 2 1)
                    (.cut 5 10 289153293659569 (.void 1 6) (.void 1 6)))
                  (.cut 5 1 348186426560326
                    (.cut 5 6 340718828164153 (.void 3 6) (.void 3 3))
                    (.void 5 3)))
                (.cut 5 3 347769119128533 (.void 1 9) (.void 1 9))))
            (.cut 5 3 254602874555906
              (.cut 5 1 286515370083343
                (.cut 5 10 355379530298479 (.void 1 1) (.void 1 1))
                (.void 5 3))
              (.cut 5 9 393900879774706 (.void 1 1) (.void 1 1))))))
      (.cut 5 3 442079080526050
        (.cut 5 7 238086075398160
          (.cut 5 12 236852489729012
            (.cut 5 9 235801914020515
              (.cut 5 3 214570083533588 (.void 1 1) (.void 1 12))
              (.cut 5 3 223070296770755 (.void 1 1) (.void 1 12)))
            (.cut 5 9 235881753054533
              (.cut 5 3 221392687720314 (.void 1 1) (.void 4 7))
              (.cut 5 3 244010950739786 (.void 1 7) (.void 1 7))))
          (.cut 5 12 237129443390394
            (.cut 5 9 239418204391329
              (.cut 5 3 221129213766761 (.void 2 1) (.void 1 12))
              (.cut 5 3 230324813449790 (.void 5 1) (.void 1 12)))
            (.cut 5 9 249072437270162
              (.cut 5 3 241803316513566
                (.cut 5 6 253246560870251
                  (.void 1 1)
                  (.cut 5 6 348520786305490 (.void 1 3) (.void 1 3)))
                (.void 4 9))
              (.cut 5 3 292789770860843 (.void 3 3) (.void 5 3)))))
        (.cut 5 3 662905626448164 (.void 1 9) (.void 1 9))))
    (.cut 5 1 500591619696086
      (.cut 5 3 410771380114293 (.void 1 1) (.void 1 1))
      (.cut 5 9 712647093678795
        (.void 4 9)
        (.cut 5 9 872711021664466 (.void 2 9) (.negative 44)))))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem partition_valid :
    test leftNoise partition (fun _ => 0) (fun _ => Q) = true := by decide +kernel

theorem excluded : F (readQ leftNoise) ≤ 0 :=
  upper_entropy (by decide) (by unfold readQ; exact div_pos (by norm_num [leftNoise]) denom)
    partition partition_valid
end Codes.BEC.AR4JA

