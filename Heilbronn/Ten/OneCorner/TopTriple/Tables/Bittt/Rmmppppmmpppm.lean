module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmpppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmpppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (1869903593) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-9372850931) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-7875590493) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (17901545357) 250000000000)),
    .box (4, 5, 7) true ((mkRat (14378954723) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (16394660897) 25000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
   .cluster 0 3 8 9 5 6⟩

def bittt_node_rmmppppmmpppmEndInput : Box := [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpppmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmpppmEndSignData1 : List SignStep := (bittt_node_rmmppppmmpppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmpppmEndFacts1 : List SFact := bittt_node_rmmppppmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppmEndFacts0
theorem bittt_node_rmmppppmmpppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts0 bittt_node_rmmppppmmpppmEndSignData1 = some bittt_node_rmmppppmmpppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppmEndSignData2 : List SignStep := (bittt_node_rmmppppmmpppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmpppmEndFacts2 : List SFact := bittt_node_rmmppppmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppmEndFacts1
theorem bittt_node_rmmppppmmpppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts1 bittt_node_rmmppppmmpppmEndSignData2 = some bittt_node_rmmppppmmpppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppmEndSignData3 : List SignStep := (bittt_node_rmmppppmmpppmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmpppmEndFacts3 : List SFact := bittt_node_rmmppppmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppmEndFacts2
theorem bittt_node_rmmppppmmpppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts2 bittt_node_rmmppppmmpppmEndSignData3 = some bittt_node_rmmppppmmpppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppmEndSignData4 : List SignStep := (bittt_node_rmmppppmmpppmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmpppmEndFacts4 : List SFact := bittt_node_rmmppppmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppmEndFacts3
theorem bittt_node_rmmppppmmpppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts3 bittt_node_rmmppppmmpppmEndSignData4 = some bittt_node_rmmppppmmpppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppmEndSignData5 : List SignStep := (bittt_node_rmmppppmmpppmEnd.signs.drop 32).take 5
def bittt_node_rmmppppmmpppmEndFacts5 : List SFact := bittt_node_rmmppppmmpppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppmEndFacts4
theorem bittt_node_rmmppppmmpppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts4 bittt_node_rmmppppmmpppmEndSignData5 = some bittt_node_rmmppppmmpppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts0 bittt_node_rmmppppmmpppmEnd.signs = some bittt_node_rmmppppmmpppmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmpppmEndSignData1 ++ (bittt_node_rmmppppmmpppmEndSignData2 ++ (bittt_node_rmmppppmmpppmEndSignData3 ++ (bittt_node_rmmppppmmpppmEndSignData4 ++ (bittt_node_rmmppppmmpppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppmEndInput bittt_node_rmmppppmmpppmEndFacts0 steps = some bittt_node_rmmppppmmpppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmpppmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmpppmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmpppmEndSigns4_checked (bittt_node_rmmppppmmpppmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmpppmEnd_checked : bittt_node_rmmppppmmpppmEnd.check .bittt bittt_node_rmmppppmmpppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmpppmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmpppm : Branch :=
  .geometry bittt_node_rmmppppmmpppmEnd

theorem bittt_node_rmmppppmmpppm_checked : bittt_node_rmmppppmmpppm.check .bittt [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmmppppmmpppmEnd.check .bittt bittt_node_rmmppppmmpppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppppmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
