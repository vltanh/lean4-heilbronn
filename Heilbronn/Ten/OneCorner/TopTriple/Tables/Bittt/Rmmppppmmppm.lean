module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (120408769) 1417187500)),
    .box (0, 3, 9) true ((mkRat (-92729424009) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-1209139091) 9070000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (45312340933) 500000000000)),
    .box (4, 5, 7) true ((mkRat (55643518961) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (16411785669) 25000000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true)],
   .cluster 0 7 4 9 5 6⟩

def bittt_node_rmmppppmmppmEndInput : Box := [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (32323) 50000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (907) 1000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppmEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppppmmppmEndSignData1 : List SignStep := (bittt_node_rmmppppmmppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmppmEndFacts1 : List SFact := bittt_node_rmmppppmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppmEndFacts0
theorem bittt_node_rmmppppmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts0 bittt_node_rmmppppmmppmEndSignData1 = some bittt_node_rmmppppmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmppmEndSignData2 : List SignStep := (bittt_node_rmmppppmmppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmppmEndFacts2 : List SFact := bittt_node_rmmppppmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppmEndFacts1
theorem bittt_node_rmmppppmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts1 bittt_node_rmmppppmmppmEndSignData2 = some bittt_node_rmmppppmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmppmEndSignData3 : List SignStep := (bittt_node_rmmppppmmppmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmppmEndFacts3 : List SFact := bittt_node_rmmppppmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppmEndFacts2
theorem bittt_node_rmmppppmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts2 bittt_node_rmmppppmmppmEndSignData3 = some bittt_node_rmmppppmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmppmEndSignData4 : List SignStep := (bittt_node_rmmppppmmppmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmppmEndFacts4 : List SFact := bittt_node_rmmppppmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppmEndFacts3
theorem bittt_node_rmmppppmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts3 bittt_node_rmmppppmmppmEndSignData4 = some bittt_node_rmmppppmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmppmEndSignData5 : List SignStep := (bittt_node_rmmppppmmppmEnd.signs.drop 32).take 5
def bittt_node_rmmppppmmppmEndFacts5 : List SFact := bittt_node_rmmppppmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppmEndFacts4
theorem bittt_node_rmmppppmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts4 bittt_node_rmmppppmmppmEndSignData5 = some bittt_node_rmmppppmmppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts0 bittt_node_rmmppppmmppmEnd.signs = some bittt_node_rmmppppmmppmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmppmEndSignData1 ++ (bittt_node_rmmppppmmppmEndSignData2 ++ (bittt_node_rmmppppmmppmEndSignData3 ++ (bittt_node_rmmppppmmppmEndSignData4 ++ (bittt_node_rmmppppmmppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppmEndInput bittt_node_rmmppppmmppmEndFacts0 steps = some bittt_node_rmmppppmmppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmppmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmppmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmppmEndSigns4_checked (bittt_node_rmmppppmmppmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmppmEnd_checked : bittt_node_rmmppppmmppmEnd.check .bittt bittt_node_rmmppppmmppmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmppmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmppm : Branch :=
  .geometry bittt_node_rmmppppmmppmEnd

theorem bittt_node_rmmppppmmppm_checked : bittt_node_rmmppppmmppm.check .bittt [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (32323) 50000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (907) 1000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rmmppppmmppmEnd.check .bittt bittt_node_rmmppppmmppmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmppppmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
