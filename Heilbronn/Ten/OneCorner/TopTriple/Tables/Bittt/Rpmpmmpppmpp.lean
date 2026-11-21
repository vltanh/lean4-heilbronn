module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-6998850643) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-929224241) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-17951834053) 125000000000)),
    .box (0, 4, 6) false ((mkRat (28683041) 312500000)),
    .box (0, 4, 9) false ((mkRat (-15663711441) 125000000000)),
    .box (1, 2, 9) true ((mkRat (43491363003) 500000000000)),
    .box (1, 5, 7) true ((mkRat (36054735821) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-75237858873) 500000000000)),
    .box (1, 6, 8) true ((mkRat (1848086991) 20000000000)),
    .box (1, 8, 9) false ((mkRat (26009219513) 500000000000)),
    .box (2, 5, 7) false ((mkRat (22295179) 500000000)),
    .box (3, 4, 5) true ((mkRat (5285940213) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-119322849) 4000000000)),
    .box (4, 5, 7) true ((mkRat (2201979663) 31250000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (165155929377) 250000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 0 3 8 9 5 6⟩

def bittt_node_rpmpmmpppmppEndInput : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]

def bittt_node_rpmpmmpppmppEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmppEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmppEndFacts1 : List SFact := bittt_node_rpmpmmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts0
theorem bittt_node_rpmpmmpppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts0 bittt_node_rpmpmmpppmppEndSignData1 = some bittt_node_rpmpmmpppmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmppEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmppEndFacts2 : List SFact := bittt_node_rpmpmmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts1
theorem bittt_node_rpmpmmpppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts1 bittt_node_rpmpmmpppmppEndSignData2 = some bittt_node_rpmpmmpppmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmppEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmppEndFacts3 : List SFact := bittt_node_rpmpmmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts2
theorem bittt_node_rpmpmmpppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts2 bittt_node_rpmpmmpppmppEndSignData3 = some bittt_node_rpmpmmpppmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmppEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmppEndFacts4 : List SFact := bittt_node_rpmpmmpppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts3
theorem bittt_node_rpmpmmpppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts3 bittt_node_rpmpmmpppmppEndSignData4 = some bittt_node_rpmpmmpppmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmppEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmppEndFacts5 : List SFact := bittt_node_rpmpmmpppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts4
theorem bittt_node_rpmpmmpppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts4 bittt_node_rpmpmmpppmppEndSignData5 = some bittt_node_rpmpmmpppmppEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmppEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmppEnd.signs.drop 40).take 2
def bittt_node_rpmpmmpppmppEndFacts6 : List SFact := bittt_node_rpmpmmpppmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmppEndFacts5
theorem bittt_node_rpmpmmpppmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts5 bittt_node_rpmpmmpppmppEndSignData6 = some bittt_node_rpmpmmpppmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts0 bittt_node_rpmpmmpppmppEnd.signs = some bittt_node_rpmpmmpppmppEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmppEndSignData1 ++ (bittt_node_rpmpmmpppmppEndSignData2 ++ (bittt_node_rpmpmmpppmppEndSignData3 ++ (bittt_node_rpmpmmpppmppEndSignData4 ++ (bittt_node_rpmpmmpppmppEndSignData5 ++ (bittt_node_rpmpmmpppmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmppEndInput bittt_node_rpmpmmpppmppEndFacts0 steps = some bittt_node_rpmpmmpppmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmppEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmppEndSigns5_checked (bittt_node_rpmpmmpppmppEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmppEnd_checked : bittt_node_rpmpmmpppmppEnd.check .bittt bittt_node_rpmpmmpppmppEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmpppmppEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpppmpp : Branch :=
  .geometry bittt_node_rpmpmmpppmppEnd

theorem bittt_node_rpmpmmpppmpp_checked : bittt_node_rpmpmmpppmpp.check .bittt [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmpmmpppmppEnd.check .bittt bittt_node_rpmpmmpppmppEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmpmmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
