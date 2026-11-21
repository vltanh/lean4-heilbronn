module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4484237503) 45350000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-20919550969) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (332675365663) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 4 7 0 5 6 9⟩

def bittt_node_rpmpmmpmppEndInput : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))]

def bittt_node_rpmpmmpmppEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmppEndSignData1 : List SignStep := (bittt_node_rpmpmmpmppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmppEndFacts1 : List SFact := bittt_node_rpmpmmpmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmppEndFacts0
theorem bittt_node_rpmpmmpmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts0 bittt_node_rpmpmmpmppEndSignData1 = some bittt_node_rpmpmmpmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmppEndSignData2 : List SignStep := (bittt_node_rpmpmmpmppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmppEndFacts2 : List SFact := bittt_node_rpmpmmpmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmppEndFacts1
theorem bittt_node_rpmpmmpmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts1 bittt_node_rpmpmmpmppEndSignData2 = some bittt_node_rpmpmmpmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmppEndSignData3 : List SignStep := (bittt_node_rpmpmmpmppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmppEndFacts3 : List SFact := bittt_node_rpmpmmpmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmppEndFacts2
theorem bittt_node_rpmpmmpmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts2 bittt_node_rpmpmmpmppEndSignData3 = some bittt_node_rpmpmmpmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmppEndSignData4 : List SignStep := (bittt_node_rpmpmmpmppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmppEndFacts4 : List SFact := bittt_node_rpmpmmpmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmppEndFacts3
theorem bittt_node_rpmpmmpmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts3 bittt_node_rpmpmmpmppEndSignData4 = some bittt_node_rpmpmmpmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmppEndSignData5 : List SignStep := (bittt_node_rpmpmmpmppEnd.signs.drop 32).take 7
def bittt_node_rpmpmmpmppEndFacts5 : List SFact := bittt_node_rpmpmmpmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmppEndFacts4
theorem bittt_node_rpmpmmpmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts4 bittt_node_rpmpmmpmppEndSignData5 = some bittt_node_rpmpmmpmppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts0 bittt_node_rpmpmmpmppEnd.signs = some bittt_node_rpmpmmpmppEndFacts5 := by
  let chunks := bittt_node_rpmpmmpmppEndSignData1 ++ (bittt_node_rpmpmmpmppEndSignData2 ++ (bittt_node_rpmpmmpmppEndSignData3 ++ (bittt_node_rpmpmmpmppEndSignData4 ++ (bittt_node_rpmpmmpmppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmppEndInput bittt_node_rpmpmmpmppEndFacts0 steps = some bittt_node_rpmpmmpmppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmppEndSigns4_checked (bittt_node_rpmpmmpmppEndSigns5_checked)))))

theorem bittt_node_rpmpmmpmppEnd_checked : bittt_node_rpmpmmpmppEnd.check .bittt bittt_node_rpmpmmpmppEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmpmppEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpmpp : Branch :=
  .geometry bittt_node_rpmpmmpmppEnd

theorem bittt_node_rpmpmmpmpp_checked : bittt_node_rpmpmmpmpp.check .bittt [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))] (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmpmppEnd.check .bittt bittt_node_rpmpmmpmppEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmpmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
