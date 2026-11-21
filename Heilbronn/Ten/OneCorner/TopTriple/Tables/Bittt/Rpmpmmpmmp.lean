module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-54138185861) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2068947043) 56687500000)),
    .box (0, 4, 5) false ((mkRat (92748933) 3125000000)),
    .box (0, 4, 6) false ((mkRat (138675949) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-2941207361) 6250000000)),
    .box (1, 2, 9) true ((mkRat (-24106033457) 250000000000)),
    .box (2, 4, 9) false ((mkRat (517879103) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-3821757881) 100000000000)),
    .box (2, 6, 8) false ((mkRat (1104186809) 25000000000)),
    .box (2, 6, 9) false ((mkRat (7482643011) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-377939947161) 18140000000000)),
    .box (3, 6, 8) false ((mkRat (5293230346973) 181400000000000)),
    .box (4, 5, 7) true ((mkRat (-3651266519) 500000000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (77125112247) 125000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((0, 5, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨9, 0, 2, 5, 6⟩ ((0, 6, 9), false)],
   .cluster 0 4 7 9 5 6⟩

def bittt_node_rpmpmmpmmpEndInput : Box := [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]

def bittt_node_rpmpmmpmmpEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmmpEndFacts1 : List SFact := bittt_node_rpmpmmpmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmpEndFacts0
theorem bittt_node_rpmpmmpmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts0 bittt_node_rpmpmmpmmpEndSignData1 = some bittt_node_rpmpmmpmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmmpEndFacts2 : List SFact := bittt_node_rpmpmmpmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmpEndFacts1
theorem bittt_node_rpmpmmpmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts1 bittt_node_rpmpmmpmmpEndSignData2 = some bittt_node_rpmpmmpmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmmpEndFacts3 : List SFact := bittt_node_rpmpmmpmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmpEndFacts2
theorem bittt_node_rpmpmmpmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts2 bittt_node_rpmpmmpmmpEndSignData3 = some bittt_node_rpmpmmpmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmmpEndFacts4 : List SFact := bittt_node_rpmpmmpmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmpEndFacts3
theorem bittt_node_rpmpmmpmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts3 bittt_node_rpmpmmpmmpEndSignData4 = some bittt_node_rpmpmmpmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpmmpEnd.signs.drop 32).take 7
def bittt_node_rpmpmmpmmpEndFacts5 : List SFact := bittt_node_rpmpmmpmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmpEndFacts4
theorem bittt_node_rpmpmmpmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts4 bittt_node_rpmpmmpmmpEndSignData5 = some bittt_node_rpmpmmpmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts0 bittt_node_rpmpmmpmmpEnd.signs = some bittt_node_rpmpmmpmmpEndFacts5 := by
  let chunks := bittt_node_rpmpmmpmmpEndSignData1 ++ (bittt_node_rpmpmmpmmpEndSignData2 ++ (bittt_node_rpmpmmpmmpEndSignData3 ++ (bittt_node_rpmpmmpmmpEndSignData4 ++ (bittt_node_rpmpmmpmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmpEndInput bittt_node_rpmpmmpmmpEndFacts0 steps = some bittt_node_rpmpmmpmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmmpEndSigns4_checked (bittt_node_rpmpmmpmmpEndSigns5_checked)))))

theorem bittt_node_rpmpmmpmmpEnd_checked : bittt_node_rpmpmmpmmpEnd.check .bittt bittt_node_rpmpmmpmmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmpmmpEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpmmp : Branch :=
  .geometry bittt_node_rpmpmmpmmpEnd

theorem bittt_node_rpmpmmpmmp_checked : bittt_node_rpmpmmpmmp.check .bittt [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmpmmpEnd.check .bittt bittt_node_rpmpmmpmmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
