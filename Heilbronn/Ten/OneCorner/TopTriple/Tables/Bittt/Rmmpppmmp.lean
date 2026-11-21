module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 1, 4, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   .cluster 3 7 0 5 6 9⟩

def bittt_node_rmmpppmmpEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmpppmmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppmmpEndSignData1 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 0).take 8
def bittt_node_rmmpppmmpEndFacts1 : List SFact := bittt_node_rmmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts0
theorem bittt_node_rmmpppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts0 bittt_node_rmmpppmmpEndSignData1 = some bittt_node_rmmpppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmpppmmpEndSignData2 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 8).take 8
def bittt_node_rmmpppmmpEndFacts2 : List SFact := bittt_node_rmmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts1
theorem bittt_node_rmmpppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts1 bittt_node_rmmpppmmpEndSignData2 = some bittt_node_rmmpppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmpppmmpEndSignData3 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 16).take 8
def bittt_node_rmmpppmmpEndFacts3 : List SFact := bittt_node_rmmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts2
theorem bittt_node_rmmpppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts2 bittt_node_rmmpppmmpEndSignData3 = some bittt_node_rmmpppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmpppmmpEndSignData4 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 24).take 8
def bittt_node_rmmpppmmpEndFacts4 : List SFact := bittt_node_rmmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts3
theorem bittt_node_rmmpppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts3 bittt_node_rmmpppmmpEndSignData4 = some bittt_node_rmmpppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmpppmmpEndSignData5 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 32).take 8
def bittt_node_rmmpppmmpEndFacts5 : List SFact := bittt_node_rmmpppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts4
theorem bittt_node_rmmpppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts4 bittt_node_rmmpppmmpEndSignData5 = some bittt_node_rmmpppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmmpppmmpEndSignData6 : List SignStep := (bittt_node_rmmpppmmpEnd.signs.drop 40).take 3
def bittt_node_rmmpppmmpEndFacts6 : List SFact := bittt_node_rmmpppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmpEndFacts5
theorem bittt_node_rmmpppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts5 bittt_node_rmmpppmmpEndSignData6 = some bittt_node_rmmpppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts0 bittt_node_rmmpppmmpEnd.signs = some bittt_node_rmmpppmmpEndFacts6 := by
  let chunks := bittt_node_rmmpppmmpEndSignData1 ++ (bittt_node_rmmpppmmpEndSignData2 ++ (bittt_node_rmmpppmmpEndSignData3 ++ (bittt_node_rmmpppmmpEndSignData4 ++ (bittt_node_rmmpppmmpEndSignData5 ++ (bittt_node_rmmpppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppmmpEndInput bittt_node_rmmpppmmpEndFacts0 steps = some bittt_node_rmmpppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpppmmpEndSigns1_checked (replaySigns_compose bittt_node_rmmpppmmpEndSigns2_checked (replaySigns_compose bittt_node_rmmpppmmpEndSigns3_checked (replaySigns_compose bittt_node_rmmpppmmpEndSigns4_checked (replaySigns_compose bittt_node_rmmpppmmpEndSigns5_checked (bittt_node_rmmpppmmpEndSigns6_checked))))))

theorem bittt_node_rmmpppmmpEnd_checked : bittt_node_rmmpppmmpEnd.check .bittt bittt_node_rmmpppmmpEndInput (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmpppmmpEndSigns_checked
  decide +kernel

def bittt_node_rmmpppmmp : Branch :=
  .geometry bittt_node_rmmpppmmpEnd

theorem bittt_node_rmmpppmmp_checked : bittt_node_rmmpppmmp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpppmmpEnd.check .bittt bittt_node_rmmpppmmpEndInput (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
