module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmpmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-7077024101) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-32726200543) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-12494515603) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-16197534353) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (3528144969) 50000000000)),
    .box (1, 5, 7) true ((mkRat (8203621839) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-18768589103) 200000000000)),
    .box (1, 5, 9) true ((mkRat (15236067913) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-90611453957) 500000000000)),
    .box (1, 8, 9) false ((mkRat (1246234741) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-3995298057) 100000000000)),
    .box (2, 5, 8) false ((mkRat (-49730318851) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (35914947769) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-104862487583) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-35578257841) 200000000000)),
    .box (3, 6, 8) false ((mkRat (18002752341) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-496547821) 12500000000)),
    .box (4, 5, 9) true ((mkRat (5117070539) 125000000000)),
    .box (5, 6, 7) true ((mkRat (1527136253) 31250000000)),
    .box (5, 6, 8) true ((mkRat (15236827181) 500000000000)),
    .box (5, 6, 9) true ((mkRat (44748660679) 500000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (1357605359) 5000000000)),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .capacity ⟨(0, 7, 8), [5, 6], 9, ((0, 7, 9), false)⟩ true ((mkRat (5118146579) 6250000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
   .cluster 0 8 3 9 5 6⟩

def bittt_node_rmpppmmpmmEndInput : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))]

def bittt_node_rmpppmmpmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpmmEndSignData1 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmpmmEndFacts1 : List SFact := bittt_node_rmpppmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts0
theorem bittt_node_rmpppmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts0 bittt_node_rmpppmmpmmEndSignData1 = some bittt_node_rmpppmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmpmmEndSignData2 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmpmmEndFacts2 : List SFact := bittt_node_rmpppmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts1
theorem bittt_node_rmpppmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts1 bittt_node_rmpppmmpmmEndSignData2 = some bittt_node_rmpppmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmpmmEndSignData3 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmpmmEndFacts3 : List SFact := bittt_node_rmpppmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts2
theorem bittt_node_rmpppmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts2 bittt_node_rmpppmmpmmEndSignData3 = some bittt_node_rmpppmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmpmmEndSignData4 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmpmmEndFacts4 : List SFact := bittt_node_rmpppmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts3
theorem bittt_node_rmpppmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts3 bittt_node_rmpppmmpmmEndSignData4 = some bittt_node_rmpppmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmpmmEndSignData5 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmpmmEndFacts5 : List SFact := bittt_node_rmpppmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts4
theorem bittt_node_rmpppmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts4 bittt_node_rmpppmmpmmEndSignData5 = some bittt_node_rmpppmmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmpmmEndSignData6 : List SignStep := (bittt_node_rmpppmmpmmEnd.signs.drop 40).take 5
def bittt_node_rmpppmmpmmEndFacts6 : List SFact := bittt_node_rmpppmmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmmEndFacts5
theorem bittt_node_rmpppmmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts5 bittt_node_rmpppmmpmmEndSignData6 = some bittt_node_rmpppmmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts0 bittt_node_rmpppmmpmmEnd.signs = some bittt_node_rmpppmmpmmEndFacts6 := by
  let chunks := bittt_node_rmpppmmpmmEndSignData1 ++ (bittt_node_rmpppmmpmmEndSignData2 ++ (bittt_node_rmpppmmpmmEndSignData3 ++ (bittt_node_rmpppmmpmmEndSignData4 ++ (bittt_node_rmpppmmpmmEndSignData5 ++ (bittt_node_rmpppmmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmmEndInput bittt_node_rmpppmmpmmEndFacts0 steps = some bittt_node_rmpppmmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmpmmEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmpmmEndSigns5_checked (bittt_node_rmpppmmpmmEndSigns6_checked))))))

theorem bittt_node_rmpppmmpmmEnd_checked : bittt_node_rmpppmmpmmEnd.check .bittt bittt_node_rmpppmmpmmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpppmmpmmEndSigns_checked
  decide +kernel

def bittt_node_rmpppmmpmm : Branch :=
  .geometry bittt_node_rmpppmmpmmEnd

theorem bittt_node_rmpppmmpmm_checked : bittt_node_rmpppmmpmm.check .bittt [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmpppmmpmmEnd.check .bittt bittt_node_rmpppmmpmmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmpppmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
