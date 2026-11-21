module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmmmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (29359187143) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-369545951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-414052060089) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-5903531283) 25000000000)),
    .box (0, 4, 8) false ((mkRat (-123865839079) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-72849185661) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-8016492219) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-14313709361) 125000000000)),
    .box (1, 3, 8) true ((mkRat (-481982543) 4000000000)),
    .box (1, 3, 9) true ((mkRat (964794441) 25000000000)),
    .box (1, 6, 7) true ((mkRat (-20528983037) 100000000000)),
    .box (1, 6, 8) true ((mkRat (340832379) 50000000000)),
    .box (1, 7, 8) false ((mkRat (-64887937) 10000000000)),
    .box (2, 4, 8) false ((mkRat (-11075877279) 62500000000)),
    .box (2, 4, 9) false ((mkRat (11147816081) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-12752979087) 500000000000)),
    .box (2, 8, 9) true ((mkRat (42202548927) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (6391085757) 125000000000)),
    .box (4, 6, 8) true ((mkRat (9068290557) 250000000000)),
    .box (6, 8, 9) true ((mkRat (68786398221) 1000000000000)),
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 7, 8), true),
    .plucker ⟨6, 0, 2, 7, 8⟩ ((6, 7, 8), true),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true)],
   .cluster 1 7 2 6 8 9⟩

def mmmm_node_rpppmmmmmmpEndInput : Box := [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))]

def mmmm_node_rpppmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))))

def mmmm_node_rpppmmmmmmpEndSignData1 : List SignStep := (mmmm_node_rpppmmmmmmpEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmmmmpEndFacts1 : List SFact := mmmm_node_rpppmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmpEndFacts0
theorem mmmm_node_rpppmmmmmmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts0 mmmm_node_rpppmmmmmmpEndSignData1 = some mmmm_node_rpppmmmmmmpEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmpEndSignData2 : List SignStep := (mmmm_node_rpppmmmmmmpEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmmmmpEndFacts2 : List SFact := mmmm_node_rpppmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmpEndFacts1
theorem mmmm_node_rpppmmmmmmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts1 mmmm_node_rpppmmmmmmpEndSignData2 = some mmmm_node_rpppmmmmmmpEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmpEndSignData3 : List SignStep := (mmmm_node_rpppmmmmmmpEnd.signs.drop 16).take 8
def mmmm_node_rpppmmmmmmpEndFacts3 : List SFact := mmmm_node_rpppmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmpEndFacts2
theorem mmmm_node_rpppmmmmmmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts2 mmmm_node_rpppmmmmmmpEndSignData3 = some mmmm_node_rpppmmmmmmpEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmmpEndSignData4 : List SignStep := (mmmm_node_rpppmmmmmmpEnd.signs.drop 24).take 5
def mmmm_node_rpppmmmmmmpEndFacts4 : List SFact := mmmm_node_rpppmmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmpEndFacts3
theorem mmmm_node_rpppmmmmmmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts3 mmmm_node_rpppmmmmmmpEndSignData4 = some mmmm_node_rpppmmmmmmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts0 mmmm_node_rpppmmmmmmpEnd.signs = some mmmm_node_rpppmmmmmmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmmmmpEndInput mmmm_node_rpppmmmmmmpEndFacts0 (mmmm_node_rpppmmmmmmpEndSignData1 ++ (mmmm_node_rpppmmmmmmpEndSignData2 ++ (mmmm_node_rpppmmmmmmpEndSignData3 ++ (mmmm_node_rpppmmmmmmpEndSignData4)))) = some mmmm_node_rpppmmmmmmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmmmmmpEndSigns1_checked, mmmm_node_rpppmmmmmmpEndSigns2_checked, mmmm_node_rpppmmmmmmpEndSigns3_checked, mmmm_node_rpppmmmmmmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmmmmpEnd_checked : mmmm_node_rpppmmmmmmpEnd.check .mmmm mmmm_node_rpppmmmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rpppmmmmmmpEndSigns_checked
  decide +kernel

def mmmm_node_rpppmmmmmmp : Branch :=
  .geometry mmmm_node_rpppmmmmmmpEnd

theorem mmmm_node_rpppmmmmmmp_checked : mmmm_node_rpppmmmmmmp.check .mmmm [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true := by
  change mmmm_node_rpppmmmmmmpEnd.check .mmmm mmmm_node_rpppmmmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true
  rw [mmmm_node_rpppmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
