module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 8, ((1, 7, 8), false)⟩ false ((mkRat (136074867739) 250000000000)),
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (136074867739) 250000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), false),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), true)],
   .plucker ⟨6, 0, 1, 3, 9⟩⟩

def mmmm_node_rmmppmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmppmEndSignData1 : List SignStep := (mmmm_node_rmmppmEnd.signs.drop 0).take 8
def mmmm_node_rmmppmEndFacts1 : List SFact := mmmm_node_rmmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppmEndFacts0
theorem mmmm_node_rmmppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts0 mmmm_node_rmmppmEndSignData1 = some mmmm_node_rmmppmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmppmEndSignData2 : List SignStep := (mmmm_node_rmmppmEnd.signs.drop 8).take 8
def mmmm_node_rmmppmEndFacts2 : List SFact := mmmm_node_rmmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppmEndFacts1
theorem mmmm_node_rmmppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts1 mmmm_node_rmmppmEndSignData2 = some mmmm_node_rmmppmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmppmEndSignData3 : List SignStep := (mmmm_node_rmmppmEnd.signs.drop 16).take 8
def mmmm_node_rmmppmEndFacts3 : List SFact := mmmm_node_rmmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppmEndFacts2
theorem mmmm_node_rmmppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts2 mmmm_node_rmmppmEndSignData3 = some mmmm_node_rmmppmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmppmEndSignData4 : List SignStep := (mmmm_node_rmmppmEnd.signs.drop 24).take 1
def mmmm_node_rmmppmEndFacts4 : List SFact := mmmm_node_rmmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppmEndFacts3
theorem mmmm_node_rmmppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts3 mmmm_node_rmmppmEndSignData4 = some mmmm_node_rmmppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts0 mmmm_node_rmmppmEnd.signs = some mmmm_node_rmmppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmppmEndInput mmmm_node_rmmppmEndFacts0 (mmmm_node_rmmppmEndSignData1 ++ (mmmm_node_rmmppmEndSignData2 ++ (mmmm_node_rmmppmEndSignData3 ++ (mmmm_node_rmmppmEndSignData4)))) = some mmmm_node_rmmppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmppmEndSigns1_checked, mmmm_node_rmmppmEndSigns2_checked, mmmm_node_rmmppmEndSigns3_checked, mmmm_node_rmmppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmppmEnd_checked : mmmm_node_rmmppmEnd.check .mmmm mmmm_node_rmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rmmppmEndSigns_checked
  decide +kernel

def mmmm_node_rmmppm : Branch :=
  .geometry mmmm_node_rmmppmEnd

theorem mmmm_node_rmmppm_checked : mmmm_node_rmmppm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  change mmmm_node_rmmppmEnd.check .mmmm mmmm_node_rmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true
  rw [mmmm_node_rmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
