module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rppmEnd : GeometricLeaf :=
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
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 2, 6, 9⟩ ((2, 6, 7), false),
    .plucker ⟨7, 0, 3, 8, 9⟩ ((0, 7, 8), false),
    .plucker ⟨7, 0, 6, 8, 9⟩ ((6, 7, 8), false),
    .plucker ⟨7, 1, 3, 6, 8⟩ ((1, 7, 8), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨9, 0, 2, 7, 8⟩ ((2, 8, 9), true)],
   .cluster 3 7 0 6 8 9⟩

def mmmm_node_rppmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rppmEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))

def mmmm_node_rppmEndSignData1 : List SignStep := (mmmm_node_rppmEnd.signs.drop 0).take 8
def mmmm_node_rppmEndFacts1 : List SFact := mmmm_node_rppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rppmEndFacts0
theorem mmmm_node_rppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts0 mmmm_node_rppmEndSignData1 = some mmmm_node_rppmEndFacts1 := by
  decide +kernel

def mmmm_node_rppmEndSignData2 : List SignStep := (mmmm_node_rppmEnd.signs.drop 8).take 8
def mmmm_node_rppmEndFacts2 : List SFact := mmmm_node_rppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rppmEndFacts1
theorem mmmm_node_rppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts1 mmmm_node_rppmEndSignData2 = some mmmm_node_rppmEndFacts2 := by
  decide +kernel

def mmmm_node_rppmEndSignData3 : List SignStep := (mmmm_node_rppmEnd.signs.drop 16).take 8
def mmmm_node_rppmEndFacts3 : List SFact := mmmm_node_rppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rppmEndFacts2
theorem mmmm_node_rppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts2 mmmm_node_rppmEndSignData3 = some mmmm_node_rppmEndFacts3 := by
  decide +kernel

def mmmm_node_rppmEndSignData4 : List SignStep := (mmmm_node_rppmEnd.signs.drop 24).take 7
def mmmm_node_rppmEndFacts4 : List SFact := mmmm_node_rppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rppmEndFacts3
theorem mmmm_node_rppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts3 mmmm_node_rppmEndSignData4 = some mmmm_node_rppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts0 mmmm_node_rppmEnd.signs = some mmmm_node_rppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rppmEndInput mmmm_node_rppmEndFacts0 (mmmm_node_rppmEndSignData1 ++ (mmmm_node_rppmEndSignData2 ++ (mmmm_node_rppmEndSignData3 ++ (mmmm_node_rppmEndSignData4)))) = some mmmm_node_rppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rppmEndSigns1_checked, mmmm_node_rppmEndSigns2_checked, mmmm_node_rppmEndSigns3_checked, mmmm_node_rppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rppmEnd_checked : mmmm_node_rppmEnd.check .mmmm mmmm_node_rppmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rppmEndSigns_checked
  decide +kernel

def mmmm_node_rppm : Branch :=
  .geometry mmmm_node_rppmEnd

theorem mmmm_node_rppm_checked : mmmm_node_rppm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))) = true := by
  change mmmm_node_rppmEnd.check .mmmm mmmm_node_rppmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))) = true
  rw [mmmm_node_rppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
