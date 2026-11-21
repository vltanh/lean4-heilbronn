module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmpEnd : GeometricLeaf :=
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
    .support ⟨(0, 2, 8), [], 7, ((2, 7, 8), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 7, 4, 1), [6, 8], 9, ((0, 7, 9), false), ((mkRat (20195899709) 20000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((1, 7, 8), true),
    .plucker ⟨7, 0, 2, 6, 9⟩ ((6, 7, 9), false)],
   .plucker ⟨7, 0, 2, 8, 9⟩⟩

def mmmm_node_rmmmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmmpEndFacts0 : List SFact := (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))

def mmmm_node_rmmmpEndSignData1 : List SignStep := (mmmm_node_rmmmpEnd.signs.drop 0).take 8
def mmmm_node_rmmmpEndFacts1 : List SFact := mmmm_node_rmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmpEndFacts0
theorem mmmm_node_rmmmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts0 mmmm_node_rmmmpEndSignData1 = some mmmm_node_rmmmpEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmpEndSignData2 : List SignStep := (mmmm_node_rmmmpEnd.signs.drop 8).take 8
def mmmm_node_rmmmpEndFacts2 : List SFact := mmmm_node_rmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmpEndFacts1
theorem mmmm_node_rmmmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts1 mmmm_node_rmmmpEndSignData2 = some mmmm_node_rmmmpEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmpEndSignData3 : List SignStep := (mmmm_node_rmmmpEnd.signs.drop 16).take 8
def mmmm_node_rmmmpEndFacts3 : List SFact := mmmm_node_rmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmpEndFacts2
theorem mmmm_node_rmmmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts2 mmmm_node_rmmmpEndSignData3 = some mmmm_node_rmmmpEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmpEndSignData4 : List SignStep := (mmmm_node_rmmmpEnd.signs.drop 24).take 2
def mmmm_node_rmmmpEndFacts4 : List SFact := mmmm_node_rmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmpEndFacts3
theorem mmmm_node_rmmmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts3 mmmm_node_rmmmpEndSignData4 = some mmmm_node_rmmmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts0 mmmm_node_rmmmpEnd.signs = some mmmm_node_rmmmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmpEndInput mmmm_node_rmmmpEndFacts0 (mmmm_node_rmmmpEndSignData1 ++ (mmmm_node_rmmmpEndSignData2 ++ (mmmm_node_rmmmpEndSignData3 ++ (mmmm_node_rmmmpEndSignData4)))) = some mmmm_node_rmmmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmpEndSigns1_checked, mmmm_node_rmmmpEndSigns2_checked, mmmm_node_rmmmpEndSigns3_checked, mmmm_node_rmmmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmpEnd_checked : mmmm_node_rmmmpEnd.check .mmmm mmmm_node_rmmmpEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rmmmpEndSigns_checked
  decide +kernel

def mmmm_node_rmmmp : Branch :=
  .geometry mmmm_node_rmmmpEnd

theorem mmmm_node_rmmmp_checked : mmmm_node_rmmmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))) = true := by
  change mmmm_node_rmmmpEnd.check .mmmm mmmm_node_rmmmpEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))) = true
  rw [mmmm_node_rmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
