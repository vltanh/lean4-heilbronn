module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmpppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1156963843) 10000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (38069857351) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-70147892989) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3092154289) 15625000000)),
    .box (1, 2, 8) true ((mkRat (-170327876583) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1714281091) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-216903011) 1562500000)),
    .box (1, 7, 8) false ((mkRat (1046345293) 15625000000)),
    .box (2, 4, 8) false ((mkRat (-101910457197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (535074751) 125000000000)),
    .box (2, 6, 8) false ((mkRat (13628030649) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .box (2, 8, 9) true ((mkRat (698833569) 25000000000)),
    .box (3, 6, 8) false ((mkRat (3283398053) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [6], 9, ((1, 8, 9), false)⟩ false ((mkRat (516975235481) 1000000000000)),
    .capacity ⟨(7, 8, 9), [], 1, ((1, 7, 9), false)⟩ false ((mkRat (26468996751) 100000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 3 7 1 6 8 9⟩

def mmmm_node_rmmmmpppmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]

def mmmm_node_rmmmmpppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmmmpppmEndSignData1 : List SignStep := (mmmm_node_rmmmmpppmEnd.signs.drop 0).take 8
def mmmm_node_rmmmmpppmEndFacts1 : List SFact := mmmm_node_rmmmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpppmEndFacts0
theorem mmmm_node_rmmmmpppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts0 mmmm_node_rmmmmpppmEndSignData1 = some mmmm_node_rmmmmpppmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmpppmEndSignData2 : List SignStep := (mmmm_node_rmmmmpppmEnd.signs.drop 8).take 8
def mmmm_node_rmmmmpppmEndFacts2 : List SFact := mmmm_node_rmmmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpppmEndFacts1
theorem mmmm_node_rmmmmpppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts1 mmmm_node_rmmmmpppmEndSignData2 = some mmmm_node_rmmmmpppmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmpppmEndSignData3 : List SignStep := (mmmm_node_rmmmmpppmEnd.signs.drop 16).take 8
def mmmm_node_rmmmmpppmEndFacts3 : List SFact := mmmm_node_rmmmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpppmEndFacts2
theorem mmmm_node_rmmmmpppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts2 mmmm_node_rmmmmpppmEndSignData3 = some mmmm_node_rmmmmpppmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmpppmEndSignData4 : List SignStep := (mmmm_node_rmmmmpppmEnd.signs.drop 24).take 5
def mmmm_node_rmmmmpppmEndFacts4 : List SFact := mmmm_node_rmmmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpppmEndFacts3
theorem mmmm_node_rmmmmpppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts3 mmmm_node_rmmmmpppmEndSignData4 = some mmmm_node_rmmmmpppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmpppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts0 mmmm_node_rmmmmpppmEnd.signs = some mmmm_node_rmmmmpppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmpppmEndInput mmmm_node_rmmmmpppmEndFacts0 (mmmm_node_rmmmmpppmEndSignData1 ++ (mmmm_node_rmmmmpppmEndSignData2 ++ (mmmm_node_rmmmmpppmEndSignData3 ++ (mmmm_node_rmmmmpppmEndSignData4)))) = some mmmm_node_rmmmmpppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmpppmEndSigns1_checked, mmmm_node_rmmmmpppmEndSigns2_checked, mmmm_node_rmmmmpppmEndSigns3_checked, mmmm_node_rmmmmpppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmpppmEnd_checked : mmmm_node_rmmmmpppmEnd.check .mmmm mmmm_node_rmmmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rmmmmpppmEndSigns_checked
  decide +kernel

def mmmm_node_rmmmmpppm : Branch :=
  .geometry mmmm_node_rmmmmpppmEnd

theorem mmmm_node_rmmmmpppm_checked : mmmm_node_rmmmmpppm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))] (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rmmmmpppmEnd.check .mmmm mmmm_node_rmmmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rmmmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
