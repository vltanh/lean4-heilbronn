module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmpppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-212433023509) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-226237041289) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-263857225663) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-67948259) 500000000)),
    .box (0, 4, 8) false ((mkRat (-361039123) 625000000)),
    .box (0, 4, 9) false ((mkRat (-32320173) 156250000)),
    .box (0, 7, 9) true ((mkRat (-2011611363) 125000000000)),
    .box (0, 8, 9) true ((mkRat (-20177174889) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-51769679291) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-73181156331) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-55763520947) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-4123916121) 100000000000)),
    .box (1, 6, 9) true ((mkRat (22340064999) 500000000000)),
    .box (1, 7, 8) false ((mkRat (52001905783) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-29742529981) 100000000000)),
    .box (2, 4, 9) false ((mkRat (7415970019) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-25581708337) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-983151223) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-81043292441) 500000000000)),
    .box (2, 8, 9) true ((mkRat (-54900799357) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-25824172249) 250000000000)),
    .box (3, 6, 9) false ((mkRat (58885835637) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-49364454089) 500000000000)),
    .box (4, 6, 9) true ((mkRat (23399320611) 500000000000)),
    .box (6, 7, 9) true ((mkRat (1324965537) 15625000000)),
    .box (6, 8, 9) true ((mkRat (19512637263) 500000000000)),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (58980573783) 125000000000)),
    .capacity ⟨(1, 4, 8), [6], 9, ((1, 8, 9), false)⟩ false ((mkRat (31483053703) 62500000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (297056688357) 500000000000)),
    .capacity ⟨(7, 8, 9), [], 1, ((1, 7, 9), false)⟩ false ((mkRat (9635961471) 50000000000))],
   .plucker ⟨1, 0, 6, 8, 9⟩⟩

def mmmm_node_rmmpppmEndInput : Box := [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]

def mmmm_node_rmmpppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))

def mmmm_node_rmmpppmEndSignData1 : List SignStep := (mmmm_node_rmmpppmEnd.signs.drop 0).take 8
def mmmm_node_rmmpppmEndFacts1 : List SFact := mmmm_node_rmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppmEndFacts0
theorem mmmm_node_rmmpppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts0 mmmm_node_rmmpppmEndSignData1 = some mmmm_node_rmmpppmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmpppmEndSignData2 : List SignStep := (mmmm_node_rmmpppmEnd.signs.drop 8).take 8
def mmmm_node_rmmpppmEndFacts2 : List SFact := mmmm_node_rmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppmEndFacts1
theorem mmmm_node_rmmpppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts1 mmmm_node_rmmpppmEndSignData2 = some mmmm_node_rmmpppmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmpppmEndSignData3 : List SignStep := (mmmm_node_rmmpppmEnd.signs.drop 16).take 8
def mmmm_node_rmmpppmEndFacts3 : List SFact := mmmm_node_rmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppmEndFacts2
theorem mmmm_node_rmmpppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts2 mmmm_node_rmmpppmEndSignData3 = some mmmm_node_rmmpppmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmpppmEndSignData4 : List SignStep := (mmmm_node_rmmpppmEnd.signs.drop 24).take 6
def mmmm_node_rmmpppmEndFacts4 : List SFact := mmmm_node_rmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppmEndFacts3
theorem mmmm_node_rmmpppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts3 mmmm_node_rmmpppmEndSignData4 = some mmmm_node_rmmpppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmpppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts0 mmmm_node_rmmpppmEnd.signs = some mmmm_node_rmmpppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmpppmEndInput mmmm_node_rmmpppmEndFacts0 (mmmm_node_rmmpppmEndSignData1 ++ (mmmm_node_rmmpppmEndSignData2 ++ (mmmm_node_rmmpppmEndSignData3 ++ (mmmm_node_rmmpppmEndSignData4)))) = some mmmm_node_rmmpppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmpppmEndSigns1_checked, mmmm_node_rmmpppmEndSigns2_checked, mmmm_node_rmmpppmEndSigns3_checked, mmmm_node_rmmpppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmpppmEnd_checked : mmmm_node_rmmpppmEnd.check .mmmm mmmm_node_rmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rmmpppmEndSigns_checked
  decide +kernel

def mmmm_node_rmmpppm : Branch :=
  .geometry mmmm_node_rmmpppmEnd

theorem mmmm_node_rmmpppm_checked : mmmm_node_rmmpppm.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true := by
  change mmmm_node_rmmpppmEnd.check .mmmm mmmm_node_rmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true
  rw [mmmm_node_rmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
