module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-365103558919) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-339548469203) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-95138239419) 250000000000)),
    .box (0, 4, 6) false ((mkRat (48444437879) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-597118401603) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-102405719657) 250000000000)),
    .box (0, 8, 9) true ((mkRat (17961810007) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-324195223271) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-154875326143) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-700692651) 5000000000)),
    .box (1, 3, 9) true ((mkRat (-192988281) 25000000000)),
    .box (1, 7, 8) false ((mkRat (-1433942991) 12500000000)),
    .box (1, 7, 9) false ((mkRat (-1137195321) 62500000000)),
    .box (2, 4, 6) true ((mkRat (27093273593) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-192245924829) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-715586399) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-386076890749) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-3480927839) 15625000000)),
    .box (2, 6, 9) false ((mkRat (-71919867473) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (242938413) 25000000000)),
    .box (2, 8, 9) true ((mkRat (1087421949) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-46361998531) 500000000000)),
    .box (3, 6, 9) false ((mkRat (21234618993) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-15834869081) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-27678627549) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (-30204561569) 500000000000)),
    .box (6, 7, 9) false ((mkRat (35160880209) 1000000000000)),
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true],
    ⟨[(.floor (0, 2, 6) true, ((mkRat (96248012161) 500000000000))),
    (.floor (0, 3, 6) true, ((mkRat (365103558919) 1000000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cap (0, 1, 6) false .box, ((mkRat (205876559521) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (7180447519) 12500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179511) 200000))),
    (.cap (2, 3, 7) true .box, ((mkRat (19554424887) 40000000000)))], #[⟨.relation (.plucker ⟨6, 0, 1, 2, 3⟩), [2, 1, 3, 0, 5], ⟨areaIndex (2, 3, 6), true, ((mkRat (125941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [6, 9, 3, 2, 7, 8], ⟨areaIndex (3, 6, 7), false, ((mkRat (171519) 250000))⟩⟩]⟩, .interval 4 10⟩

def mmmm_node_rmmmmmmEndInput : Box := [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))]

def mmmm_node_rmmmmmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))

def mmmm_node_rmmmmmmEndSignData1 : List SignStep := (mmmm_node_rmmmmmmEnd.signs.drop 0).take 8
def mmmm_node_rmmmmmmEndFacts1 : List SFact := mmmm_node_rmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmmEndFacts0
theorem mmmm_node_rmmmmmmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts0 mmmm_node_rmmmmmmEndSignData1 = some mmmm_node_rmmmmmmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmmmEndSignData2 : List SignStep := (mmmm_node_rmmmmmmEnd.signs.drop 8).take 8
def mmmm_node_rmmmmmmEndFacts2 : List SFact := mmmm_node_rmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmmEndFacts1
theorem mmmm_node_rmmmmmmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts1 mmmm_node_rmmmmmmEndSignData2 = some mmmm_node_rmmmmmmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmmmEndSignData3 : List SignStep := (mmmm_node_rmmmmmmEnd.signs.drop 16).take 8
def mmmm_node_rmmmmmmEndFacts3 : List SFact := mmmm_node_rmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmmEndFacts2
theorem mmmm_node_rmmmmmmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts2 mmmm_node_rmmmmmmEndSignData3 = some mmmm_node_rmmmmmmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmmmEndSignData4 : List SignStep := (mmmm_node_rmmmmmmEnd.signs.drop 24).take 6
def mmmm_node_rmmmmmmEndFacts4 : List SFact := mmmm_node_rmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmmEndFacts3
theorem mmmm_node_rmmmmmmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts3 mmmm_node_rmmmmmmEndSignData4 = some mmmm_node_rmmmmmmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmmmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts0 mmmm_node_rmmmmmmEnd.signs = some mmmm_node_rmmmmmmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts0 (mmmm_node_rmmmmmmEndSignData1 ++ (mmmm_node_rmmmmmmEndSignData2 ++ (mmmm_node_rmmmmmmEndSignData3 ++ (mmmm_node_rmmmmmmEndSignData4)))) = some mmmm_node_rmmmmmmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmmmEndSigns1_checked, mmmm_node_rmmmmmmEndSigns2_checked, mmmm_node_rmmmmmmEndSigns3_checked, mmmm_node_rmmmmmmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmmmEndSeeds0_checked :
    (listSlice mmmm_node_rmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmmEndSeeds1_checked :
    (listSlice mmmm_node_rmmmmmmEnd.area.seeds (8,1)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmmEndSeeds_checked : mmmm_node_rmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmmEndSeeds0_checked, mmmm_node_rmmmmmmEndSeeds1_checked]

def mmmm_node_rmmmmmmEndRecords : Array Endpoint := #[⟨26, true, ((mkRat (96248012161) 500000000000))⟩,
    ⟨36, true, ((mkRat (365103558919) 1000000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨16, false, ((mkRat (205876559521) 1000000000000))⟩,
    ⟨123, false, ((mkRat (7180447519) 12500000000))⟩,
    ⟨137, false, ((mkRat (179511) 200000))⟩,
    ⟨237, false, ((mkRat (19554424887) 40000000000))⟩,
    ⟨236, true, ((mkRat (125941) 500000))⟩,
    ⟨367, false, ((mkRat (171519) 250000))⟩]
theorem mmmm_node_rmmmmmmEndRecords_eq : mmmm_node_rmmmmmmEndRecords = mmmm_node_rmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmmmEndArea0_checked :
    mmmm_node_rmmmmmmEnd.area.checkSlice .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts4 mmmm_node_rmmmmmmEndRecords (0,2) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmmEndArea_checked :
    mmmm_node_rmmmmmmEnd.area.check .mmmm mmmm_node_rmmmmmmEndInput mmmm_node_rmmmmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmmmEndRecords [(0, 2)] mmmm_node_rmmmmmmEndRecords_eq (by decide +kernel) mmmm_node_rmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmmEndArea0_checked]

theorem mmmm_node_rmmmmmmEnd_checked : mmmm_node_rmmmmmmEnd.check .mmmm mmmm_node_rmmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmmmEndSigns_checked mmmm_node_rmmmmmmEndArea_checked
  rw [← mmmm_node_rmmmmmmEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmmm : Branch :=
  .area mmmm_node_rmmmmmmEnd

theorem mmmm_node_rmmmmmm_checked : mmmm_node_rmmmmmm.check .mmmm [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true := by
  change mmmm_node_rmmmmmmEnd.check .mmmm mmmm_node_rmmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true
  rw [mmmm_node_rmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
