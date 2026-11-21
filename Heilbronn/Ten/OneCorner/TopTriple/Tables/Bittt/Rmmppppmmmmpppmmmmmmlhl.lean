module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmLHL of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmLHLEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-26322504421) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-25102449583) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-880474488641) 2000000000000)),
    .box (0, 4, 6) false ((mkRat (-36085677779) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-3044079313) 12500000000)),
    .box (0, 6, 8) true ((mkRat (-234636005481) 2000000000000)),
    .box (1, 2, 9) true ((mkRat (-68768367967) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-11788244703) 125000000000)),
    .box (1, 3, 9) true ((mkRat (5183379881) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-3563339419) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-41792564053) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-8482821229) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-17564145031) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-71027168589) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-226269245467) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (25499017149) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-16240460039) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-36345590691) 200000000000)),
    .box (2, 4, 9) false ((mkRat (5257735027) 100000000000)),
    .box (2, 5, 6) false ((mkRat (5571560007) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-33096136167) 100000000000)),
    .box (2, 5, 8) false ((mkRat (-693035221913) 2000000000000)),
    .box (2, 5, 9) false ((mkRat (-20042008133) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-126502752237) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-378185989929) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-87548832079) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-14043496633) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-6095971027) 250000000000)),
    .box (3, 6, 9) false ((mkRat (20981234763) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-39770872257) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-6909427011) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-66738985089) 500000000000)),
    .box (6, 7, 9) true ((mkRat (10222795797) 400000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(2, 4, 8), [6], 9, ((2, 8, 9), false)⟩ false ((mkRat (1188111) 2000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (337930576867) 500000000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 2, 8) true, ((mkRat (235397315607) 400000000000))),
    (.floor (0, 3, 8) true, ((mkRat (1551886456341) 2000000000000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 8, 9) false .box, ((mkRat (34459316001) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (770278828921) 2000000000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (525303606903) 2000000000000)))], #[⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [3, 1, 5, 0, 7], ⟨areaIndex (0, 8, 9), true, ((mkRat (329471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [7, 6, 5, 0, 3], ⟨areaIndex (0, 3, 8), false, ((mkRat (167713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [5, 2, 4, 9, 8], ⟨areaIndex (0, 3, 8), true, ((mkRat (225871) 250000))⟩⟩]⟩, .interval 11 10⟩

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput : Box := [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (1396917) 2000000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts3 bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts4 bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHLEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.seeds (8,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds1_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords : Array Endpoint := #[⟨28, true, ((mkRat (235397315607) 400000000000))⟩,
    ⟨38, true, ((mkRat (1551886456341) 2000000000000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨89, false, ((mkRat (34459316001) 100000000000))⟩,
    ⟨238, false, ((mkRat (770278828921) 2000000000000))⟩,
    ⟨589, false, ((mkRat (525303606903) 2000000000000))⟩,
    ⟨89, true, ((mkRat (329471) 1000000))⟩,
    ⟨38, false, ((mkRat (167713) 200000))⟩,
    ⟨38, true, ((mkRat (225871) 250000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords_eq : bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords = bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords (0,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput bittt_node_rmmppppmmmmpppmmmmmmLHLEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords [(0, 3)] bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLHLEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHLEndArea0_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLHLEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHLEndSigns_checked bittt_node_rmmppppmmmmpppmmmmmmLHLEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmmmmLHLEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHL : Branch :=
  .area bittt_node_rmmppppmmmmpppmmmmmmLHLEnd

theorem bittt_node_rmmppppmmmmpppmmmmmmLHL_checked : bittt_node_rmmppppmmmmpppmmmmmmLHL.check .bittt [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (1396917) 2000000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmLHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmLHLEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
