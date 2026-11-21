module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 3, 5, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
    ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (776743549) 1000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (21367) 31250)))], #[⟨.relation (.plucker ⟨5, 0, 1, 4, 7⟩), [3, 0, 2, 1, 6], ⟨areaIndex (1, 4, 5), true, ((mkRat (23557) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 7, false⟩, [4, 8, 1, 0, 5, 7], ⟨areaIndex (4, 5, 7), false, ((mkRat (10559) 15625))⟩⟩]⟩, .interval 3 9⟩

def bittt_node_rmmppmppEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppmppEndFacts0 : List SFact := (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))

def bittt_node_rmmppmppEndSignData1 : List SignStep := (bittt_node_rmmppmppEnd.signs.drop 0).take 8
def bittt_node_rmmppmppEndFacts1 : List SFact := bittt_node_rmmppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmppEndFacts0
theorem bittt_node_rmmppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts0 bittt_node_rmmppmppEndSignData1 = some bittt_node_rmmppmppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmppEndSignData2 : List SignStep := (bittt_node_rmmppmppEnd.signs.drop 8).take 8
def bittt_node_rmmppmppEndFacts2 : List SFact := bittt_node_rmmppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmppEndFacts1
theorem bittt_node_rmmppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts1 bittt_node_rmmppmppEndSignData2 = some bittt_node_rmmppmppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmppEndSignData3 : List SignStep := (bittt_node_rmmppmppEnd.signs.drop 16).take 8
def bittt_node_rmmppmppEndFacts3 : List SFact := bittt_node_rmmppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmppEndFacts2
theorem bittt_node_rmmppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts2 bittt_node_rmmppmppEndSignData3 = some bittt_node_rmmppmppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmppEndSignData4 : List SignStep := (bittt_node_rmmppmppEnd.signs.drop 24).take 8
def bittt_node_rmmppmppEndFacts4 : List SFact := bittt_node_rmmppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmppEndFacts3
theorem bittt_node_rmmppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts3 bittt_node_rmmppmppEndSignData4 = some bittt_node_rmmppmppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmppEndSignData5 : List SignStep := (bittt_node_rmmppmppEnd.signs.drop 32).take 6
def bittt_node_rmmppmppEndFacts5 : List SFact := bittt_node_rmmppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmppEndFacts4
theorem bittt_node_rmmppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts4 bittt_node_rmmppmppEndSignData5 = some bittt_node_rmmppmppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts0 bittt_node_rmmppmppEnd.signs = some bittt_node_rmmppmppEndFacts5 := by
  let chunks := bittt_node_rmmppmppEndSignData1 ++ (bittt_node_rmmppmppEndSignData2 ++ (bittt_node_rmmppmppEndSignData3 ++ (bittt_node_rmmppmppEndSignData4 ++ (bittt_node_rmmppmppEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts0 steps = some bittt_node_rmmppmppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppmppEndSigns1_checked (replaySigns_compose bittt_node_rmmppmppEndSigns2_checked (replaySigns_compose bittt_node_rmmppmppEndSigns3_checked (replaySigns_compose bittt_node_rmmppmppEndSigns4_checked (bittt_node_rmmppmppEndSigns5_checked)))))

theorem bittt_node_rmmppmppEndSeeds0_checked :
    (listSlice bittt_node_rmmppmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmppEndSeeds_checked : bittt_node_rmmppmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmppEndSeeds0_checked]

def bittt_node_rmmppmppEndRecords : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨57, false, ((mkRat (776743549) 1000000000))⟩,
    ⟨147, false, ((mkRat (21367) 31250))⟩,
    ⟨145, true, ((mkRat (23557) 250000))⟩,
    ⟨457, false, ((mkRat (10559) 15625))⟩]
theorem bittt_node_rmmppmppEndRecords_eq : bittt_node_rmmppmppEndRecords = bittt_node_rmmppmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmppEndArea0_checked :
    bittt_node_rmmppmppEnd.area.checkSlice .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts5 bittt_node_rmmppmppEndRecords (0,2) = true := by
  decide +kernel

theorem bittt_node_rmmppmppEndArea_checked :
    bittt_node_rmmppmppEnd.area.check .bittt bittt_node_rmmppmppEndInput bittt_node_rmmppmppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmppEndRecords [(0, 2)] bittt_node_rmmppmppEndRecords_eq (by decide +kernel) bittt_node_rmmppmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmppEndArea0_checked]

theorem bittt_node_rmmppmppEnd_checked : bittt_node_rmmppmppEnd.check .bittt bittt_node_rmmppmppEndInput (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppmppEndSigns_checked bittt_node_rmmppmppEndArea_checked
  rw [← bittt_node_rmmppmppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppmpp : Branch :=
  .area bittt_node_rmmppmppEnd

theorem bittt_node_rmmppmpp_checked : bittt_node_rmmppmpp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  change bittt_node_rmmppmppEnd.check .bittt bittt_node_rmmppmppEndInput (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true
  rw [bittt_node_rmmppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
