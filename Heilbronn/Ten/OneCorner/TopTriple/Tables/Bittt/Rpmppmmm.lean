module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
    ⟨[(.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 5, 8) true .box, ((mkRat (776743549) 1000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (21367) 31250)))], #[⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [2, 1, 3, 0, 6], ⟨areaIndex (2, 3, 5), true, ((mkRat (23557) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 8, true⟩, [4, 8, 1, 0, 5, 7], ⟨areaIndex (3, 5, 8), false, ((mkRat (10559) 15625))⟩⟩]⟩, .interval 3 9⟩

def bittt_node_rpmppmmmEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmppmmmEndFacts0 : List SFact := (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))

def bittt_node_rpmppmmmEndSignData1 : List SignStep := (bittt_node_rpmppmmmEnd.signs.drop 0).take 8
def bittt_node_rpmppmmmEndFacts1 : List SFact := bittt_node_rpmppmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmmmEndFacts0
theorem bittt_node_rpmppmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts0 bittt_node_rpmppmmmEndSignData1 = some bittt_node_rpmppmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmmmEndSignData2 : List SignStep := (bittt_node_rpmppmmmEnd.signs.drop 8).take 8
def bittt_node_rpmppmmmEndFacts2 : List SFact := bittt_node_rpmppmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmmmEndFacts1
theorem bittt_node_rpmppmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts1 bittt_node_rpmppmmmEndSignData2 = some bittt_node_rpmppmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmmmEndSignData3 : List SignStep := (bittt_node_rpmppmmmEnd.signs.drop 16).take 8
def bittt_node_rpmppmmmEndFacts3 : List SFact := bittt_node_rpmppmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmmmEndFacts2
theorem bittt_node_rpmppmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts2 bittt_node_rpmppmmmEndSignData3 = some bittt_node_rpmppmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmmmEndSignData4 : List SignStep := (bittt_node_rpmppmmmEnd.signs.drop 24).take 8
def bittt_node_rpmppmmmEndFacts4 : List SFact := bittt_node_rpmppmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmmmEndFacts3
theorem bittt_node_rpmppmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts3 bittt_node_rpmppmmmEndSignData4 = some bittt_node_rpmppmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmmmEndSignData5 : List SignStep := (bittt_node_rpmppmmmEnd.signs.drop 32).take 6
def bittt_node_rpmppmmmEndFacts5 : List SFact := bittt_node_rpmppmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmmmEndFacts4
theorem bittt_node_rpmppmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts4 bittt_node_rpmppmmmEndSignData5 = some bittt_node_rpmppmmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmppmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts0 bittt_node_rpmppmmmEnd.signs = some bittt_node_rpmppmmmEndFacts5 := by
  let chunks := bittt_node_rpmppmmmEndSignData1 ++ (bittt_node_rpmppmmmEndSignData2 ++ (bittt_node_rpmppmmmEndSignData3 ++ (bittt_node_rpmppmmmEndSignData4 ++ (bittt_node_rpmppmmmEndSignData5))))
  have hSteps : chunks = bittt_node_rpmppmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts0 steps = some bittt_node_rpmppmmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmppmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmppmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmppmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmppmmmEndSigns4_checked (bittt_node_rpmppmmmEndSigns5_checked)))))

theorem bittt_node_rpmppmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmppmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmmmEndSeeds_checked : bittt_node_rpmppmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmmmEndSeeds0_checked]

def bittt_node_rpmppmmmEndRecords : Array Endpoint := #[⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨58, false, ((mkRat (776743549) 1000000000))⟩,
    ⟨238, false, ((mkRat (21367) 31250))⟩,
    ⟨235, true, ((mkRat (23557) 250000))⟩,
    ⟨358, false, ((mkRat (10559) 15625))⟩]
theorem bittt_node_rpmppmmmEndRecords_eq : bittt_node_rpmppmmmEndRecords = bittt_node_rpmppmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmmmEndArea0_checked :
    bittt_node_rpmppmmmEnd.area.checkSlice .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts5 bittt_node_rpmppmmmEndRecords (0,2) = true := by
  decide +kernel

theorem bittt_node_rpmppmmmEndArea_checked :
    bittt_node_rpmppmmmEnd.area.check .bittt bittt_node_rpmppmmmEndInput bittt_node_rpmppmmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmmmEndRecords [(0, 2)] bittt_node_rpmppmmmEndRecords_eq (by decide +kernel) bittt_node_rpmppmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmmmEndArea0_checked]

theorem bittt_node_rpmppmmmEnd_checked : bittt_node_rpmppmmmEnd.check .bittt bittt_node_rpmppmmmEndInput (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmppmmmEndSigns_checked bittt_node_rpmppmmmEndArea_checked
  rw [← bittt_node_rpmppmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmppmmm : Branch :=
  .area bittt_node_rpmppmmmEnd

theorem bittt_node_rpmppmmm_checked : bittt_node_rpmppmmm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))) = true := by
  change bittt_node_rpmppmmmEnd.check .bittt bittt_node_rpmppmmmEndInput (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))) = true
  rw [bittt_node_rpmppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
