module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmmH in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-295396583471) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1120027369) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-201384269) 488281250)),
    .box (1, 2, 9) true ((mkRat (-221673271797) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-37533016021) 2000000000000)),
    .box (1, 5, 6) true ((mkRat (147537913) 10000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-42206333913) 500000000000)),
    .box (1, 6, 7) true ((mkRat (36395279) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-161632313913) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-104646121047) 2000000000000)),
    .box (2, 4, 5) true ((mkRat (-34867822177) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-63348597201) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (17469635587) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-207215933947) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-230812979583) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-157283683693) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-217006212899) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (1445113097) 62500000000)),
    .box (3, 6, 9) false ((mkRat (139758077339) 2000000000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-196455565727) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-661413777) 200000000000)),
    .box (5, 8, 9) false ((mkRat (166167589563) 2000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[(.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 2 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 1 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 13, false, ((mkRat (158243) 200000))⟩,
    ⟨1, 13, true, ((mkRat (492071) 1000000))⟩,
    ⟨2, 12, false, ((mkRat (843577) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-312919708933) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1120027369) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-10328306257) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-235974537867) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-71593016021) 2000000000000)),
    .box (1, 5, 6) true ((mkRat (147537913) 10000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-21970841199) 250000000000)),
    .box (1, 6, 7) true ((mkRat (36395279) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-161632313913) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (163999634147) 2000000000000)),
    .box (1, 8, 9) false ((mkRat (-108902747457) 2000000000000)),
    .box (2, 4, 5) true ((mkRat (-34867822177) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-72745087031) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (17469635587) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-207215933947) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-230812979583) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-161270628083) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-244124818959) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (1445113097) 62500000000)),
    .box (3, 6, 9) false ((mkRat (131857860339) 2000000000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-49164858929) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-661413777) 200000000000)),
    .box (4, 6, 9) true ((mkRat (36267457359) 400000000000)),
    .box (5, 8, 9) false ((mkRat (162897757911) 2000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHStage0Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]

def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Area_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.factors (0,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHStage0.area.records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHStage0.area.records) = true := by
  apply list_all_of_slices [(0, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHStage0Factors0_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.updates.drop 0).take 3
def bittt_node_rmmppppmmmmpppmmmmmmHStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmHStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.final := by
  exact bittt_node_rmmppppmmmmpppmmmmmmHStage0Cut1_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHStage0.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmHStage1Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Area_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHStage1.coordinate.final := by
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmHStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
