module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmHHHH of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183615761317) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-16926544211) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-191924042497) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-249172676567) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-43481889459) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-30204104609) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-117696651561) 400000000000)),
    .box (1, 3, 5) false ((mkRat (-87052440643) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-104740200781) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-36934855853) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-162972707897) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-42274729521) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-104842314801) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-13557177377) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-144821161211) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-1890957883) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-27277275367) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-43551514447) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-25330053839) 200000000000)),
    .box (2, 5, 6) false ((mkRat (-6373443147) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-128674304649) 400000000000)),
    .box (2, 5, 8) false ((mkRat (-41043087607) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-97849198999) 400000000000)),
    .box (2, 7, 9) true ((mkRat (580698923) 12500000000)),
    .box (3, 4, 5) true ((mkRat (-92518625787) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-94822931993) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-357224289457) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (-78934705951) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (24316332173) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-314865780113) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-206584623759) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-63296372969) 500000000000)),
    .box (4, 6, 9) true ((mkRat (42133474399) 2000000000000)),
    .box (5, 8, 9) false ((mkRat (10167673541) 125000000000)),
    .box (6, 7, 9) true ((mkRat (32644579321) 500000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (84920909383) 125000000000)),
    .capacity ⟨(6, 7, 8), [], 9, ((6, 8, 9), true)⟩ true ((mkRat (256235499533) 1000000000000)),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(2, 8, 9), [], 6, ((2, 6, 9), false)⟩ true ((mkRat (11481283269) 50000000000))],
    ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (1277681) 2000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (472327846329) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (725723538433) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 9) false, ((mkRat (43481889459) 100000000000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (324293781973) 2000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (17909276901) 100000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (15460562059) 31250000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 5) true, ((mkRat (53509876409) 500000000000))),
    (.floor (2, 3, 8) true, ((mkRat (13863877687) 100000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (891757) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (838641) 1000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (1440245852853) 2000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78392590601) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (218675021513) 250000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (146408476389) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (96849) 125000))),
    (.cap (2, 5, 8) false .box, ((mkRat (23178975257) 31250000000))),
    (.cap (2, 6, 8) false .box, ((mkRat (59009945097) 250000000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (11481283269) 50000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (87454529759) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (86109317541) 125000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (771366350097) 1000000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (290860854369) 500000000000))),
    (.cap (5, 6, 8) true .box, ((mkRat (515572754469) 1000000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [31, 24, 9], ⟨areaIndex (0, 2, 9), false, ((mkRat (652641) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [37, 24, 28], ⟨areaIndex (2, 5, 9), false, ((mkRat (34733) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 8, 5, 6, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (198163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [19, 2, 22, 1, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (159983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [24, 48, 23, 2, 45], ⟨areaIndex (2, 6, 8), true, ((mkRat (12169) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [20, 11, 21, 10, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (202437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [50, 49, 19, 21, 36], ⟨areaIndex (2, 5, 6), true, ((mkRat (115097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [20, 23, 19, 24, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (310079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 8, 9⟩), [24, 51, 21, 23, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (677) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [12, 4, 13, 3, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (58597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [54, 47, 26, 3, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (158763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [27, 13, 26, 14, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (94387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [53, 9, 2, 29, 39], ⟨areaIndex (0, 6, 8), true, ((mkRat (41989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [21, 29, 53, 28, 44], ⟨areaIndex (2, 8, 9), true, ((mkRat (18701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [21, 29, 53, 28, 39], ⟨areaIndex (5, 6, 8), true, ((mkRat (41989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [52, 9, 58, 7, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (143861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 6, 8⟩), [52, 29, 23, 60, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (22981) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 6 8 9), [29, 0, 58, 55, 23, 5, 32], ⟨areaIndex (2, 6, 8), true, ((mkRat (138717) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 3 5 6 8), [26, 16, 59, 12, 56, 15, 42], ⟨areaIndex (1, 4, 6), true, ((mkRat (55981) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [12, 62, 63, 18, 13, 20, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (23987) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [57, 25, 29, 3, 9, 64, 41], ⟨areaIndex (0, 6, 9), true, ((mkRat (189071) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 6 8), [62, 47, 57, 17, 2, 26, 42], ⟨areaIndex (0, 2, 6), true, ((mkRat (165913) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 8 9), [29, 17, 58, 26, 23, 27, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (151977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [20, 1, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (494199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [67, 31, 66], ⟨areaIndex (0, 6, 8), false, ((mkRat (520751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [23, 66, 65], ⟨areaIndex (0, 2, 9), true, ((mkRat (27999) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [58, 31, 9], ⟨areaIndex (0, 2, 9), false, ((mkRat (596033) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [19, 23, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (46231) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [31, 58, 9, 70, 1, 36], ⟨areaIndex (2, 4, 9), false, ((mkRat (43669) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [31, 58, 9, 70, 68, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (82561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 2, 4, false⟩, [71, 23, 65, 66, 1, 73], ⟨areaIndex (2, 4, 6), false, ((mkRat (130349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 9, true⟩, [71, 23, 65, 66, 7, 72], ⟨areaIndex (4, 6, 9), true, ((mkRat (185167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 2, 4, false⟩, [69, 29, 9, 65, 1, 75, 36], ⟨areaIndex (2, 4, 9), false, ((mkRat (101811) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 8, 9, true⟩, [77, 76, 23, 19, 39, 74], ⟨areaIndex (6, 8, 9), false, ((mkRat (43521) 500000))⟩⟩]⟩, .interval 29 78⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (621749) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (473533) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts3 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts4 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds5_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (1277681) 2000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (472327846329) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (725723538433) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (43481889459) 100000000000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (324293781973) 2000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (17909276901) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (15460562059) 31250000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (53509876409) 500000000000))⟩,
    ⟨238, true, ((mkRat (13863877687) 100000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (891757) 1000000))⟩,
    ⟨28, false, ((mkRat (838641) 1000000))⟩,
    ⟨39, false, ((mkRat (1440245852853) 2000000000000))⟩,
    ⟨48, false, ((mkRat (78392590601) 100000000000))⟩,
    ⟨128, false, ((mkRat (218675021513) 250000000000))⟩,
    ⟨135, false, ((mkRat (146408476389) 250000000000))⟩,
    ⟨248, false, ((mkRat (96849) 125000))⟩,
    ⟨258, false, ((mkRat (23178975257) 31250000000))⟩,
    ⟨268, false, ((mkRat (59009945097) 250000000000))⟩,
    ⟨289, false, ((mkRat (11481283269) 50000000000))⟩,
    ⟨345, false, ((mkRat (87454529759) 125000000000))⟩,
    ⟨348, false, ((mkRat (86109317541) 125000000000))⟩,
    ⟨358, false, ((mkRat (771366350097) 1000000000000))⟩,
    ⟨359, false, ((mkRat (290860854369) 500000000000))⟩,
    ⟨568, false, ((mkRat (515572754469) 1000000000000))⟩,
    ⟨29, false, ((mkRat (652641) 1000000))⟩,
    ⟨259, false, ((mkRat (34733) 62500))⟩,
    ⟨35, true, ((mkRat (198163) 1000000))⟩,
    ⟨26, true, ((mkRat (159983) 1000000))⟩,
    ⟨268, true, ((mkRat (12169) 100000))⟩,
    ⟨245, true, ((mkRat (202437) 1000000))⟩,
    ⟨256, true, ((mkRat (115097) 1000000))⟩,
    ⟨249, true, ((mkRat (310079) 1000000))⟩,
    ⟨268, true, ((mkRat (677) 5000))⟩,
    ⟨346, true, ((mkRat (58597) 500000))⟩,
    ⟨36, true, ((mkRat (158763) 1000000))⟩,
    ⟨368, true, ((mkRat (94387) 500000))⟩,
    ⟨68, true, ((mkRat (41989) 125000))⟩,
    ⟨289, true, ((mkRat (18701) 125000))⟩,
    ⟨568, true, ((mkRat (41989) 125000))⟩,
    ⟨489, true, ((mkRat (143861) 1000000))⟩,
    ⟨469, true, ((mkRat (22981) 125000))⟩,
    ⟨268, true, ((mkRat (138717) 1000000))⟩,
    ⟨146, true, ((mkRat (55981) 500000))⟩,
    ⟨346, true, ((mkRat (23987) 200000))⟩,
    ⟨69, true, ((mkRat (189071) 1000000))⟩,
    ⟨26, true, ((mkRat (165913) 1000000))⟩,
    ⟨268, true, ((mkRat (151977) 1000000))⟩,
    ⟨48, true, ((mkRat (494199) 1000000))⟩,
    ⟨68, false, ((mkRat (520751) 1000000))⟩,
    ⟨29, true, ((mkRat (27999) 62500))⟩,
    ⟨29, false, ((mkRat (596033) 1000000))⟩,
    ⟨249, true, ((mkRat (46231) 125000))⟩,
    ⟨249, false, ((mkRat (43669) 100000))⟩,
    ⟨489, true, ((mkRat (82561) 500000))⟩,
    ⟨246, false, ((mkRat (130349) 1000000))⟩,
    ⟨469, true, ((mkRat (185167) 1000000))⟩,
    ⟨249, false, ((mkRat (101811) 250000))⟩,
    ⟨689, false, ((mkRat (43521) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords_eq : bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords = bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords (24,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput bittt_node_rmmppppmmmmpppmmmmmmHHHHEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords [(0, 12), (12, 12), (24, 10)] bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea2_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHHHEndSigns_checked bittt_node_rmmppppmmmmpppmmmmmmHHHHEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmmmmHHHHEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHH : Branch :=
  .area bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHH_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHH.check .bittt [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (621749) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (473533) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHHEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmHHHHEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
