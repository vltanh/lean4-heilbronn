module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmmHHH in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183615761317) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-16923494727) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-191924042497) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-177484168341) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-43481889459) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-19928132119) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-588472012237) 2000000000000)),
    .box (1, 3, 5) false ((mkRat (-87052440643) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-104740200781) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-3723090197) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-162972707897) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-42274729521) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-104842314801) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-6760147259) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-25805375609) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-14847978403) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-27277275367) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-43551514447) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-3166070157) 25000000000)),
    .box (2, 5, 6) false ((mkRat (1896370783) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-128674304649) 400000000000)),
    .box (2, 5, 8) false ((mkRat (-41043087607) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-97849198999) 400000000000)),
    .box (2, 7, 9) true ((mkRat (580698923) 12500000000)),
    .box (3, 4, 5) true ((mkRat (-92518625787) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-94822931993) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-357224289457) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (-78789941699) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (47809111) 1953125000)),
    .box (4, 5, 7) true ((mkRat (-314865780113) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-206584623759) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-631644069) 5000000000)),
    .box (4, 6, 9) true ((mkRat (42475140537) 2000000000000)),
    .box (5, 8, 9) false ((mkRat (10167673541) 125000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (84920909383) 125000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (166033601) 500000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (472327846329) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (725723538433) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (218603) 500000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (17909276901) 100000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (15460562059) 31250000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (92518625787) 250000000000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (891757) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (783923068289) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197687146413) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (156867522301) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78392590601) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (949367172181) 2000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (87454529759) 125000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (771366350097) 1000000000000)))], #[⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [3, 10, 1, 12, 30], ⟨areaIndex (0, 5, 7), true, ((mkRat (11543) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 6, 7, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (198163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 5, 17, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (58597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [39, 38, 24, 4, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (158763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [16, 9, 25, 0, 18, 7, 31], ⟨areaIndex (1, 5, 8), true, ((mkRat (235253) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [16, 11, 24, 3, 17, 37, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (4033) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [23, 11, 24, 8, 39, 37, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (17927) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [38, 28, 10, 26, 6, 27, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (122601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [31, 38, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (697273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [44, 13, 28], ⟨areaIndex (0, 7, 8), true, ((mkRat (308601) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [24, 17, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (19691) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 17, 40, 2, 4, 15], ⟨areaIndex (3, 4, 6), true, ((mkRat (130401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [30, 41, 10, 1, 3, 46], ⟨areaIndex (0, 5, 7), true, ((mkRat (59471) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [34, 48, 21, 20, 14, 47, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (27301) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [45, 43, 24, 48, 4, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (81527) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [24, 17, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (64501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [15, 38, 52, 4, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (381433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 51, 17, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (131263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [54, 38, 24, 4, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (163299) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [53, 11, 24, 8, 54, 49, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (147421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 17, 55, 2, 4, 15], ⟨areaIndex (3, 4, 6), true, ((mkRat (8207) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [45, 56, 24, 57, 4, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (163313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 58, 17, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (26263) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [20, 21, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (63463) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 60 (2, 3, 4) true, [((mkRat (136537) 200000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 17 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 21 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 22 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 24 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩],
    [⟨0, 1, false, ((mkRat (838641) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (473683) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (47863) 100000))⟩,
    ⟨3, 6, false, ((mkRat (152959) 200000))⟩,
    ⟨4, 7, true, ((mkRat (247053) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (473583) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (119671) 250000))⟩,
    ⟨1, 7, false, ((mkRat (236773) 500000))⟩,
    ⟨2, 6, true, ((mkRat (478703) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478703) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (236773) 500000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183615761317) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-16926544211) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-191924042497) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-88823991327) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-43481889459) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-10245961) 500000000)),
    .box (1, 2, 9) true ((mkRat (-117696651561) 400000000000)),
    .box (1, 3, 5) false ((mkRat (-87052440643) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-104740200781) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-7493700317) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-162972707897) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-42274729521) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-104842314801) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-27112112397) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-129195000937) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-30238659907) 2000000000000)),
    .box (1, 8, 9) false ((mkRat (-27277275367) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-43551514447) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-25330053839) 200000000000)),
    .box (2, 5, 6) false ((mkRat (2355652911) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-128674304649) 400000000000)),
    .box (2, 5, 8) false ((mkRat (-41043087607) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-97849198999) 400000000000)),
    .box (2, 7, 9) true ((mkRat (580698923) 12500000000)),
    .box (3, 4, 5) true ((mkRat (-92518625787) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-94822931993) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-357224289457) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (-15786155491) 200000000000)),
    .box (3, 6, 9) false ((mkRat (77827197) 3200000000)),
    .box (4, 5, 7) true ((mkRat (-314865780113) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-206584623759) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-126584921979) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (5267920621) 250000000000)),
    .box (5, 8, 9) false ((mkRat (10167673541) 125000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (84920909383) 125000000000))],
   ⟨[(.cost (1, 3, 6) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 7, false, ((mkRat (473533) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478703) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (473533) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478483) 1000000), (mkRat (152963) 200000)), ((mkRat (123521) 500000), (mkRat (473959) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds4_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (166033601) 500000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (472327846329) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (725723538433) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (218603) 500000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (17909276901) 100000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (15460562059) 31250000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (92518625787) 250000000000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (891757) 1000000))⟩,
    ⟨18, false, ((mkRat (783923068289) 1000000000000))⟩,
    ⟨34, false, ((mkRat (197687146413) 200000000000))⟩,
    ⟨37, false, ((mkRat (156867522301) 200000000000))⟩,
    ⟨48, false, ((mkRat (78392590601) 100000000000))⟩,
    ⟨234, false, ((mkRat (949367172181) 2000000000000))⟩,
    ⟨345, false, ((mkRat (87454529759) 125000000000))⟩,
    ⟨358, false, ((mkRat (771366350097) 1000000000000))⟩,
    ⟨57, true, ((mkRat (11543) 100000))⟩,
    ⟨35, true, ((mkRat (198163) 1000000))⟩,
    ⟨346, true, ((mkRat (58597) 500000))⟩,
    ⟨36, true, ((mkRat (158763) 1000000))⟩,
    ⟨158, true, ((mkRat (235253) 1000000))⟩,
    ⟨156, true, ((mkRat (4033) 31250))⟩,
    ⟨456, true, ((mkRat (17927) 125000))⟩,
    ⟨79, true, ((mkRat (122601) 1000000))⟩,
    ⟨345, false, ((mkRat (697273) 1000000))⟩,
    ⟨78, true, ((mkRat (308601) 1000000))⟩,
    ⟨135, true, ((mkRat (19691) 62500))⟩,
    ⟨346, true, ((mkRat (130401) 1000000))⟩,
    ⟨57, true, ((mkRat (59471) 500000))⟩,
    ⟨156, true, ((mkRat (27301) 200000))⟩,
    ⟨36, true, ((mkRat (81527) 500000))⟩,
    ⟨135, true, ((mkRat (64501) 200000))⟩,
    ⟨345, true, ((mkRat (381433) 1000000))⟩,
    ⟨346, true, ((mkRat (131263) 1000000))⟩,
    ⟨36, true, ((mkRat (163299) 1000000))⟩,
    ⟨456, true, ((mkRat (147421) 1000000))⟩,
    ⟨346, true, ((mkRat (8207) 62500))⟩,
    ⟨36, true, ((mkRat (163313) 1000000))⟩,
    ⟨346, true, ((mkRat (26263) 200000))⟩,
    ⟨234, true, ((mkRat (63463) 200000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records = bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records [(0, 12), (12, 12)] bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area1_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors (0,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Factors0_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (47863) 100000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (473683) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.updates.drop 5).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478703) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (236773) 500000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmHHHStage0CutBox2 = bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cut1_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cut2_checked)))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmHHHStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478703) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (236773) 500000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Area_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.factors (0,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.area.records) = true := by
  apply list_all_of_slices [(0, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Factors0_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.updates.drop 0).take 1
def bittt_node_rmmppppmmmmpppmmmmmmHHHStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (838641) 1000000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478703) 1000000), (mkRat (152959) 200000)), ((mkRat (247053) 1000000), (mkRat (473533) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (43613) 62500), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.final := by
  exact bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Cut1_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHHHStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmHHHStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHHHStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
