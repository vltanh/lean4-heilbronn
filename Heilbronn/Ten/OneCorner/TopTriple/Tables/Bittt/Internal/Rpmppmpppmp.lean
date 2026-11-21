module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmppmpppmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-72365999987) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-113773915437) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-35945530291) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-651977849) 2500000000)),
    .box (0, 4, 9) false ((mkRat (-3114279209) 20000000000)),
    .box (0, 5, 8) true ((mkRat (9071134621) 500000000000)),
    .box (0, 5, 9) true ((mkRat (-17718286427) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-50612853403) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-34792709703) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-1710550837) 40000000000)),
    .box (1, 3, 9) true ((mkRat (16892932293) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (31704107157) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-223594520401) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-190094575157) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-33677878389) 250000000000)),
    .box (1, 6, 8) true ((mkRat (3405773539) 62500000000)),
    .box (1, 6, 9) true ((mkRat (41229392207) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (11436086649) 200000000000)),
    .box (2, 5, 6) false ((mkRat (9970216887) 125000000000)),
    .box (2, 5, 7) false ((mkRat (43617148001) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (13995132657) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-113309270451) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-306723918169) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-36148841407) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-51768914739) 250000000000)),
    .box (3, 6, 8) false ((mkRat (30134745419) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-191688563817) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-1126335129) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-2615869) 1953125000)),
    .box (4, 6, 9) true ((mkRat (4354240131) 50000000000)),
    .box (5, 7, 9) true ((mkRat (-39577808523) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (25444226301) 1000000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (183070262139) 200000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (35945530291) 200000000000))),
    (.floor (0, 4, 6) false, ((mkRat (651977849) 2500000000))),
    (.floor (0, 4, 7) false, ((mkRat (71509977997) 100000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (306723918169) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197908676297) 200000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (14980216529) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (157353970393) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (188945360723) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (165896921279) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (537592731699) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (14802673159) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (402502947327) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (11278218781) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (698629249809) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (138590797363) 200000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (585872242517) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (780002279813) 1000000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (547576208607) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (112030837043) 200000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [41, 4, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (44801) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 29, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (143843) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [47, 33, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (143843) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [53, 29, 35], ⟨areaIndex (4, 5, 6), false, ((mkRat (408003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 12, 4, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (192727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 14, 42], ⟨areaIndex (0, 5, 8), true, ((mkRat (61073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 10, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (108521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 26, 27, 31, 54], ⟨areaIndex (4, 5, 9), true, ((mkRat (133663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [19, 12, 27, 4, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (86559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 28, 35, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (161543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [20, 11, 65, 5, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (23341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [29, 36, 30, 35, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (12719) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [27, 13, 29, 12, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (19103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 15, 33, 7, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (15727) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [36, 10, 30, 12, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (16403) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 22, 36, 3, 61, 20, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (85401) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 33, 16, 21, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (163643) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [5, 37, 24, 61, 7, 36, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (146977) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [60, 40, 27, 16, 12, 34, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (6011) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 60], ⟨areaIndex (3, 4, 5), false, ((mkRat (703817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [66, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (69841) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [64, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (179559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [24, 45, 73], ⟨areaIndex (0, 3, 6), false, ((mkRat (147377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 62, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (201521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 73, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (332977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 69, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (34327) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 72, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (349643) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [53, 70, 68], ⟨areaIndex (4, 6, 7), false, ((mkRat (260229) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 63, 74], ⟨areaIndex (4, 5, 8), true, ((mkRat (322839) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [68, 36, 67], ⟨areaIndex (5, 7, 8), true, ((mkRat (63141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [41, 20, 9, 76, 6, 82], ⟨areaIndex (3, 6, 8), true, ((mkRat (163933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [78, 66, 11, 4, 7, 73], ⟨areaIndex (0, 5, 9), true, ((mkRat (132671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [78, 66, 11, 4, 57, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (379161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [78, 66, 11, 4, 16, 72, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (6509) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 80, 62, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (104279) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [48, 34, 16, 62, 11, 70, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (20241) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 86, 66, 7, 87, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (45761) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 91, 24, 66, 3, 60, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (321429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [52, 91, 24, 66, 25, 85, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (128351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [83, 38, 33, 31, 70, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (3833) 25000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 94, 36, 68, 27, 84], ⟨areaIndex (4, 5, 6), true, ((mkRat (17027) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 94, 36, 68, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (250821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 24, 92], ⟨areaIndex (0, 3, 6), false, ((mkRat (553441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 71, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (392153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 92, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (92261) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 66, 96], ⟨areaIndex (3, 4, 5), true, ((mkRat (178317) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [66, 86, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (350297) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 95, 89], ⟨areaIndex (4, 5, 8), true, ((mkRat (5476) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 93, 98], ⟨areaIndex (0, 4, 5), true, ((mkRat (51957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 71, 98], ⟨areaIndex (0, 5, 8), true, ((mkRat (3633) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 92, 98], ⟨areaIndex (0, 5, 9), true, ((mkRat (73689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 96, 27, 31, 97], ⟨areaIndex (4, 5, 9), true, ((mkRat (40057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [101, 12, 27, 4, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (22719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 103, 68, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (174981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [29, 36, 30, 68, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (27743) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 100, 33, 7, 90], ⟨areaIndex (3, 7, 9), true, ((mkRat (47403) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 99, 30, 77, 82, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (178579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 77, 112, 12, 102, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (28603) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 82, 36, 3, 105, 20, 75], ⟨areaIndex (0, 6, 8), true, ((mkRat (93177) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 100, 20, 92, 81, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (106921) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 33, 16, 81, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (5311) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 104], ⟨areaIndex (3, 4, 5), false, ((mkRat (172179) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [113, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (75103) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [108, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (45969) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 114, 110], ⟨areaIndex (0, 7, 8), true, ((mkRat (418069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 92, 115], ⟨areaIndex (0, 7, 9), true, ((mkRat (76593) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 113, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (382393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 111, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (93903) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 116, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (22247) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [113, 112, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (385991) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 107, 89], ⟨areaIndex (4, 5, 8), true, ((mkRat (89343) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 115], ⟨areaIndex (4, 6, 7), true, ((mkRat (292921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 122, 104, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (514151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 93, 118, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (93457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [98, 113, 11, 4, 57, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (183187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [98, 113, 11, 4, 16, 116, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (10593) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 127, 13, 93, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (561451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 127, 13, 93, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (48441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 121, 62, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (471407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 112, 113, 3, 104, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (167507) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 112, 113, 7, 106, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (23459) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [97, 115, 33, 31, 109, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (161101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 110, 36, 133, 27, 126], ⟨areaIndex (4, 5, 6), true, ((mkRat (177031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 110, 36, 133, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (499511) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 129, 136], ⟨areaIndex (0, 3, 6), false, ((mkRat (137089) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [127, 135, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (144187) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 136, 115], ⟨areaIndex (0, 7, 9), true, ((mkRat (387593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 113, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (384443) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 137, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (360031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 135, 140], ⟨areaIndex (0, 4, 5), true, ((mkRat (212059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 114, 140], ⟨areaIndex (0, 5, 8), true, ((mkRat (74653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 136, 140], ⟨areaIndex (0, 5, 9), true, ((mkRat (149529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 141, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (108909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 138, 27, 31, 139], ⟨areaIndex (4, 5, 9), true, ((mkRat (16217) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [143, 12, 27, 4, 128], ⟨areaIndex (3, 5, 7), true, ((mkRat (195069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 144, 133, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (177491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [127, 36, 30, 133, 130], ⟨areaIndex (6, 7, 8), true, ((mkRat (37033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 142, 33, 7, 134], ⟨areaIndex (3, 7, 9), true, ((mkRat (106689) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 120, 30, 119, 124, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (36857) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 119, 154, 12, 125, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (60429) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 124, 36, 3, 146, 20, 117], ⟨areaIndex (0, 6, 8), true, ((mkRat (19183) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 142, 20, 136, 123, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (29101) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 33, 16, 123, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (173127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 145], ⟨areaIndex (3, 4, 5), false, ((mkRat (136897) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [155, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (153429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [150, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (381069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 148, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (201909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 156, 152], ⟨areaIndex (0, 7, 8), true, ((mkRat (216481) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 136, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (99269) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 155, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (391349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 153, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (199689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 158, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (359127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [155, 154, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (398143) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 149, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (3611) 10000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 157], ⟨areaIndex (4, 6, 7), true, ((mkRat (75601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 165, 145, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (101039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 135, 160, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (94063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [140, 155, 11, 4, 132, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (355237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [140, 155, 11, 4, 16, 158, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (106589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 170, 13, 135, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (17249) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 170, 13, 135, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (97813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 164, 148, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (28581) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 154, 155, 3, 145, 162], ⟨areaIndex (0, 4, 6), true, ((mkRat (339891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 154, 155, 7, 147, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (47173) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 152, 36, 176, 27, 169], ⟨areaIndex (4, 5, 6), true, ((mkRat (44569) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 152, 36, 176, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (24903) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 172, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (54673) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [170, 178, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (147059) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 179, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (24881) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 155, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (196067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 178, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (213519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 156, 182], ⟨areaIndex (0, 5, 8), true, ((mkRat (150681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 179, 182], ⟨areaIndex (0, 5, 9), true, ((mkRat (150147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 183, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (21973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 180, 27, 31, 181], ⟨areaIndex (4, 5, 9), true, ((mkRat (1303) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [185, 12, 27, 4, 171], ⟨areaIndex (3, 5, 7), true, ((mkRat (199943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [170, 36, 30, 176, 173], ⟨areaIndex (6, 7, 8), true, ((mkRat (155989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 184, 33, 7, 177], ⟨areaIndex (3, 7, 9), true, ((mkRat (111049) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 163, 30, 161, 167, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (189981) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 161, 194, 12, 168, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (62437) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 167, 36, 3, 187, 20, 159], ⟨areaIndex (0, 6, 8), true, ((mkRat (96817) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 184, 20, 179, 166, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (12231) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 33, 16, 166, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (8773) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 167, 11, 162, 195, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (178837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 186], ⟨areaIndex (3, 4, 5), false, ((mkRat (27321) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [195, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (155437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [191, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (385943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [194, 201, 196], ⟨areaIndex (0, 3, 8), true, ((mkRat (694489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 189, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (40573) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 196, 192], ⟨areaIndex (0, 7, 8), true, ((mkRat (442623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 179, 197], ⟨areaIndex (0, 7, 9), true, ((mkRat (202001) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 195, 199], ⟨areaIndex (3, 4, 5), true, ((mkRat (396711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 193, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (204049) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 198, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (18073) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [195, 194, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (81571) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 190, 174], ⟨areaIndex (4, 5, 8), true, ((mkRat (11327) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 197], ⟨areaIndex (4, 6, 7), true, ((mkRat (30831) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 207, 186, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (499833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 178, 201, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (2361) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [182, 195, 11, 4, 175, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (348367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [182, 195, 11, 4, 16, 198, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (53513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 212, 13, 178, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (273031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 212, 13, 178, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (98393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 206, 189, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (45037) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 194, 195, 3, 186, 204], ⟨areaIndex (0, 4, 6), true, ((mkRat (342347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 194, 195, 7, 188, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (94663) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [181, 197, 33, 31, 199, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (8149) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 192, 36, 218, 27, 211], ⟨areaIndex (4, 5, 6), true, ((mkRat (178889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 192, 36, 218, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (497157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 214, 221], ⟨areaIndex (0, 3, 6), false, ((mkRat (545719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [212, 220, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (743657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 221, 197], ⟨areaIndex (0, 7, 9), true, ((mkRat (101159) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 195, 223], ⟨areaIndex (3, 4, 5), true, ((mkRat (396763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 222, 216], ⟨areaIndex (4, 5, 8), true, ((mkRat (181503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 220, 225], ⟨areaIndex (0, 4, 5), true, ((mkRat (214333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 221, 225], ⟨areaIndex (0, 5, 9), true, ((mkRat (75267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 226, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (220843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [228, 12, 27, 4, 213], ⟨areaIndex (3, 5, 7), true, ((mkRat (202949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [229, 11, 230, 36, 215], ⟨areaIndex (0, 5, 8), true, ((mkRat (77063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [212, 36, 30, 218, 215], ⟨areaIndex (6, 7, 8), true, ((mkRat (161107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 227, 33, 7, 219], ⟨areaIndex (3, 7, 9), true, ((mkRat (14179) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 205, 30, 202, 209, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (192593) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 202, 237, 12, 210, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (12709) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 209, 36, 3, 234, 20, 200], ⟨areaIndex (0, 6, 8), true, ((mkRat (97417) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 227, 20, 221, 208, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (124849) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [203, 33, 16, 208, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (44091) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 209, 11, 204, 238, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (180271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 230], ⟨areaIndex (3, 4, 5), false, ((mkRat (682211) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [238, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (31309) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [233, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (388949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [237, 244, 239], ⟨areaIndex (0, 3, 8), true, ((mkRat (700517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 232, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (406843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 239, 235], ⟨areaIndex (0, 7, 8), true, ((mkRat (448941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 221, 240], ⟨areaIndex (0, 7, 9), true, ((mkRat (16287) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 238, 242], ⟨areaIndex (3, 4, 5), true, ((mkRat (400361) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 236, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (6451) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 241, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (90591) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [238, 237, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (412683) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 240], ⟨areaIndex (4, 6, 7), true, ((mkRat (310849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 250, 230, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (496183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 220, 244, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (94649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [225, 238, 11, 4, 217, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (344097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [225, 238, 11, 4, 16, 241, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (53603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 254, 13, 220, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (543523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 254, 13, 220, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (49321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 249, 232, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (447197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 237, 238, 3, 230, 247], ⟨areaIndex (0, 4, 6), true, ((mkRat (171861) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 237, 238, 7, 231, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (189649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [224, 240, 33, 31, 242, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (20443) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 235, 36, 260, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (7762) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 256, 263], ⟨areaIndex (0, 3, 6), false, ((mkRat (545187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [254, 262, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (747571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 263, 240], ⟨areaIndex (0, 7, 9), true, ((mkRat (203749) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 264, 258], ⟨areaIndex (4, 5, 8), true, ((mkRat (291) 800))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 262, 266], ⟨areaIndex (0, 4, 5), true, ((mkRat (214777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 263, 266], ⟨areaIndex (0, 5, 9), true, ((mkRat (9421) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 267, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (55341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [250, 12, 27, 4, 255], ⟨areaIndex (3, 5, 7), true, ((mkRat (205117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [269, 11, 270, 36, 257], ⟨areaIndex (0, 5, 8), true, ((mkRat (3909) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [254, 36, 30, 260, 257], ⟨areaIndex (6, 7, 8), true, ((mkRat (81997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 268, 33, 7, 261], ⟨areaIndex (3, 7, 9), true, ((mkRat (229069) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 248, 30, 245, 252, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (48547) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 245, 277, 12, 253, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (8019) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 252, 36, 3, 274, 20, 243], ⟨areaIndex (0, 6, 8), true, ((mkRat (39099) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 268, 20, 263, 251, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (31541) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [246, 33, 16, 251, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (11089) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 252, 11, 247, 278, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (181033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 270], ⟨areaIndex (3, 4, 5), false, ((mkRat (681767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [278, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (4911) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [273, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (391117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [277, 284, 279], ⟨areaIndex (0, 3, 8), true, ((mkRat (703987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 272, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (101841) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 279, 275], ⟨areaIndex (0, 7, 8), true, ((mkRat (452489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 263, 280], ⟨areaIndex (0, 7, 9), true, ((mkRat (408813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 278, 282], ⟨areaIndex (3, 4, 5), true, ((mkRat (402337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 276, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (415069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 281, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (11357) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [278, 277, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (103873) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 280], ⟨areaIndex (4, 6, 7), true, ((mkRat (78041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 290, 270, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (494207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 262, 284, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (94763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [266, 278, 11, 4, 259, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (342227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [266, 278, 11, 4, 16, 281, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (107401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 294, 13, 262, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (8472) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 294, 13, 262, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (98771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 289, 272, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (445559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 277, 278, 3, 270, 287], ⟨areaIndex (0, 4, 6), true, ((mkRat (172229) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 277, 278, 7, 271, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (94919) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [265, 280, 33, 31, 282, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (32763) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 275, 36, 300, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (496567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 296, 303], ⟨areaIndex (0, 3, 6), false, ((mkRat (136221) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [294, 302, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (374811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 303, 280], ⟨areaIndex (0, 7, 9), true, ((mkRat (204501) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 304, 298], ⟨areaIndex (4, 5, 8), true, ((mkRat (45527) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 302, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (107511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 303, 306], ⟨areaIndex (0, 5, 9), true, ((mkRat (37713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 307, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (221637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [290, 12, 27, 4, 295], ⟨areaIndex (3, 5, 7), true, ((mkRat (51577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [309, 11, 310, 36, 297], ⟨areaIndex (0, 5, 8), true, ((mkRat (157407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [294, 36, 30, 300, 297], ⟨areaIndex (6, 7, 8), true, ((mkRat (165353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 308, 33, 7, 301], ⟨areaIndex (3, 7, 9), true, ((mkRat (9209) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [20, 288, 30, 285, 292, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (97639) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 285, 317, 12, 293, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (64543) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 292, 36, 3, 314, 20, 283], ⟨areaIndex (0, 6, 8), true, ((mkRat (195909) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 308, 20, 303, 291, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (15851) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [286, 33, 16, 291, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (177981) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 292, 11, 287, 318, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (36309) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 310], ⟨areaIndex (3, 4, 5), false, ((mkRat (340761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [318, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (157543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [313, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (98077) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [317, 324, 319], ⟨areaIndex (0, 3, 8), true, ((mkRat (706273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 312, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (407637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 303, 320], ⟨areaIndex (0, 7, 9), true, ((mkRat (204823) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 318, 322], ⟨areaIndex (3, 4, 5), true, ((mkRat (403631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 316, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (16649) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 321, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (363981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [318, 317, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (104341) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 320], ⟨areaIndex (4, 6, 7), true, ((mkRat (39101) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 329, 310, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (492913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 302, 324, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (23709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [306, 318, 11, 4, 299, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (341249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [306, 318, 11, 4, 16, 321, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (6719) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 333, 13, 302, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (135391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 333, 13, 302, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (49417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 328, 312, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (222363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 317, 318, 3, 310, 327], ⟨areaIndex (0, 4, 6), true, ((mkRat (86223) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 317, 318, 7, 311, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (94981) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [305, 320, 33, 31, 322, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (163977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 315, 36, 339, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (496469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 335, 342], ⟨areaIndex (0, 3, 6), false, ((mkRat (544687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [333, 341, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (7507) 10000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 342, 320], ⟨areaIndex (0, 7, 9), true, ((mkRat (40977) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 343, 337], ⟨areaIndex (4, 5, 8), true, ((mkRat (364481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 341, 345], ⟨areaIndex (0, 4, 5), true, ((mkRat (107587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 342, 345], ⟨areaIndex (0, 5, 9), true, ((mkRat (150927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 346, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (221781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [329, 12, 27, 4, 334], ⟨areaIndex (3, 5, 7), true, ((mkRat (103547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [348, 11, 349, 36, 336], ⟨areaIndex (0, 5, 8), true, ((mkRat (39493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [20, 319, 30, 324, 338], ⟨areaIndex (3, 6, 8), true, ((mkRat (97983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [333, 36, 30, 339, 336], ⟨areaIndex (6, 7, 8), true, ((mkRat (83027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 347, 33, 7, 340], ⟨areaIndex (3, 7, 9), true, ((mkRat (230817) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 325, 354, 12, 332, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (129569) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 331, 36, 3, 353, 20, 323], ⟨areaIndex (0, 6, 8), true, ((mkRat (196133) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 347, 20, 342, 330, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (63577) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [326, 33, 16, 330, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (178319) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 331, 11, 327, 357, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (90923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 349], ⟨areaIndex (3, 4, 5), false, ((mkRat (68137) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [357, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (315569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [352, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (196547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [354, 363, 358], ⟨areaIndex (0, 3, 8), true, ((mkRat (176917) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 351, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (407781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 342, 359], ⟨areaIndex (0, 7, 9), true, ((mkRat (102529) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 357, 361], ⟨areaIndex (3, 4, 5), true, ((mkRat (80883) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 356, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (416817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 360, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (364319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [357, 354, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (83707) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 359], ⟨areaIndex (4, 6, 7), true, ((mkRat (156577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 368, 349, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (492129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 341, 363, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (47441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [345, 357, 11, 4, 338, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (21297) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [345, 357, 11, 4, 16, 360, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (107567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 372, 13, 341, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (270609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [47, 372, 13, 341, 12, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (24717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 367, 351, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (13883) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 354, 357, 3, 349, 366], ⟨areaIndex (0, 4, 6), true, ((mkRat (345157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 354, 357, 7, 350, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (4751) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [344, 359, 33, 31, 361, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 355, 36, 378, 53, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (15513) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 374, 381], ⟨areaIndex (0, 3, 6), false, ((mkRat (544563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [372, 380, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (751311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 381, 359], ⟨areaIndex (0, 7, 9), true, ((mkRat (205097) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 382, 376], ⟨areaIndex (4, 5, 8), true, ((mkRat (45579) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 380, 384], ⟨areaIndex (0, 4, 5), true, ((mkRat (53817) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 381, 384], ⟨areaIndex (0, 5, 9), true, ((mkRat (6039) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 385, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (110931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [368, 12, 27, 4, 373], ⟨areaIndex (3, 5, 7), true, ((mkRat (51893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [387, 11, 388, 36, 375], ⟨areaIndex (0, 5, 8), true, ((mkRat (158269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [20, 358, 30, 363, 377], ⟨areaIndex (3, 6, 8), true, ((mkRat (196379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 386, 33, 7, 379], ⟨areaIndex (3, 7, 9), true, ((mkRat (4623) 20000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 364, 393, 12, 371, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (1039) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 370, 36, 3, 392, 20, 362], ⟨areaIndex (0, 6, 8), true, ((mkRat (196263) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 386, 20, 381, 369, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (6367) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [365, 33, 16, 369, 7, 32, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (89257) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 370, 11, 366, 395, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (182031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 388], ⟨areaIndex (3, 4, 5), false, ((mkRat (170319) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [395, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (2527) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [391, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (98393) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 390, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (203931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 381, 397], ⟨areaIndex (0, 7, 9), true, ((mkRat (20519) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 394, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (8343) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 398, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (182257) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [395, 393, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (209627) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 397], ⟨areaIndex (4, 6, 7), true, ((mkRat (15667) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 20, 380, 401, 7, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (9491) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [384, 395, 11, 4, 377, 20], ⟨areaIndex (4, 5, 6), false, ((mkRat (340479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [384, 395, 11, 4, 16, 398, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (26901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 408, 13, 380, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (67629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 404, 390, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (55499) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 36, 393, 395, 3, 388, 403], ⟨areaIndex (0, 4, 6), true, ((mkRat (345321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 36, 393, 395, 7, 389, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (23761) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [383, 397, 33, 31, 399, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (82059) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [45, 409, 415], ⟨areaIndex (0, 3, 6), false, ((mkRat (544487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [408, 414, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (751661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 415, 397], ⟨areaIndex (0, 7, 9), true, ((mkRat (102607) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 416, 411], ⟨areaIndex (4, 5, 8), true, ((mkRat (182361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 414, 417], ⟨areaIndex (0, 4, 5), true, ((mkRat (107663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 418, 33, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (221909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [420, 11, 421, 36, 410], ⟨areaIndex (0, 5, 8), true, ((mkRat (39609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [20, 396, 30, 401, 412], ⟨areaIndex (3, 6, 8), true, ((mkRat (196627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 419, 33, 7, 413], ⟨areaIndex (3, 7, 9), true, ((mkRat (231337) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 402, 424, 12, 407, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (130061) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 406, 36, 3, 423, 20, 400], ⟨areaIndex (0, 6, 8), true, ((mkRat (9817) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 23, 419, 20, 415, 405, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (63723) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [3, 36, 406, 11, 403, 426, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (182141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [426, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (316061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [424, 430, 427], ⟨areaIndex (0, 3, 8), true, ((mkRat (177257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 415, 428], ⟨areaIndex (0, 7, 9), true, ((mkRat (205267) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 426, 429], ⟨areaIndex (3, 4, 5), true, ((mkRat (202601) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 425, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (417337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [426, 424, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (52461) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 428], ⟨areaIndex (4, 6, 7), true, ((mkRat (156723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 433, 421, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (245671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 436, 13, 414, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (270463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [47, 33, 432, 422, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (221919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [48, 34, 16, 422, 11, 429, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (51649) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 431 (0, 3, 8) true, [((mkRat (-177257) 250000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 434 (3, 4, 7) false, [((mkRat (-1417337) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 30 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 36 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 440 (5, 6, 9) true, [((mkRat (-51649) 500000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 12 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 430 (0, 3, 6) true, [((mkRat (-316061) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 421 (0, 4, 5) false, [((mkRat (-107663) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 437 (0, 4, 5) false, [((mkRat (245671) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 438 (0, 4, 6) false, [((mkRat (270463) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 439 (0, 4, 9) false, [((mkRat (221919) 500000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 435 (3, 5, 8) false, [((mkRat (-52461) 125000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 27 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 436 (4, 6, 7) true, [((mkRat (-156723) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 2 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 11 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 11, true, ((mkRat (764301) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (893301) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (568041) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (109663) 250000))⟩,
    ⟨4, 10, true, ((mkRat (265479) 500000))⟩,
    ⟨5, 12, true, ((mkRat (84983) 250000))⟩,
    ⟨6, 0, false, ((mkRat (92587) 100000))⟩,
    ⟨7, 6, true, ((mkRat (99313) 250000))⟩,
    ⟨8, 6, true, ((mkRat (199549) 500000))⟩,
    ⟨9, 4, true, ((mkRat (224897) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (357609) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (113509) 500000))⟩,
    ⟨12, 4, false, ((mkRat (268247) 500000))⟩,
    ⟨13, 6, false, ((mkRat (677343) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (314013) 500000))⟩,
    ⟨15, 4, false, ((mkRat (5299) 10000))⟩,
    ⟨16, 3, false, ((mkRat (212629) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (211729) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (225739) 250000))⟩,
    ⟨17, 7, false, ((mkRat (305981) 500000))⟩,
    ⟨18, 0, true, ((mkRat (109663) 250000))⟩,
    ⟨1, 1, false, ((mkRat (446631) 500000))⟩,
    ⟨3, 1, true, ((mkRat (10981) 25000))⟩,
    ⟨19, 1, true, ((mkRat (45591) 100000))⟩,
    ⟨4, 10, true, ((mkRat (534757) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (457319) 500000))⟩,
    ⟨20, 4, true, ((mkRat (113943) 500000))⟩,
    ⟨7, 6, true, ((mkRat (12583) 31250))⟩,
    ⟨21, 5, true, ((mkRat (29181) 250000))⟩,
    ⟨10, 7, true, ((mkRat (357979) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (671047) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (125547) 200000))⟩,
    ⟨15, 4, false, ((mkRat (529857) 1000000))⟩,
    ⟨16, 3, false, ((mkRat (212167) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (105807) 500000))⟩,
    ⟨16, 8, true, ((mkRat (903361) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (61149) 100000))⟩,
    ⟨18, 0, true, ((mkRat (45591) 100000))⟩,
    ⟨0, 11, true, ((mkRat (382349) 500000))⟩,
    ⟨22, 3, true, ((mkRat (101679) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (893207) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (568679) 1000000))⟩,
    ⟨23, 9, false, ((mkRat (110069) 125000))⟩,
    ⟨19, 1, true, ((mkRat (228131) 500000))⟩,
    ⟨4, 10, true, ((mkRat (134061) 250000))⟩,
    ⟨5, 12, true, ((mkRat (340981) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (228593) 250000))⟩,
    ⟨24, 13, false, ((mkRat (172931) 200000))⟩,
    ⟨20, 4, true, ((mkRat (57237) 250000))⟩,
    ⟨7, 6, true, ((mkRat (10099) 25000))⟩,
    ⟨21, 5, true, ((mkRat (58417) 500000))⟩,
    ⟨10, 7, true, ((mkRat (71623) 200000))⟩,
    ⟨25, 13, true, ((mkRat (729497) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (83833) 125000))⟩,
    ⟨14, 12, false, ((mkRat (62729) 100000))⟩,
    ⟨15, 4, false, ((mkRat (529843) 1000000))⟩,
    ⟨16, 3, false, ((mkRat (211883) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (8421) 40000))⟩,
    ⟨16, 8, true, ((mkRat (904701) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (610883) 1000000))⟩,
    ⟨18, 0, true, ((mkRat (228131) 500000))⟩,
    ⟨26, 2, false, ((mkRat (49581) 125000))⟩],
    [((mkRat (228131) 500000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (49581) 125000)), ((mkRat (101679) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]⟩⟩

def bittt_node_rpmppmpppmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-719511451) 7812500000)),
    .box (0, 3, 9) true ((mkRat (-6008545951) 12500000000)),
    .box (0, 4, 5) false ((mkRat (-7373653257) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-274524277311) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-31555060927) 200000000000)),
    .box (0, 5, 8) true ((mkRat (2560164699) 250000000000)),
    .box (0, 5, 9) true ((mkRat (-17478325953) 500000000000)),
    .box (0, 6, 9) true ((mkRat (1770263779) 20000000000)),
    .box (0, 7, 9) true ((mkRat (-107615201317) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-146651834807) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-59149078649) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (2085238189) 250000000000)),
    .box (1, 5, 6) true ((mkRat (10402843531) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-248056156953) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-50597699289) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-71021864641) 500000000000)),
    .box (1, 6, 8) true ((mkRat (115108749) 10000000000)),
    .box (1, 6, 9) true ((mkRat (20505024291) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (13800546493) 250000000000)),
    .box (2, 5, 6) false ((mkRat (55960260573) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (6199487293) 500000000000)),
    .box (2, 5, 8) false ((mkRat (16059095753) 250000000000)),
    .box (2, 5, 9) false ((mkRat (1098646401) 12500000000)),
    .box (2, 6, 7) false ((mkRat (28199377419) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-159606252161) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-65122396939) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-19532765187) 100000000000)),
    .box (3, 5, 9) false ((mkRat (-55974906141) 250000000000)),
    .box (3, 6, 8) false ((mkRat (54575881) 3125000000)),
    .box (4, 5, 7) true ((mkRat (-40981966539) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-1591050967) 100000000000)),
    .box (4, 6, 7) true ((mkRat (-67054332389) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (73867410377) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (-41898495341) 500000000000)),
    .box (6, 7, 9) true ((mkRat (207571199) 250000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (114494628977) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (7373653257) 40000000000))),
    (.floor (0, 4, 6) false, ((mkRat (274524277311) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (89765875073) 125000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (65122396939) 200000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197882941541) 200000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (2844143721) 5000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47208715919) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (165831434599) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (258981717857) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (942177287959) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (401253136029) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (553115474537) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (173762324581) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (697498645487) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (17231436527) 25000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (58167937301) 100000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (389082268387) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (67764593689) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [41, 4, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (356037) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [46, 30, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (285089) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [53, 30, 36], ⟨areaIndex (4, 5, 6), false, ((mkRat (81233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 9, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (48659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 12, 4, 10, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (146699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 14, 42], ⟨areaIndex (0, 5, 8), true, ((mkRat (128669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 15, 42], ⟨areaIndex (0, 5, 9), true, ((mkRat (128669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 10, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (108939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [24, 28, 20, 34, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (33987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [20, 12, 28, 4, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (18307) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 14, 31, 5, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (151689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [30, 37, 31, 36, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (25553) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [28, 13, 30, 12, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (48021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 16, 34, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (81799) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 59, 65, 12, 25, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (19377) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 10, 31, 12, 29, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (683) 4000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 23, 37, 3, 60, 21, 55], ⟨areaIndex (0, 6, 8), true, ((mkRat (172871) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 34, 17, 22, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (32909) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 5 8 9), [60, 34, 17, 28, 61, 33, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (5869) 62500))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [5, 73, 26, 60, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (149011) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [58, 40, 28, 17, 12, 35, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (48447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (701779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [69, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (56577) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [64, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (36907) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 62, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (201939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 74, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (335011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 68, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (174799) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 72, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (70109) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [53, 70, 67], ⟨areaIndex (4, 6, 7), false, ((mkRat (511373) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 63, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (162921) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [67, 37, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (316807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [41, 21, 9, 77, 6, 82], ⟨areaIndex (3, 6, 8), true, ((mkRat (165457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [42, 69, 11, 4, 7, 74], ⟨areaIndex (0, 5, 9), true, ((mkRat (137827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [42, 69, 11, 4, 56, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (92133) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [42, 69, 11, 4, 17, 72, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (104697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 80, 62, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (514167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [47, 35, 17, 62, 11, 70, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (10201) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 86, 69, 7, 87, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (46213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 91, 26, 69, 3, 58, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (162503) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [52, 91, 26, 69, 27, 85, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (64391) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [83, 38, 34, 32, 70, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (78633) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [54, 94, 37, 67, 28, 84], ⟨areaIndex (4, 5, 6), true, ((mkRat (88391) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 94, 37, 67, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (98067) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 26, 92], ⟨areaIndex (0, 3, 6), false, ((mkRat (275653) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 71, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (394653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 92, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (92713) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [21, 69, 96], ⟨areaIndex (3, 4, 5), true, ((mkRat (366667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [69, 86, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (177671) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 95, 89], ⟨areaIndex (4, 5, 8), true, ((mkRat (354963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 93, 98], ⟨areaIndex (0, 4, 5), true, ((mkRat (104669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 71, 98], ⟨areaIndex (0, 5, 8), true, ((mkRat (18279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 92, 98], ⟨areaIndex (0, 5, 9), true, ((mkRat (148253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 96, 28, 32, 97], ⟨areaIndex (4, 5, 9), true, ((mkRat (165157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [101, 12, 28, 4, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (95221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 103, 67, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (181941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [30, 37, 31, 67, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (28623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 100, 34, 7, 90], ⟨areaIndex (3, 7, 9), true, ((mkRat (38521) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [21, 99, 31, 78, 82, 13, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (91423) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 78, 112, 12, 102, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (60697) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 82, 37, 3, 105, 21, 76], ⟨areaIndex (0, 6, 8), true, ((mkRat (11701) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 100, 21, 92, 81, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (21783) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 34, 17, 81, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (85757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 104], ⟨areaIndex (3, 4, 5), false, ((mkRat (687077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [113, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (153697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [108, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (188221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 114, 110], ⟨areaIndex (0, 7, 8), true, ((mkRat (423331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 92, 115], ⟨areaIndex (0, 7, 9), true, ((mkRat (386767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 113, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (79267) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 111, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (75721) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 116, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (178757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [113, 112, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (9931) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 107, 89], ⟨areaIndex (4, 5, 8), true, ((mkRat (181427) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 115], ⟨areaIndex (4, 6, 7), true, ((mkRat (58983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 122, 104, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (6251) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 93, 118, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (753) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [98, 113, 11, 4, 56, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (362123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [98, 113, 11, 4, 17, 116, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (26561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 127, 13, 93, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (554263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 127, 13, 93, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (97613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 121, 62, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (462411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 37, 112, 113, 3, 104, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (338943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 112, 113, 7, 106, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (188749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [97, 115, 34, 32, 109, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (20767) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [54, 110, 37, 133, 28, 126], ⟨areaIndex (4, 5, 6), true, ((mkRat (18439) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 110, 37, 133, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (48781) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 129, 136], ⟨areaIndex (0, 3, 6), false, ((mkRat (136571) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [127, 135, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (363429) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 136, 115], ⟨areaIndex (0, 7, 9), true, ((mkRat (48833) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [21, 113, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (6231) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 137, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (18269) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 135, 140], ⟨areaIndex (0, 4, 5), true, ((mkRat (42727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 4, 114, 140], ⟨areaIndex (0, 5, 8), true, ((mkRat (150019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 136, 140], ⟨areaIndex (0, 5, 9), true, ((mkRat (3757) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 141, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (109521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 138, 28, 32, 139], ⟨areaIndex (4, 5, 9), true, ((mkRat (167463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [143, 12, 28, 4, 128], ⟨areaIndex (3, 5, 7), true, ((mkRat (8129) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 144, 133, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (36969) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [127, 37, 31, 133, 130], ⟨areaIndex (6, 7, 8), true, ((mkRat (75473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 142, 34, 7, 134], ⟨areaIndex (3, 7, 9), true, ((mkRat (218147) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [21, 120, 31, 119, 124, 13, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (47137) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 119, 154, 12, 125, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (128749) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 124, 37, 3, 146, 21, 117], ⟨areaIndex (0, 6, 8), true, ((mkRat (192677) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 142, 21, 136, 123, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (117687) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 34, 17, 123, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (174377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 145], ⟨areaIndex (3, 4, 5), false, ((mkRat (34139) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [155, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (314749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [150, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (15569) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [154, 160, 156], ⟨areaIndex (0, 3, 8), true, ((mkRat (347987) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 148, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (202521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 156, 152], ⟨areaIndex (0, 7, 8), true, ((mkRat (436623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 136, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (99859) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 155, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (203297) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 153, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (404147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 158, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (360377) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [155, 154, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (410297) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 149, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (366707) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 157], ⟨areaIndex (4, 6, 7), true, ((mkRat (303687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 166, 145, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (489821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 135, 160, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (94817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [140, 155, 11, 4, 132, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (174857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [140, 155, 11, 4, 17, 158, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (106853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 171, 13, 135, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (545491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 171, 13, 135, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (98479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 165, 148, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (224871) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 37, 154, 155, 3, 145, 163], ⟨areaIndex (0, 4, 6), true, ((mkRat (344151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 154, 155, 7, 147, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (593) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [139, 157, 34, 32, 151, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (3351) 20000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [54, 152, 37, 177, 28, 170], ⟨areaIndex (4, 5, 6), true, ((mkRat (18567) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 152, 37, 177, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (243209) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 173, 180], ⟨areaIndex (0, 3, 6), false, ((mkRat (544581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [171, 179, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (370419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 180, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (400447) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [21, 155, 182], ⟨areaIndex (3, 4, 5), true, ((mkRat (407419) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 181, 175], ⟨areaIndex (4, 5, 8), true, ((mkRat (367403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 179, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (215193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 180, 184], ⟨areaIndex (0, 5, 9), true, ((mkRat (75461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 185, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (110453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 182, 28, 32, 183], ⟨areaIndex (4, 5, 9), true, ((mkRat (168187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [187, 12, 28, 4, 172], ⟨areaIndex (3, 5, 7), true, ((mkRat (209121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [188, 11, 189, 37, 174], ⟨areaIndex (0, 5, 8), true, ((mkRat (15493) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 188, 177, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (46449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [171, 37, 31, 177, 174], ⟨areaIndex (6, 7, 8), true, ((mkRat (6373) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 186, 34, 7, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (45263) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [21, 164, 31, 161, 168, 13, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (24241) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 161, 198, 12, 169, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (132927) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 168, 37, 3, 194, 21, 159], ⟨areaIndex (0, 6, 8), true, ((mkRat (194949) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 186, 21, 180, 167, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (30973) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [162, 34, 17, 167, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (177093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 189], ⟨areaIndex (3, 4, 5), false, ((mkRat (340611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [199, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (318927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [193, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (395121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [198, 204, 200], ⟨areaIndex (0, 3, 8), true, ((mkRat (176951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 191, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (203453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 180, 201], ⟨areaIndex (0, 7, 9), true, ((mkRat (101663) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 199, 195], ⟨areaIndex (3, 4, 5), true, ((mkRat (411723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 197, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (82463) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 202, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (363093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [199, 198, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (83971) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 192, 175], ⟨areaIndex (4, 5, 8), true, ((mkRat (9201) 25000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 201], ⟨areaIndex (4, 6, 7), true, ((mkRat (77473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 209, 189, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (121173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 179, 204, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (9521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [184, 199, 11, 4, 176, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (343299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [184, 199, 11, 4, 17, 202, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (671) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 214, 13, 179, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (269643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 214, 13, 179, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (99091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 208, 191, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (221263) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 37, 198, 199, 3, 189, 207], ⟨areaIndex (0, 4, 6), true, ((mkRat (173359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 198, 199, 7, 190, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (47597) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [183, 201, 34, 32, 195, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (168211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [54, 196, 37, 220, 28, 213], ⟨areaIndex (4, 5, 6), true, ((mkRat (186327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 196, 37, 220, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (97087) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 216, 223], ⟨areaIndex (0, 3, 6), false, ((mkRat (13589) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [214, 222, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (74961) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 223, 201], ⟨areaIndex (0, 7, 9), true, ((mkRat (5091) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [21, 199, 225], ⟨areaIndex (3, 4, 5), true, ((mkRat (206127) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 224, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (368571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 222, 227], ⟨areaIndex (0, 4, 5), true, ((mkRat (54009) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 223, 227], ⟨areaIndex (0, 5, 9), true, ((mkRat (151313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 228, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (55519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [230, 12, 28, 4, 215], ⟨areaIndex (3, 5, 7), true, ((mkRat (212261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [231, 11, 232, 37, 217], ⟨areaIndex (0, 5, 8), true, ((mkRat (15837) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 200, 31, 204, 219], ⟨areaIndex (3, 6, 8), true, ((mkRat (24827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [214, 37, 31, 220, 217], ⟨areaIndex (6, 7, 8), true, ((mkRat (164481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 229, 34, 7, 221], ⟨areaIndex (3, 7, 9), true, ((mkRat (231441) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 205, 237, 12, 212, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (67811) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 228, 31, 12, 231, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (186947) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 211, 37, 3, 236, 21, 203], ⟨areaIndex (0, 6, 8), true, ((mkRat (39247) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 229, 21, 223, 210, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (126363) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [206, 34, 17, 210, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (179067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 232], ⟨areaIndex (3, 4, 5), false, ((mkRat (680379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [240, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (160811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [235, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (398261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [237, 246, 242], ⟨areaIndex (0, 3, 8), true, ((mkRat (716473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 234, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (102019) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 223, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (409751) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 240, 241], ⟨areaIndex (3, 4, 5), true, ((mkRat (415569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 239, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (417441) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 244, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (365067) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [240, 237, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (213619) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (312363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 251, 232, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (240423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 222, 246, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (95463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [227, 240, 11, 4, 219, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (338837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [227, 240, 11, 4, 17, 244, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (4309) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 255, 13, 222, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (107363) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 255, 13, 222, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (19867) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 250, 234, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (439427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 37, 237, 240, 3, 232, 249], ⟨areaIndex (0, 4, 6), true, ((mkRat (348261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 237, 240, 7, 233, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (38179) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [226, 243, 34, 32, 241, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (42193) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 238, 37, 261, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (485043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 257, 264], ⟨areaIndex (0, 3, 6), false, ((mkRat (1357) 2500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [255, 263, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (94203) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 264, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (205129) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 265, 259], ⟨areaIndex (4, 5, 8), true, ((mkRat (369497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 263, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (216603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 264, 267], ⟨areaIndex (0, 5, 9), true, ((mkRat (37903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 268, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (222611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [251, 12, 28, 4, 256], ⟨areaIndex (3, 5, 7), true, ((mkRat (1073) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [270, 11, 271, 37, 258], ⟨areaIndex (0, 5, 8), true, ((mkRat (32173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 242, 31, 246, 260], ⟨areaIndex (3, 6, 8), true, ((mkRat (201153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [255, 37, 31, 261, 258], ⟨areaIndex (6, 7, 8), true, ((mkRat (83763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 269, 34, 7, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (29213) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 247, 276, 12, 254, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (137369) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 268, 31, 12, 270, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (23451) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 253, 37, 3, 275, 21, 245], ⟨areaIndex (0, 6, 8), true, ((mkRat (197089) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 269, 21, 264, 252, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (127843) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [248, 34, 17, 252, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (45107) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 271], ⟨areaIndex (3, 4, 5), false, ((mkRat (169953) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [279, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (323369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [274, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (2003) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [276, 285, 281], ⟨areaIndex (0, 3, 8), true, ((mkRat (721611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 273, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (408611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 264, 282], ⟨areaIndex (0, 7, 9), true, ((mkRat (205869) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 279, 280], ⟨areaIndex (3, 4, 5), true, ((mkRat (417977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 278, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (52463) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 283, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (91607) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [279, 276, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (215761) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 282], ⟨areaIndex (4, 6, 7), true, ((mkRat (313843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 290, 271, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (239219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 263, 285, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (95627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [267, 279, 11, 4, 260, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (84233) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [267, 279, 11, 4, 17, 283, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (107979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 294, 13, 263, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (107067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 294, 13, 263, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (99481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 289, 273, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (1367) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [51, 37, 276, 279, 3, 271, 288], ⟨areaIndex (0, 4, 6), true, ((mkRat (21827) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [51, 37, 276, 279, 7, 272, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (47799) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [266, 282, 34, 32, 280, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (33807) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 277, 37, 300, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (60601) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 296, 303], ⟨areaIndex (0, 3, 6), false, ((mkRat (108467) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [294, 302, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (30243) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 303, 282], ⟨areaIndex (0, 7, 9), true, ((mkRat (412039) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 304, 298], ⟨areaIndex (4, 5, 8), true, ((mkRat (185007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 302, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (43391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 303, 306], ⟨areaIndex (0, 5, 9), true, ((mkRat (75897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 307, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (111469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [290, 12, 28, 4, 295], ⟨areaIndex (3, 5, 7), true, ((mkRat (54037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [309, 11, 310, 37, 297], ⟨areaIndex (0, 5, 8), true, ((mkRat (32403) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 281, 31, 285, 299], ⟨areaIndex (3, 6, 8), true, ((mkRat (12673) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [294, 37, 31, 300, 297], ⟨areaIndex (6, 7, 8), true, ((mkRat (169003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 308, 34, 7, 301], ⟨areaIndex (3, 7, 9), true, ((mkRat (29393) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 286, 315, 12, 293, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (138471) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 307, 31, 12, 309, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (37601) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 292, 37, 3, 314, 21, 284], ⟨areaIndex (0, 6, 8), true, ((mkRat (197597) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 308, 21, 303, 291, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (5143) 40000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [287, 34, 17, 291, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (181159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 310], ⟨areaIndex (3, 4, 5), false, ((mkRat (33973) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [318, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (324471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [313, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (100537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [43, 4, 314], ⟨areaIndex (3, 5, 8), false, ((mkRat (17229) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [315, 324, 320], ⟨areaIndex (0, 3, 8), true, ((mkRat (181209) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 312, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (204469) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 303, 321], ⟨areaIndex (0, 7, 9), true, ((mkRat (412771) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 318, 319], ⟨areaIndex (3, 4, 5), true, ((mkRat (104869) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 317, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (52643) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 322, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (367159) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [318, 315, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (434239) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 321], ⟨areaIndex (4, 6, 7), true, ((mkRat (12583) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 330, 310, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (476939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 302, 324, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (95731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [306, 318, 11, 4, 299, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (335789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [306, 318, 11, 4, 17, 322, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (108117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 334, 13, 302, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (534603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 334, 13, 302, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (99553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 329, 312, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (436407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [326, 37, 315, 318, 3, 310, 328], ⟨areaIndex (0, 4, 6), true, ((mkRat (349857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [326, 37, 315, 318, 7, 311, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (191401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [305, 321, 34, 32, 319, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (169193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 316, 37, 340, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (484693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 336, 343], ⟨areaIndex (0, 3, 6), false, ((mkRat (271013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [334, 342, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (94679) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 343, 321], ⟨areaIndex (0, 7, 9), true, ((mkRat (25811) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 344, 338], ⟨areaIndex (4, 5, 8), true, ((mkRat (37031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 342, 346], ⟨areaIndex (0, 4, 5), true, ((mkRat (108593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 343, 346], ⟨areaIndex (0, 5, 9), true, ((mkRat (30383) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 347, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (111559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [330, 12, 28, 4, 335], ⟨areaIndex (3, 5, 7), true, ((mkRat (1357) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [349, 11, 350, 37, 337], ⟨areaIndex (0, 5, 8), true, ((mkRat (20339) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 320, 31, 324, 339], ⟨areaIndex (3, 6, 8), true, ((mkRat (203709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [334, 37, 31, 340, 337], ⟨areaIndex (6, 7, 8), true, ((mkRat (169841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 348, 34, 7, 341], ⟨areaIndex (3, 7, 9), true, ((mkRat (2359) 10000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 325, 355, 12, 333, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (4349) 31250))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 347, 31, 12, 349, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (94113) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 332, 37, 3, 354, 21, 323], ⟨areaIndex (0, 6, 8), true, ((mkRat (39579) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 348, 21, 343, 331, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (32257) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [327, 34, 17, 331, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (181619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 350], ⟨areaIndex (3, 4, 5), false, ((mkRat (679229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [358, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (20323) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [353, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (5039) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [43, 4, 354], ⟨areaIndex (3, 5, 8), false, ((mkRat (688463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [355, 364, 360], ⟨areaIndex (0, 3, 8), true, ((mkRat (181693) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 352, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (204559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 343, 361], ⟨areaIndex (0, 7, 9), true, ((mkRat (413429) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 358, 359], ⟨areaIndex (3, 4, 5), true, ((mkRat (210197) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 357, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (4219) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 362, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (367619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [358, 355, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (435877) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 361], ⟨areaIndex (4, 6, 7), true, ((mkRat (78757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 370, 350, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (476021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 342, 364, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (23949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [346, 358, 11, 4, 339, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (167597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [346, 358, 11, 4, 17, 362, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (21641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 374, 13, 342, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (10683) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 374, 13, 342, 12, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (49799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 369, 352, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (435749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [366, 37, 355, 358, 3, 350, 368], ⟨areaIndex (0, 4, 6), true, ((mkRat (43797) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [366, 37, 355, 358, 7, 351, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (191617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [345, 361, 34, 32, 359, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (42319) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [54, 356, 37, 380, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (24231) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 376, 383], ⟨areaIndex (0, 3, 6), false, ((mkRat (108349) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [374, 382, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (189601) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 383, 361], ⟨areaIndex (0, 7, 9), true, ((mkRat (82729) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 384, 378], ⟨areaIndex (4, 5, 8), true, ((mkRat (370481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 382, 386], ⟨areaIndex (0, 4, 5), true, ((mkRat (54347) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 4, 383, 386], ⟨areaIndex (0, 5, 9), true, ((mkRat (152031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 387, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (13953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [370, 12, 28, 4, 375], ⟨areaIndex (3, 5, 7), true, ((mkRat (108859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [389, 11, 390, 37, 377], ⟨areaIndex (0, 5, 8), true, ((mkRat (5097) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 360, 31, 364, 379], ⟨areaIndex (3, 6, 8), true, ((mkRat (102149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 388, 34, 7, 381], ⟨areaIndex (3, 7, 9), true, ((mkRat (236399) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 365, 395, 12, 373, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (34899) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 387, 31, 12, 389, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (188379) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 372, 37, 3, 394, 21, 363], ⟨areaIndex (0, 6, 8), true, ((mkRat (198079) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 388, 21, 383, 371, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (12933) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [367, 34, 17, 371, 7, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (36377) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 390], ⟨areaIndex (3, 4, 5), false, ((mkRat (679027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [397, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (81399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [393, 4, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (201859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [43, 4, 394], ⟨areaIndex (3, 5, 8), false, ((mkRat (688071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [35, 392, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (12789) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 383, 400], ⟨areaIndex (0, 7, 9), true, ((mkRat (413947) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 396, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (422399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 401, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (73577) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [397, 395, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (218447) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 400], ⟨areaIndex (4, 6, 7), true, ((mkRat (31533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 21, 382, 403, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (23959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [386, 397, 11, 4, 379, 21], ⟨areaIndex (4, 5, 6), false, ((mkRat (334793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [386, 397, 11, 4, 17, 401, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (54129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 411, 13, 382, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (66731) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 407, 392, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (435231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [405, 37, 395, 397, 3, 390, 406], ⟨areaIndex (0, 4, 6), true, ((mkRat (350731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [405, 37, 395, 397, 7, 391, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (95879) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [385, 400, 34, 32, 398, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (169331) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [44, 412, 418], ⟨areaIndex (0, 3, 6), false, ((mkRat (135391) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [411, 417, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (759061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 418, 400], ⟨areaIndex (0, 7, 9), true, ((mkRat (51761) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 419, 414], ⟨areaIndex (4, 5, 8), true, ((mkRat (370589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 4, 417, 420], ⟨areaIndex (0, 4, 5), true, ((mkRat (217521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 421, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (27917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [423, 11, 424, 37, 413], ⟨areaIndex (0, 5, 8), true, ((mkRat (163367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [21, 399, 31, 403, 415], ⟨areaIndex (3, 6, 8), true, ((mkRat (204669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 422, 34, 7, 416], ⟨areaIndex (3, 7, 9), true, ((mkRat (9471) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 404, 427, 12, 410, 13, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (69931) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 421, 31, 12, 423, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (94241) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 409, 37, 3, 426, 21, 402], ⟨areaIndex (0, 6, 8), true, ((mkRat (19821) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 422, 21, 418, 408, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (16191) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [429, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (162931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [427, 43, 431], ⟨areaIndex (0, 3, 6), false, ((mkRat (33831) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [427, 433, 431], ⟨areaIndex (0, 3, 8), true, ((mkRat (728741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 418, 432], ⟨areaIndex (0, 7, 9), true, ((mkRat (207143) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 429, 430], ⟨areaIndex (3, 4, 5), true, ((mkRat (13167) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 428, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (16911) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [429, 427, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (437531) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 432], ⟨areaIndex (4, 6, 7), true, ((mkRat (39441) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 437, 424, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (475071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [434, 429, 11, 4, 3, 417], ⟨areaIndex (0, 4, 5), true, ((mkRat (217629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 440, 13, 417, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (10673) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 34, 436, 425, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (108723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [47, 35, 17, 425, 11, 430, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (20813) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 435 (0, 3, 8) true, [((mkRat (-728741) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 438 (3, 4, 7) false, [((mkRat (-56911) 40000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 31 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 18 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 11 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 37 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 445 (5, 6, 9) true, [((mkRat (-20813) 200000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 433 (0, 3, 6) true, [((mkRat (-162931) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 442 (0, 4, 5) false, [((mkRat (-217629) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 441 (0, 4, 5) false, [((mkRat (475071) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 443 (0, 4, 6) false, [((mkRat (10673) 20000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 444 (0, 4, 9) false, [((mkRat (108723) 250000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 439 (3, 5, 8) false, [((mkRat (-437531) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 28 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 440 (4, 6, 7) true, [((mkRat (-39441) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 2, true, ((mkRat (104119) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (392287) 500000))⟩,
    ⟨2, 3, true, ((mkRat (101709) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (893001) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (440111) 500000))⟩,
    ⟨5, 9, true, ((mkRat (287381) 500000))⟩,
    ⟨6, 9, false, ((mkRat (440271) 500000))⟩,
    ⟨7, 1, true, ((mkRat (91343) 200000))⟩,
    ⟨8, 10, true, ((mkRat (268183) 500000))⟩,
    ⟨9, 12, true, ((mkRat (170613) 500000))⟩,
    ⟨10, 0, false, ((mkRat (914097) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (864619) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (229497) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (80933) 200000))⟩,
    ⟨14, 6, true, ((mkRat (404711) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (58447) 500000))⟩,
    ⟨16, 7, true, ((mkRat (46) 125))⟩,
    ⟨17, 13, true, ((mkRat (91191) 125000))⟩,
    ⟨18, 4, true, ((mkRat (114759) 500000))⟩,
    ⟨19, 4, false, ((mkRat (259839) 500000))⟩,
    ⟨20, 6, false, ((mkRat (331543) 500000))⟩,
    ⟨21, 12, false, ((mkRat (618091) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (63739) 125000))⟩,
    ⟨23, 3, false, ((mkRat (52933) 250000))⟩,
    ⟨23, 5, false, ((mkRat (105213) 500000))⟩,
    ⟨23, 8, true, ((mkRat (45243) 50000))⟩,
    ⟨24, 7, false, ((mkRat (608453) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (91343) 200000))⟩,
    ⟨26, 2, false, ((mkRat (99157) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104143) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (784599) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (101739) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (446489) 500000))⟩,
    ⟨5, 9, true, ((mkRat (287401) 500000))⟩,
    ⟨7, 1, true, ((mkRat (458539) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (271597) 500000))⟩,
    ⟨9, 12, true, ((mkRat (170647) 500000))⟩,
    ⟨10, 0, false, ((mkRat (912067) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (864609) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (115299) 500000))⟩,
    ⟨13, 6, true, ((mkRat (410767) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (23403) 200000))⟩,
    ⟨16, 7, true, ((mkRat (1152) 3125))⟩,
    ⟨17, 13, true, ((mkRat (729543) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (662479) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (308979) 500000))⟩,
    ⟨22, 4, false, ((mkRat (254943) 500000))⟩,
    ⟨23, 3, false, ((mkRat (105719) 500000))⟩,
    ⟨23, 5, false, ((mkRat (10513) 50000))⟩,
    ⟨23, 8, true, ((mkRat (452571) 500000))⟩,
    ⟨24, 7, false, ((mkRat (303819) 500000))⟩,
    ⟨25, 0, true, ((mkRat (458539) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (6197) 15625))⟩,
    ⟨1, 11, true, ((mkRat (78531) 100000))⟩,
    ⟨2, 3, true, ((mkRat (50983) 500000))⟩,
    ⟨3, 1, false, ((mkRat (892941) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (574921) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (880503) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (229577) 500000))⟩,
    ⟨8, 10, true, ((mkRat (543869) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (341497) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (911899) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (108071) 125000))⟩,
    ⟨12, 4, true, ((mkRat (116077) 500000))⟩,
    ⟨13, 6, true, ((mkRat (412427) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (117177) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (368813) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (182391) 250000))⟩,
    ⟨20, 6, false, ((mkRat (41383) 62500))⟩,
    ⟨21, 12, false, ((mkRat (123539) 200000))⟩,
    ⟨22, 4, false, ((mkRat (63733) 125000))⟩,
    ⟨23, 3, false, ((mkRat (105513) 500000))⟩,
    ⟨23, 5, false, ((mkRat (104939) 500000))⟩,
    ⟨23, 8, true, ((mkRat (452851) 500000))⟩,
    ⟨24, 7, false, ((mkRat (121467) 200000))⟩,
    ⟨25, 0, true, ((mkRat (229577) 500000))⟩,
    ⟨26, 2, false, ((mkRat (79291) 200000))⟩],
    [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]⟩⟩

def bittt_node_rpmppmpppmpStage0Input : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]

def bittt_node_rpmppmpppmpStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmppmpppmpStage0SignData1 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 0).take 8
def bittt_node_rpmppmpppmpStage0Facts1 : List SFact := bittt_node_rpmppmpppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts0
theorem bittt_node_rpmppmpppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts0 bittt_node_rpmppmpppmpStage0SignData1 = some bittt_node_rpmppmpppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0SignData2 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 8).take 8
def bittt_node_rpmppmpppmpStage0Facts2 : List SFact := bittt_node_rpmppmpppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts1
theorem bittt_node_rpmppmpppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts1 bittt_node_rpmppmpppmpStage0SignData2 = some bittt_node_rpmppmpppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0SignData3 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 16).take 8
def bittt_node_rpmppmpppmpStage0Facts3 : List SFact := bittt_node_rpmppmpppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts2
theorem bittt_node_rpmppmpppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts2 bittt_node_rpmppmpppmpStage0SignData3 = some bittt_node_rpmppmpppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0SignData4 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 24).take 8
def bittt_node_rpmppmpppmpStage0Facts4 : List SFact := bittt_node_rpmppmpppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts3
theorem bittt_node_rpmppmpppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts3 bittt_node_rpmppmpppmpStage0SignData4 = some bittt_node_rpmppmpppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0SignData5 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 32).take 8
def bittt_node_rpmppmpppmpStage0Facts5 : List SFact := bittt_node_rpmppmpppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts4
theorem bittt_node_rpmppmpppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts4 bittt_node_rpmppmpppmpStage0SignData5 = some bittt_node_rpmppmpppmpStage0Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0SignData6 : List SignStep := (bittt_node_rpmppmpppmpStage0.signs.drop 40).take 1
def bittt_node_rpmppmpppmpStage0Facts6 : List SFact := bittt_node_rpmppmpppmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage0Facts5
theorem bittt_node_rpmppmpppmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts5 bittt_node_rpmppmpppmpStage0SignData6 = some bittt_node_rpmppmpppmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts0 bittt_node_rpmppmpppmpStage0.signs = some bittt_node_rpmppmpppmpStage0Facts6 := by
  let chunks := bittt_node_rpmppmpppmpStage0SignData1 ++ (bittt_node_rpmppmpppmpStage0SignData2 ++ (bittt_node_rpmppmpppmpStage0SignData3 ++ (bittt_node_rpmppmpppmpStage0SignData4 ++ (bittt_node_rpmppmpppmpStage0SignData5 ++ (bittt_node_rpmppmpppmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts0 steps = some bittt_node_rpmppmpppmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmpStage0Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmpStage0Signs5_checked (bittt_node_rpmppmpppmpStage0Signs6_checked))))))

theorem bittt_node_rpmppmpppmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Seeds_checked : bittt_node_rpmppmpppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage0Seeds0_checked, bittt_node_rpmppmpppmpStage0Seeds1_checked, bittt_node_rpmppmpppmpStage0Seeds2_checked, bittt_node_rpmppmpppmpStage0Seeds3_checked, bittt_node_rpmppmpppmpStage0Seeds4_checked, bittt_node_rpmppmpppmpStage0Seeds5_checked, bittt_node_rpmppmpppmpStage0Seeds6_checked]

def bittt_node_rpmppmpppmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (183070262139) 200000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (35945530291) 200000000000))⟩,
    ⟨46, true, ((mkRat (651977849) 2500000000))⟩,
    ⟨47, true, ((mkRat (71509977997) 100000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (306723918169) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197908676297) 200000000000))⟩,
    ⟨36, false, ((mkRat (14980216529) 25000000000))⟩,
    ⟨37, false, ((mkRat (157353970393) 200000000000))⟩,
    ⟨38, false, ((mkRat (188945360723) 200000000000))⟩,
    ⟨39, false, ((mkRat (165896921279) 200000000000))⟩,
    ⟨45, false, ((mkRat (537592731699) 1000000000000))⟩,
    ⟨47, false, ((mkRat (14802673159) 15625000000))⟩,
    ⟨48, false, ((mkRat (402502947327) 500000000000))⟩,
    ⟨78, false, ((mkRat (11278218781) 15625000000))⟩,
    ⟨347, false, ((mkRat (698629249809) 1000000000000))⟩,
    ⟨358, false, ((mkRat (138590797363) 200000000000))⟩,
    ⟨359, false, ((mkRat (585872242517) 1000000000000))⟩,
    ⟨457, false, ((mkRat (780002279813) 1000000000000))⟩,
    ⟨467, false, ((mkRat (547576208607) 1000000000000))⟩,
    ⟨578, false, ((mkRat (112030837043) 200000000000))⟩,
    ⟨345, false, ((mkRat (44801) 62500))⟩,
    ⟨46, false, ((mkRat (143843) 250000))⟩,
    ⟨49, false, ((mkRat (143843) 250000))⟩,
    ⟨456, false, ((mkRat (408003) 1000000))⟩,
    ⟨45, true, ((mkRat (192727) 1000000))⟩,
    ⟨58, true, ((mkRat (61073) 500000))⟩,
    ⟨49, true, ((mkRat (108521) 500000))⟩,
    ⟨459, true, ((mkRat (133663) 1000000))⟩,
    ⟨357, true, ((mkRat (86559) 500000))⟩,
    ⟨456, true, ((mkRat (161543) 1000000))⟩,
    ⟨356, true, ((mkRat (23341) 250000))⟩,
    ⟨678, true, ((mkRat (12719) 100000))⟩,
    ⟨567, true, ((mkRat (19103) 200000))⟩,
    ⟨379, true, ((mkRat (15727) 100000))⟩,
    ⟨456, true, ((mkRat (16403) 100000))⟩,
    ⟨68, true, ((mkRat (85401) 500000))⟩,
    ⟨389, true, ((mkRat (163643) 1000000))⟩,
    ⟨69, true, ((mkRat (146977) 1000000))⟩,
    ⟨589, true, ((mkRat (6011) 62500))⟩,
    ⟨345, false, ((mkRat (703817) 1000000))⟩,
    ⟨36, true, ((mkRat (69841) 250000))⟩,
    ⟨37, true, ((mkRat (179559) 500000))⟩,
    ⟨36, false, ((mkRat (147377) 250000))⟩,
    ⟨48, true, ((mkRat (201521) 500000))⟩,
    ⟨79, true, ((mkRat (332977) 1000000))⟩,
    ⟨347, true, ((mkRat (34327) 100000))⟩,
    ⟨348, true, ((mkRat (349643) 1000000))⟩,
    ⟨467, false, ((mkRat (260229) 500000))⟩,
    ⟨458, true, ((mkRat (322839) 1000000))⟩,
    ⟨578, true, ((mkRat (63141) 200000))⟩,
    ⟨368, true, ((mkRat (163933) 1000000))⟩,
    ⟨59, true, ((mkRat (132671) 1000000))⟩,
    ⟨456, false, ((mkRat (379161) 1000000))⟩,
    ⟨589, true, ((mkRat (6509) 62500))⟩,
    ⟨49, false, ((mkRat (104279) 200000))⟩,
    ⟨569, true, ((mkRat (20241) 200000))⟩,
    ⟨69, true, ((mkRat (45761) 250000))⟩,
    ⟨46, true, ((mkRat (321429) 1000000))⟩,
    ⟨678, true, ((mkRat (128351) 1000000))⟩,
    ⟨459, true, ((mkRat (3833) 25000))⟩,
    ⟨456, true, ((mkRat (17027) 100000))⟩,
    ⟨467, false, ((mkRat (250821) 500000))⟩,
    ⟨36, false, ((mkRat (553441) 1000000))⟩,
    ⟨78, true, ((mkRat (392153) 1000000))⟩,
    ⟨79, true, ((mkRat (92261) 250000))⟩,
    ⟨345, true, ((mkRat (178317) 500000))⟩,
    ⟨358, true, ((mkRat (350297) 1000000))⟩,
    ⟨458, true, ((mkRat (5476) 15625))⟩,
    ⟨45, true, ((mkRat (51957) 250000))⟩,
    ⟨58, true, ((mkRat (3633) 25000))⟩,
    ⟨59, true, ((mkRat (73689) 500000))⟩,
    ⟨459, true, ((mkRat (40057) 250000))⟩,
    ⟨357, true, ((mkRat (22719) 125000))⟩,
    ⟨456, true, ((mkRat (174981) 1000000))⟩,
    ⟨678, true, ((mkRat (27743) 200000))⟩,
    ⟨379, true, ((mkRat (47403) 250000))⟩,
    ⟨368, true, ((mkRat (178579) 1000000))⟩,
    ⟨356, true, ((mkRat (28603) 250000))⟩,
    ⟨68, true, ((mkRat (93177) 500000))⟩,
    ⟨679, true, ((mkRat (106921) 1000000))⟩,
    ⟨389, true, ((mkRat (5311) 31250))⟩,
    ⟨345, false, ((mkRat (172179) 250000))⟩,
    ⟨36, true, ((mkRat (75103) 250000))⟩,
    ⟨37, true, ((mkRat (45969) 125000))⟩,
    ⟨78, true, ((mkRat (418069) 1000000))⟩,
    ⟨79, true, ((mkRat (76593) 200000))⟩,
    ⟨345, true, ((mkRat (382393) 1000000))⟩,
    ⟨347, true, ((mkRat (93903) 250000))⟩,
    ⟨348, true, ((mkRat (22247) 62500))⟩,
    ⟨358, true, ((mkRat (385991) 1000000))⟩,
    ⟨458, true, ((mkRat (89343) 250000))⟩,
    ⟨467, true, ((mkRat (292921) 1000000))⟩,
    ⟨45, false, ((mkRat (514151) 1000000))⟩,
    ⟨369, true, ((mkRat (93457) 1000000))⟩,
    ⟨456, false, ((mkRat (183187) 500000))⟩,
    ⟨589, true, ((mkRat (10593) 100000))⟩,
    ⟨46, false, ((mkRat (561451) 1000000))⟩,
    ⟨567, true, ((mkRat (48441) 500000))⟩,
    ⟨49, false, ((mkRat (471407) 1000000))⟩,
    ⟨46, true, ((mkRat (167507) 500000))⟩,
    ⟨69, true, ((mkRat (23459) 125000))⟩,
    ⟨459, true, ((mkRat (161101) 1000000))⟩,
    ⟨456, true, ((mkRat (177031) 1000000))⟩,
    ⟨467, false, ((mkRat (499511) 1000000))⟩,
    ⟨36, false, ((mkRat (137089) 250000))⟩,
    ⟨47, true, ((mkRat (144187) 200000))⟩,
    ⟨79, true, ((mkRat (387593) 1000000))⟩,
    ⟨345, true, ((mkRat (384443) 1000000))⟩,
    ⟨458, true, ((mkRat (360031) 1000000))⟩,
    ⟨45, true, ((mkRat (212059) 1000000))⟩,
    ⟨58, true, ((mkRat (74653) 500000))⟩,
    ⟨59, true, ((mkRat (149529) 1000000))⟩,
    ⟨49, true, ((mkRat (108909) 500000))⟩,
    ⟨459, true, ((mkRat (16217) 100000))⟩,
    ⟨357, true, ((mkRat (195069) 1000000))⟩,
    ⟨456, true, ((mkRat (177491) 1000000))⟩,
    ⟨678, true, ((mkRat (37033) 250000))⟩,
    ⟨379, true, ((mkRat (106689) 500000))⟩,
    ⟨368, true, ((mkRat (36857) 200000))⟩,
    ⟨356, true, ((mkRat (60429) 500000))⟩,
    ⟨68, true, ((mkRat (19183) 100000))⟩,
    ⟨679, true, ((mkRat (29101) 250000))⟩,
    ⟨389, true, ((mkRat (173127) 1000000))⟩,
    ⟨345, false, ((mkRat (136897) 200000))⟩,
    ⟨36, true, ((mkRat (153429) 500000))⟩,
    ⟨37, true, ((mkRat (381069) 1000000))⟩,
    ⟨48, true, ((mkRat (201909) 500000))⟩,
    ⟨78, true, ((mkRat (216481) 500000))⟩,
    ⟨79, true, ((mkRat (99269) 250000))⟩,
    ⟨345, true, ((mkRat (391349) 1000000))⟩,
    ⟨347, true, ((mkRat (199689) 500000))⟩,
    ⟨348, true, ((mkRat (359127) 1000000))⟩,
    ⟨358, true, ((mkRat (398143) 1000000))⟩,
    ⟨458, true, ((mkRat (3611) 10000))⟩,
    ⟨467, true, ((mkRat (75601) 250000))⟩,
    ⟨45, false, ((mkRat (101039) 200000))⟩,
    ⟨369, true, ((mkRat (94063) 1000000))⟩,
    ⟨456, false, ((mkRat (355237) 1000000))⟩,
    ⟨589, true, ((mkRat (106589) 1000000))⟩,
    ⟨46, false, ((mkRat (17249) 31250))⟩,
    ⟨567, true, ((mkRat (97813) 1000000))⟩,
    ⟨49, false, ((mkRat (28581) 62500))⟩,
    ⟨46, true, ((mkRat (339891) 1000000))⟩,
    ⟨69, true, ((mkRat (47173) 250000))⟩,
    ⟨456, true, ((mkRat (44569) 250000))⟩,
    ⟨467, false, ((mkRat (24903) 50000))⟩,
    ⟨36, false, ((mkRat (54673) 100000))⟩,
    ⟨47, true, ((mkRat (147059) 200000))⟩,
    ⟨79, true, ((mkRat (24881) 62500))⟩,
    ⟨345, true, ((mkRat (196067) 500000))⟩,
    ⟨45, true, ((mkRat (213519) 1000000))⟩,
    ⟨58, true, ((mkRat (150681) 1000000))⟩,
    ⟨59, true, ((mkRat (150147) 1000000))⟩,
    ⟨49, true, ((mkRat (21973) 100000))⟩,
    ⟨459, true, ((mkRat (1303) 8000))⟩,
    ⟨357, true, ((mkRat (199943) 1000000))⟩,
    ⟨678, true, ((mkRat (155989) 1000000))⟩,
    ⟨379, true, ((mkRat (111049) 500000))⟩,
    ⟨368, true, ((mkRat (189981) 1000000))⟩,
    ⟨356, true, ((mkRat (62437) 500000))⟩,
    ⟨68, true, ((mkRat (96817) 500000))⟩,
    ⟨679, true, ((mkRat (12231) 100000))⟩,
    ⟨389, true, ((mkRat (8773) 50000))⟩,
    ⟨456, true, ((mkRat (178837) 1000000))⟩,
    ⟨345, false, ((mkRat (27321) 40000))⟩,
    ⟨36, true, ((mkRat (155437) 500000))⟩,
    ⟨37, true, ((mkRat (385943) 1000000))⟩,
    ⟨38, true, ((mkRat (694489) 1000000))⟩,
    ⟨48, true, ((mkRat (40573) 100000))⟩,
    ⟨78, true, ((mkRat (442623) 1000000))⟩,
    ⟨79, true, ((mkRat (202001) 500000))⟩,
    ⟨345, true, ((mkRat (396711) 1000000))⟩,
    ⟨347, true, ((mkRat (204049) 500000))⟩,
    ⟨348, true, ((mkRat (18073) 50000))⟩,
    ⟨358, true, ((mkRat (81571) 200000))⟩,
    ⟨458, true, ((mkRat (11327) 31250))⟩,
    ⟨467, true, ((mkRat (30831) 100000))⟩,
    ⟨45, false, ((mkRat (499833) 1000000))⟩,
    ⟨369, true, ((mkRat (2361) 25000))⟩,
    ⟨456, false, ((mkRat (348367) 1000000))⟩,
    ⟨589, true, ((mkRat (53513) 500000))⟩,
    ⟨46, false, ((mkRat (273031) 500000))⟩,
    ⟨567, true, ((mkRat (98393) 1000000))⟩,
    ⟨49, false, ((mkRat (45037) 100000))⟩,
    ⟨46, true, ((mkRat (342347) 1000000))⟩,
    ⟨69, true, ((mkRat (94663) 500000))⟩,
    ⟨459, true, ((mkRat (8149) 50000))⟩,
    ⟨456, true, ((mkRat (178889) 1000000))⟩,
    ⟨467, false, ((mkRat (497157) 1000000))⟩,
    ⟨36, false, ((mkRat (545719) 1000000))⟩,
    ⟨47, true, ((mkRat (743657) 1000000))⟩,
    ⟨79, true, ((mkRat (101159) 250000))⟩,
    ⟨345, true, ((mkRat (396763) 1000000))⟩,
    ⟨458, true, ((mkRat (181503) 500000))⟩,
    ⟨45, true, ((mkRat (214333) 1000000))⟩,
    ⟨59, true, ((mkRat (75267) 500000))⟩,
    ⟨49, true, ((mkRat (220843) 1000000))⟩,
    ⟨357, true, ((mkRat (202949) 1000000))⟩,
    ⟨58, true, ((mkRat (77063) 500000))⟩,
    ⟨678, true, ((mkRat (161107) 1000000))⟩,
    ⟨379, true, ((mkRat (14179) 62500))⟩,
    ⟨368, true, ((mkRat (192593) 1000000))⟩,
    ⟨356, true, ((mkRat (12709) 100000))⟩,
    ⟨68, true, ((mkRat (97417) 500000))⟩,
    ⟨679, true, ((mkRat (124849) 1000000))⟩,
    ⟨389, true, ((mkRat (44091) 250000))⟩,
    ⟨456, true, ((mkRat (180271) 1000000))⟩,
    ⟨345, false, ((mkRat (682211) 1000000))⟩,
    ⟨36, true, ((mkRat (31309) 100000))⟩,
    ⟨37, true, ((mkRat (388949) 1000000))⟩,
    ⟨38, true, ((mkRat (700517) 1000000))⟩,
    ⟨48, true, ((mkRat (406843) 1000000))⟩,
    ⟨78, true, ((mkRat (448941) 1000000))⟩,
    ⟨79, true, ((mkRat (16287) 40000))⟩,
    ⟨345, true, ((mkRat (400361) 1000000))⟩,
    ⟨347, true, ((mkRat (6451) 15625))⟩,
    ⟨348, true, ((mkRat (90591) 250000))⟩,
    ⟨358, true, ((mkRat (412683) 1000000))⟩,
    ⟨467, true, ((mkRat (310849) 1000000))⟩,
    ⟨45, false, ((mkRat (496183) 1000000))⟩,
    ⟨369, true, ((mkRat (94649) 1000000))⟩,
    ⟨456, false, ((mkRat (344097) 1000000))⟩,
    ⟨589, true, ((mkRat (53603) 500000))⟩,
    ⟨46, false, ((mkRat (543523) 1000000))⟩,
    ⟨567, true, ((mkRat (49321) 500000))⟩,
    ⟨49, false, ((mkRat (447197) 1000000))⟩,
    ⟨46, true, ((mkRat (171861) 500000))⟩,
    ⟨69, true, ((mkRat (189649) 1000000))⟩,
    ⟨459, true, ((mkRat (20443) 125000))⟩,
    ⟨467, false, ((mkRat (7762) 15625))⟩,
    ⟨36, false, ((mkRat (545187) 1000000))⟩,
    ⟨47, true, ((mkRat (747571) 1000000))⟩,
    ⟨79, true, ((mkRat (203749) 500000))⟩,
    ⟨458, true, ((mkRat (291) 800))⟩,
    ⟨45, true, ((mkRat (214777) 1000000))⟩,
    ⟨59, true, ((mkRat (9421) 62500))⟩,
    ⟨49, true, ((mkRat (55341) 250000))⟩,
    ⟨357, true, ((mkRat (205117) 1000000))⟩,
    ⟨58, true, ((mkRat (3909) 25000))⟩,
    ⟨678, true, ((mkRat (81997) 500000))⟩,
    ⟨379, true, ((mkRat (229069) 1000000))⟩,
    ⟨368, true, ((mkRat (48547) 250000))⟩,
    ⟨356, true, ((mkRat (8019) 62500))⟩,
    ⟨68, true, ((mkRat (39099) 200000))⟩,
    ⟨679, true, ((mkRat (31541) 250000))⟩,
    ⟨389, true, ((mkRat (11089) 62500))⟩,
    ⟨456, true, ((mkRat (181033) 1000000))⟩,
    ⟨345, false, ((mkRat (681767) 1000000))⟩,
    ⟨36, true, ((mkRat (4911) 15625))⟩,
    ⟨37, true, ((mkRat (391117) 1000000))⟩,
    ⟨38, true, ((mkRat (703987) 1000000))⟩,
    ⟨48, true, ((mkRat (101841) 250000))⟩,
    ⟨78, true, ((mkRat (452489) 1000000))⟩,
    ⟨79, true, ((mkRat (408813) 1000000))⟩,
    ⟨345, true, ((mkRat (402337) 1000000))⟩,
    ⟨347, true, ((mkRat (415069) 1000000))⟩,
    ⟨348, true, ((mkRat (11357) 31250))⟩,
    ⟨358, true, ((mkRat (103873) 250000))⟩,
    ⟨467, true, ((mkRat (78041) 250000))⟩,
    ⟨45, false, ((mkRat (494207) 1000000))⟩,
    ⟨369, true, ((mkRat (94763) 1000000))⟩,
    ⟨456, false, ((mkRat (342227) 1000000))⟩,
    ⟨589, true, ((mkRat (107401) 1000000))⟩,
    ⟨46, false, ((mkRat (8472) 15625))⟩,
    ⟨567, true, ((mkRat (98771) 1000000))⟩,
    ⟨49, false, ((mkRat (445559) 1000000))⟩,
    ⟨46, true, ((mkRat (172229) 500000))⟩,
    ⟨69, true, ((mkRat (94919) 500000))⟩,
    ⟨459, true, ((mkRat (32763) 200000))⟩,
    ⟨467, false, ((mkRat (496567) 1000000))⟩,
    ⟨36, false, ((mkRat (136221) 250000))⟩,
    ⟨47, true, ((mkRat (374811) 500000))⟩,
    ⟨79, true, ((mkRat (204501) 500000))⟩,
    ⟨458, true, ((mkRat (45527) 125000))⟩,
    ⟨45, true, ((mkRat (107511) 500000))⟩,
    ⟨59, true, ((mkRat (37713) 250000))⟩,
    ⟨49, true, ((mkRat (221637) 1000000))⟩,
    ⟨357, true, ((mkRat (51577) 250000))⟩,
    ⟨58, true, ((mkRat (157407) 1000000))⟩,
    ⟨678, true, ((mkRat (165353) 1000000))⟩,
    ⟨379, true, ((mkRat (9209) 40000))⟩,
    ⟨368, true, ((mkRat (97639) 500000))⟩,
    ⟨356, true, ((mkRat (64543) 500000))⟩,
    ⟨68, true, ((mkRat (195909) 1000000))⟩,
    ⟨679, true, ((mkRat (15851) 125000))⟩,
    ⟨389, true, ((mkRat (177981) 1000000))⟩,
    ⟨456, true, ((mkRat (36309) 200000))⟩,
    ⟨345, false, ((mkRat (340761) 500000))⟩,
    ⟨36, true, ((mkRat (157543) 500000))⟩,
    ⟨37, true, ((mkRat (98077) 250000))⟩,
    ⟨38, true, ((mkRat (706273) 1000000))⟩,
    ⟨48, true, ((mkRat (407637) 1000000))⟩,
    ⟨79, true, ((mkRat (204823) 500000))⟩,
    ⟨345, true, ((mkRat (403631) 1000000))⟩,
    ⟨347, true, ((mkRat (16649) 40000))⟩,
    ⟨348, true, ((mkRat (363981) 1000000))⟩,
    ⟨358, true, ((mkRat (104341) 250000))⟩,
    ⟨467, true, ((mkRat (39101) 125000))⟩,
    ⟨45, false, ((mkRat (492913) 1000000))⟩,
    ⟨369, true, ((mkRat (23709) 250000))⟩,
    ⟨456, false, ((mkRat (341249) 1000000))⟩,
    ⟨589, true, ((mkRat (6719) 62500))⟩,
    ⟨46, false, ((mkRat (135391) 250000))⟩,
    ⟨567, true, ((mkRat (49417) 500000))⟩,
    ⟨49, false, ((mkRat (222363) 500000))⟩,
    ⟨46, true, ((mkRat (86223) 250000))⟩,
    ⟨69, true, ((mkRat (94981) 500000))⟩,
    ⟨459, true, ((mkRat (163977) 1000000))⟩,
    ⟨467, false, ((mkRat (496469) 1000000))⟩,
    ⟨36, false, ((mkRat (544687) 1000000))⟩,
    ⟨47, true, ((mkRat (7507) 10000))⟩,
    ⟨79, true, ((mkRat (40977) 100000))⟩,
    ⟨458, true, ((mkRat (364481) 1000000))⟩,
    ⟨45, true, ((mkRat (107587) 500000))⟩,
    ⟨59, true, ((mkRat (150927) 1000000))⟩,
    ⟨49, true, ((mkRat (221781) 1000000))⟩,
    ⟨357, true, ((mkRat (103547) 500000))⟩,
    ⟨58, true, ((mkRat (39493) 250000))⟩,
    ⟨368, true, ((mkRat (97983) 500000))⟩,
    ⟨678, true, ((mkRat (83027) 500000))⟩,
    ⟨379, true, ((mkRat (230817) 1000000))⟩,
    ⟨356, true, ((mkRat (129569) 1000000))⟩,
    ⟨68, true, ((mkRat (196133) 1000000))⟩,
    ⟨679, true, ((mkRat (63577) 500000))⟩,
    ⟨389, true, ((mkRat (178319) 1000000))⟩,
    ⟨456, true, ((mkRat (90923) 500000))⟩,
    ⟨345, false, ((mkRat (68137) 100000))⟩,
    ⟨36, true, ((mkRat (315569) 1000000))⟩,
    ⟨37, true, ((mkRat (196547) 500000))⟩,
    ⟨38, true, ((mkRat (176917) 250000))⟩,
    ⟨48, true, ((mkRat (407781) 1000000))⟩,
    ⟨79, true, ((mkRat (102529) 250000))⟩,
    ⟨345, true, ((mkRat (80883) 200000))⟩,
    ⟨347, true, ((mkRat (416817) 1000000))⟩,
    ⟨348, true, ((mkRat (364319) 1000000))⟩,
    ⟨358, true, ((mkRat (83707) 200000))⟩,
    ⟨467, true, ((mkRat (156577) 500000))⟩,
    ⟨45, false, ((mkRat (492129) 1000000))⟩,
    ⟨369, true, ((mkRat (47441) 500000))⟩,
    ⟨456, false, ((mkRat (21297) 62500))⟩,
    ⟨589, true, ((mkRat (107567) 1000000))⟩,
    ⟨46, false, ((mkRat (270609) 500000))⟩,
    ⟨567, true, ((mkRat (24717) 250000))⟩,
    ⟨49, false, ((mkRat (13883) 31250))⟩,
    ⟨46, true, ((mkRat (345157) 1000000))⟩,
    ⟨69, true, ((mkRat (4751) 25000))⟩,
    ⟨459, true, ((mkRat (32813) 200000))⟩,
    ⟨467, false, ((mkRat (15513) 31250))⟩,
    ⟨36, false, ((mkRat (544563) 1000000))⟩,
    ⟨47, true, ((mkRat (751311) 1000000))⟩,
    ⟨79, true, ((mkRat (205097) 500000))⟩,
    ⟨458, true, ((mkRat (45579) 125000))⟩,
    ⟨45, true, ((mkRat (53817) 250000))⟩,
    ⟨59, true, ((mkRat (6039) 40000))⟩,
    ⟨49, true, ((mkRat (110931) 500000))⟩,
    ⟨357, true, ((mkRat (51893) 250000))⟩,
    ⟨58, true, ((mkRat (158269) 1000000))⟩,
    ⟨368, true, ((mkRat (196379) 1000000))⟩,
    ⟨379, true, ((mkRat (4623) 20000))⟩,
    ⟨356, true, ((mkRat (1039) 8000))⟩,
    ⟨68, true, ((mkRat (196263) 1000000))⟩,
    ⟨679, true, ((mkRat (6367) 50000))⟩,
    ⟨389, true, ((mkRat (89257) 500000))⟩,
    ⟨456, true, ((mkRat (182031) 1000000))⟩,
    ⟨345, false, ((mkRat (170319) 250000))⟩,
    ⟨36, true, ((mkRat (2527) 8000))⟩,
    ⟨37, true, ((mkRat (98393) 250000))⟩,
    ⟨48, true, ((mkRat (203931) 500000))⟩,
    ⟨79, true, ((mkRat (20519) 50000))⟩,
    ⟨347, true, ((mkRat (8343) 20000))⟩,
    ⟨348, true, ((mkRat (182257) 500000))⟩,
    ⟨358, true, ((mkRat (209627) 500000))⟩,
    ⟨467, true, ((mkRat (15667) 50000))⟩,
    ⟨369, true, ((mkRat (9491) 100000))⟩,
    ⟨456, false, ((mkRat (340479) 1000000))⟩,
    ⟨589, true, ((mkRat (26901) 250000))⟩,
    ⟨46, false, ((mkRat (67629) 125000))⟩,
    ⟨49, false, ((mkRat (55499) 125000))⟩,
    ⟨46, true, ((mkRat (345321) 1000000))⟩,
    ⟨69, true, ((mkRat (23761) 125000))⟩,
    ⟨459, true, ((mkRat (82059) 500000))⟩,
    ⟨36, false, ((mkRat (544487) 1000000))⟩,
    ⟨47, true, ((mkRat (751661) 1000000))⟩,
    ⟨79, true, ((mkRat (102607) 250000))⟩,
    ⟨458, true, ((mkRat (182361) 500000))⟩,
    ⟨45, true, ((mkRat (107663) 500000))⟩,
    ⟨49, true, ((mkRat (221909) 1000000))⟩,
    ⟨58, true, ((mkRat (39609) 250000))⟩,
    ⟨368, true, ((mkRat (196627) 1000000))⟩,
    ⟨379, true, ((mkRat (231337) 1000000))⟩,
    ⟨356, true, ((mkRat (130061) 1000000))⟩,
    ⟨68, true, ((mkRat (9817) 50000))⟩,
    ⟨679, true, ((mkRat (63723) 500000))⟩,
    ⟨456, true, ((mkRat (182141) 1000000))⟩,
    ⟨36, true, ((mkRat (316061) 1000000))⟩,
    ⟨38, true, ((mkRat (177257) 250000))⟩,
    ⟨79, true, ((mkRat (205267) 500000))⟩,
    ⟨345, true, ((mkRat (202601) 500000))⟩,
    ⟨347, true, ((mkRat (417337) 1000000))⟩,
    ⟨358, true, ((mkRat (52461) 125000))⟩,
    ⟨467, true, ((mkRat (156723) 500000))⟩,
    ⟨45, false, ((mkRat (245671) 500000))⟩,
    ⟨46, false, ((mkRat (270463) 500000))⟩,
    ⟨49, false, ((mkRat (221919) 500000))⟩,
    ⟨569, true, ((mkRat (51649) 500000))⟩]
theorem bittt_node_rpmppmpppmpStage0Records_eq : bittt_node_rpmppmpppmpStage0Records = bittt_node_rpmppmpppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmpStage0Area0_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area1_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area2_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area3_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area4_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area5_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area6_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area7_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area8_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area9_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area10_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area11_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area12_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area13_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area14_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area15_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area16_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area17_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area18_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area19_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area20_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area21_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area22_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area23_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area24_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area25_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area26_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area27_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area28_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area29_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area30_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area31_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area32_checked :
    bittt_node_rpmppmpppmpStage0.area.checkSlice .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records (384,1) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Area_checked :
    bittt_node_rpmppmpppmpStage0.area.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 1)] bittt_node_rpmppmpppmpStage0Records_eq (by decide +kernel) bittt_node_rpmppmpppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage0Area0_checked, bittt_node_rpmppmpppmpStage0Area1_checked, bittt_node_rpmppmpppmpStage0Area2_checked, bittt_node_rpmppmpppmpStage0Area3_checked, bittt_node_rpmppmpppmpStage0Area4_checked, bittt_node_rpmppmpppmpStage0Area5_checked, bittt_node_rpmppmpppmpStage0Area6_checked, bittt_node_rpmppmpppmpStage0Area7_checked, bittt_node_rpmppmpppmpStage0Area8_checked, bittt_node_rpmppmpppmpStage0Area9_checked, bittt_node_rpmppmpppmpStage0Area10_checked, bittt_node_rpmppmpppmpStage0Area11_checked, bittt_node_rpmppmpppmpStage0Area12_checked, bittt_node_rpmppmpppmpStage0Area13_checked, bittt_node_rpmppmpppmpStage0Area14_checked, bittt_node_rpmppmpppmpStage0Area15_checked, bittt_node_rpmppmpppmpStage0Area16_checked, bittt_node_rpmppmpppmpStage0Area17_checked, bittt_node_rpmppmpppmpStage0Area18_checked, bittt_node_rpmppmpppmpStage0Area19_checked, bittt_node_rpmppmpppmpStage0Area20_checked, bittt_node_rpmppmpppmpStage0Area21_checked, bittt_node_rpmppmpppmpStage0Area22_checked, bittt_node_rpmppmpppmpStage0Area23_checked, bittt_node_rpmppmpppmpStage0Area24_checked, bittt_node_rpmppmpppmpStage0Area25_checked, bittt_node_rpmppmpppmpStage0Area26_checked, bittt_node_rpmppmpppmpStage0Area27_checked, bittt_node_rpmppmpppmpStage0Area28_checked, bittt_node_rpmppmpppmpStage0Area29_checked, bittt_node_rpmppmpppmpStage0Area30_checked, bittt_node_rpmppmpppmpStage0Area31_checked, bittt_node_rpmppmpppmpStage0Area32_checked]

theorem bittt_node_rpmppmpppmpStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Factors3_checked :
    (listSlice bittt_node_rpmppmpppmpStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Factors_checked : bittt_node_rpmppmpppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage0Factors0_checked, bittt_node_rpmppmpppmpStage0Factors1_checked, bittt_node_rpmppmpppmpStage0Factors2_checked, bittt_node_rpmppmpppmpStage0Factors3_checked]

def bittt_node_rpmppmpppmpStage0CutData1 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmpStage0CutBox1 : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (109663) 250000), (mkRat (893301) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (265479) 500000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0CutData1 = some bittt_node_rpmppmpppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData2 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmpStage0CutBox2 : Box := [((mkRat (274) 625), (mkRat (92587) 100000)), ((mkRat (109663) 250000), (mkRat (893301) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224897) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (199549) 500000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (265479) 500000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox1 bittt_node_rpmppmpppmpStage0CutData2 = some bittt_node_rpmppmpppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData3 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmpStage0CutBox3 : Box := [((mkRat (274) 625), (mkRat (92587) 100000)), ((mkRat (109663) 250000), (mkRat (893301) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (113509) 500000), (mkRat (268247) 500000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (199549) 500000), (mkRat (677343) 1000000)), ((mkRat (357609) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (265479) 500000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (314013) 500000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox2 bittt_node_rpmppmpppmpStage0CutData3 = some bittt_node_rpmppmpppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData4 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmpStage0CutBox4 : Box := [((mkRat (274) 625), (mkRat (92587) 100000)), ((mkRat (109663) 250000), (mkRat (893301) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (212629) 1000000)), ((mkRat (113509) 500000), (mkRat (5299) 10000)), ((mkRat (116407) 1000000), (mkRat (211729) 1000000)), ((mkRat (199549) 500000), (mkRat (677343) 1000000)), ((mkRat (357609) 1000000), (mkRat (305981) 500000)), ((mkRat (225739) 250000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (265479) 500000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (314013) 500000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox3 bittt_node_rpmppmpppmpStage0CutData4 = some bittt_node_rpmppmpppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData5 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmpStage0CutBox5 : Box := [((mkRat (109663) 250000), (mkRat (92587) 100000)), ((mkRat (45591) 100000), (mkRat (446631) 500000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (212629) 1000000)), ((mkRat (113509) 500000), (mkRat (5299) 10000)), ((mkRat (116407) 1000000), (mkRat (211729) 1000000)), ((mkRat (199549) 500000), (mkRat (677343) 1000000)), ((mkRat (357609) 1000000), (mkRat (305981) 500000)), ((mkRat (225739) 250000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (534757) 1000000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (314013) 500000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox4 bittt_node_rpmppmpppmpStage0CutData5 = some bittt_node_rpmppmpppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData6 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmpStage0CutBox6 : Box := [((mkRat (109663) 250000), (mkRat (457319) 500000)), ((mkRat (45591) 100000), (mkRat (446631) 500000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (212629) 1000000)), ((mkRat (113943) 500000), (mkRat (5299) 10000)), ((mkRat (29181) 250000), (mkRat (211729) 1000000)), ((mkRat (12583) 31250), (mkRat (677343) 1000000)), ((mkRat (357979) 1000000), (mkRat (305981) 500000)), ((mkRat (225739) 250000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (534757) 1000000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (314013) 500000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox5 bittt_node_rpmppmpppmpStage0CutData6 = some bittt_node_rpmppmpppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData7 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmpStage0CutBox7 : Box := [((mkRat (109663) 250000), (mkRat (457319) 500000)), ((mkRat (45591) 100000), (mkRat (446631) 500000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (212167) 1000000)), ((mkRat (113943) 500000), (mkRat (529857) 1000000)), ((mkRat (29181) 250000), (mkRat (105807) 500000)), ((mkRat (12583) 31250), (mkRat (671047) 1000000)), ((mkRat (357979) 1000000), (mkRat (305981) 500000)), ((mkRat (225739) 250000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (534757) 1000000), (mkRat (44013) 50000)), ((mkRat (764301) 1000000), 1), ((mkRat (84983) 250000), (mkRat (125547) 200000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox6 bittt_node_rpmppmpppmpStage0CutData7 = some bittt_node_rpmppmpppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData8 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmpStage0CutBox8 : Box := [((mkRat (45591) 100000), (mkRat (457319) 500000)), ((mkRat (45591) 100000), (mkRat (446631) 500000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (101679) 1000000), (mkRat (212167) 1000000)), ((mkRat (113943) 500000), (mkRat (529857) 1000000)), ((mkRat (29181) 250000), (mkRat (105807) 500000)), ((mkRat (12583) 31250), (mkRat (671047) 1000000)), ((mkRat (357979) 1000000), (mkRat (61149) 100000)), ((mkRat (903361) 1000000), 1), ((mkRat (568041) 1000000), (mkRat (440371) 500000)), ((mkRat (534757) 1000000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (84983) 250000), (mkRat (125547) 200000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox7 bittt_node_rpmppmpppmpStage0CutData8 = some bittt_node_rpmppmpppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData9 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmpStage0CutBox9 : Box := [((mkRat (45591) 100000), (mkRat (457319) 500000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (101679) 1000000), (mkRat (212167) 1000000)), ((mkRat (113943) 500000), (mkRat (529857) 1000000)), ((mkRat (29181) 250000), (mkRat (105807) 500000)), ((mkRat (12583) 31250), (mkRat (671047) 1000000)), ((mkRat (357979) 1000000), (mkRat (61149) 100000)), ((mkRat (903361) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (84983) 250000), (mkRat (125547) 200000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox8 bittt_node_rpmppmpppmpStage0CutData9 = some bittt_node_rpmppmpppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData10 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmpStage0CutBox10 : Box := [((mkRat (45591) 100000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (101679) 1000000), (mkRat (212167) 1000000)), ((mkRat (57237) 250000), (mkRat (529857) 1000000)), ((mkRat (29181) 250000), (mkRat (105807) 500000)), ((mkRat (10099) 25000), (mkRat (671047) 1000000)), ((mkRat (357979) 1000000), (mkRat (61149) 100000)), ((mkRat (903361) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (125547) 200000)), ((mkRat (145877) 200000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox9 bittt_node_rpmppmpppmpStage0CutData10 = some bittt_node_rpmppmpppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData11 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmpStage0CutBox11 : Box := [((mkRat (45591) 100000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (101679) 1000000), (mkRat (212167) 1000000)), ((mkRat (57237) 250000), (mkRat (529857) 1000000)), ((mkRat (58417) 500000), (mkRat (105807) 500000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (61149) 100000)), ((mkRat (903361) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox10 bittt_node_rpmppmpppmpStage0CutData11 = some bittt_node_rpmppmpppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData12 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppmpStage0CutBox12 : Box := [((mkRat (45591) 100000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (101679) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox11 bittt_node_rpmppmpppmpStage0CutData12 = some bittt_node_rpmppmpppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage0CutData13 : List Cut := (bittt_node_rpmppmpppmpStage0.coordinate.updates.drop 60).take 2
def bittt_node_rpmppmpppmpStage0CutBox13 : Box := [((mkRat (228131) 500000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (49581) 125000)), ((mkRat (101679) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0CutBox12 bittt_node_rpmppmpppmpStage0CutData13 = some bittt_node_rpmppmpppmpStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0.coordinate.updates = some bittt_node_rpmppmpppmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmpStage0CutData1 ++ (bittt_node_rpmppmpppmpStage0CutData2 ++ (bittt_node_rpmppmpppmpStage0CutData3 ++ (bittt_node_rpmppmpppmpStage0CutData4 ++ (bittt_node_rpmppmpppmpStage0CutData5 ++ (bittt_node_rpmppmpppmpStage0CutData6 ++ (bittt_node_rpmppmpppmpStage0CutData7 ++ (bittt_node_rpmppmpppmpStage0CutData8 ++ (bittt_node_rpmppmpppmpStage0CutData9 ++ (bittt_node_rpmppmpppmpStage0CutData10 ++ (bittt_node_rpmppmpppmpStage0CutData11 ++ (bittt_node_rpmppmpppmpStage0CutData12 ++ (bittt_node_rpmppmpppmpStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmpStage0CutBox13 = bittt_node_rpmppmpppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0Input updates = some bittt_node_rpmppmpppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage0Cut12_checked (bittt_node_rpmppmpppmpStage0Cut13_checked))))))))))))))

theorem bittt_node_rpmppmpppmpStage0Coordinate_checked :
    bittt_node_rpmppmpppmpStage0.coordinate.check .bittt bittt_node_rpmppmpppmpStage0Input bittt_node_rpmppmpppmpStage0Facts6 bittt_node_rpmppmpppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmpStage0Factors_checked bittt_node_rpmppmpppmpStage0Cuts_checked

theorem bittt_node_rpmppmpppmpStage0_checked : bittt_node_rpmppmpppmpStage0.check .bittt bittt_node_rpmppmpppmpStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmpStage0Signs_checked bittt_node_rpmppmpppmpStage0Area_checked (bittt_node_rpmppmpppmpStage0Records_eq ▸ bittt_node_rpmppmpppmpStage0Coordinate_checked)

def bittt_node_rpmppmpppmpStage1Input : Box := [((mkRat (228131) 500000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893207) 1000000)), ((mkRat (20821) 200000), (mkRat (49581) 125000)), ((mkRat (101679) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (44013) 50000)), ((mkRat (382349) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]

def bittt_node_rpmppmpppmpStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmppmpppmpStage1SignData1 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 0).take 8
def bittt_node_rpmppmpppmpStage1Facts1 : List SFact := bittt_node_rpmppmpppmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts0
theorem bittt_node_rpmppmpppmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts0 bittt_node_rpmppmpppmpStage1SignData1 = some bittt_node_rpmppmpppmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1SignData2 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 8).take 8
def bittt_node_rpmppmpppmpStage1Facts2 : List SFact := bittt_node_rpmppmpppmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts1
theorem bittt_node_rpmppmpppmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts1 bittt_node_rpmppmpppmpStage1SignData2 = some bittt_node_rpmppmpppmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1SignData3 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 16).take 8
def bittt_node_rpmppmpppmpStage1Facts3 : List SFact := bittt_node_rpmppmpppmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts2
theorem bittt_node_rpmppmpppmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts2 bittt_node_rpmppmpppmpStage1SignData3 = some bittt_node_rpmppmpppmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1SignData4 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 24).take 8
def bittt_node_rpmppmpppmpStage1Facts4 : List SFact := bittt_node_rpmppmpppmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts3
theorem bittt_node_rpmppmpppmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts3 bittt_node_rpmppmpppmpStage1SignData4 = some bittt_node_rpmppmpppmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1SignData5 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 32).take 8
def bittt_node_rpmppmpppmpStage1Facts5 : List SFact := bittt_node_rpmppmpppmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts4
theorem bittt_node_rpmppmpppmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts4 bittt_node_rpmppmpppmpStage1SignData5 = some bittt_node_rpmppmpppmpStage1Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1SignData6 : List SignStep := (bittt_node_rpmppmpppmpStage1.signs.drop 40).take 1
def bittt_node_rpmppmpppmpStage1Facts6 : List SFact := bittt_node_rpmppmpppmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpStage1Facts5
theorem bittt_node_rpmppmpppmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts5 bittt_node_rpmppmpppmpStage1SignData6 = some bittt_node_rpmppmpppmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts0 bittt_node_rpmppmpppmpStage1.signs = some bittt_node_rpmppmpppmpStage1Facts6 := by
  let chunks := bittt_node_rpmppmpppmpStage1SignData1 ++ (bittt_node_rpmppmpppmpStage1SignData2 ++ (bittt_node_rpmppmpppmpStage1SignData3 ++ (bittt_node_rpmppmpppmpStage1SignData4 ++ (bittt_node_rpmppmpppmpStage1SignData5 ++ (bittt_node_rpmppmpppmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts0 steps = some bittt_node_rpmppmpppmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmpStage1Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmpStage1Signs5_checked (bittt_node_rpmppmpppmpStage1Signs6_checked))))))

theorem bittt_node_rpmppmpppmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Seeds_checked : bittt_node_rpmppmpppmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage1Seeds0_checked, bittt_node_rpmppmpppmpStage1Seeds1_checked, bittt_node_rpmppmpppmpStage1Seeds2_checked, bittt_node_rpmppmpppmpStage1Seeds3_checked, bittt_node_rpmppmpppmpStage1Seeds4_checked, bittt_node_rpmppmpppmpStage1Seeds5_checked, bittt_node_rpmppmpppmpStage1Seeds6_checked]

def bittt_node_rpmppmpppmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (114494628977) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (7373653257) 40000000000))⟩,
    ⟨46, true, ((mkRat (274524277311) 1000000000000))⟩,
    ⟨47, true, ((mkRat (89765875073) 125000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (65122396939) 200000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197882941541) 200000000000))⟩,
    ⟨36, false, ((mkRat (2844143721) 5000000000))⟩,
    ⟨38, false, ((mkRat (47208715919) 50000000000))⟩,
    ⟨39, false, ((mkRat (165831434599) 200000000000))⟩,
    ⟨45, false, ((mkRat (258981717857) 500000000000))⟩,
    ⟨47, false, ((mkRat (942177287959) 1000000000000))⟩,
    ⟨48, false, ((mkRat (401253136029) 500000000000))⟩,
    ⟨49, false, ((mkRat (553115474537) 1000000000000))⟩,
    ⟨78, false, ((mkRat (173762324581) 250000000000))⟩,
    ⟨347, false, ((mkRat (697498645487) 1000000000000))⟩,
    ⟨358, false, ((mkRat (17231436527) 25000000000))⟩,
    ⟨359, false, ((mkRat (58167937301) 100000000000))⟩,
    ⟨457, false, ((mkRat (389082268387) 500000000000))⟩,
    ⟨578, false, ((mkRat (67764593689) 125000000000))⟩,
    ⟨345, false, ((mkRat (356037) 500000))⟩,
    ⟨46, false, ((mkRat (285089) 500000))⟩,
    ⟨456, false, ((mkRat (81233) 200000))⟩,
    ⟨45, true, ((mkRat (48659) 250000))⟩,
    ⟨37, true, ((mkRat (146699) 500000))⟩,
    ⟨58, true, ((mkRat (128669) 1000000))⟩,
    ⟨59, true, ((mkRat (128669) 1000000))⟩,
    ⟨49, true, ((mkRat (108939) 500000))⟩,
    ⟨459, true, ((mkRat (33987) 250000))⟩,
    ⟨357, true, ((mkRat (18307) 100000))⟩,
    ⟨368, true, ((mkRat (151689) 1000000))⟩,
    ⟨678, true, ((mkRat (25553) 200000))⟩,
    ⟨567, true, ((mkRat (48021) 500000))⟩,
    ⟨379, true, ((mkRat (81799) 500000))⟩,
    ⟨356, true, ((mkRat (19377) 200000))⟩,
    ⟨456, true, ((mkRat (683) 4000))⟩,
    ⟨68, true, ((mkRat (172871) 1000000))⟩,
    ⟨389, true, ((mkRat (32909) 200000))⟩,
    ⟨589, true, ((mkRat (5869) 62500))⟩,
    ⟨69, true, ((mkRat (149011) 1000000))⟩,
    ⟨589, true, ((mkRat (48447) 500000))⟩,
    ⟨345, false, ((mkRat (701779) 1000000))⟩,
    ⟨36, true, ((mkRat (56577) 200000))⟩,
    ⟨37, true, ((mkRat (36907) 100000))⟩,
    ⟨48, true, ((mkRat (201939) 500000))⟩,
    ⟨79, true, ((mkRat (335011) 1000000))⟩,
    ⟨347, true, ((mkRat (174799) 500000))⟩,
    ⟨348, true, ((mkRat (70109) 200000))⟩,
    ⟨467, false, ((mkRat (511373) 1000000))⟩,
    ⟨458, true, ((mkRat (162921) 500000))⟩,
    ⟨578, true, ((mkRat (316807) 1000000))⟩,
    ⟨368, true, ((mkRat (165457) 1000000))⟩,
    ⟨59, true, ((mkRat (137827) 1000000))⟩,
    ⟨456, false, ((mkRat (92133) 250000))⟩,
    ⟨589, true, ((mkRat (104697) 1000000))⟩,
    ⟨49, false, ((mkRat (514167) 1000000))⟩,
    ⟨569, true, ((mkRat (10201) 100000))⟩,
    ⟨69, true, ((mkRat (46213) 250000))⟩,
    ⟨46, true, ((mkRat (162503) 500000))⟩,
    ⟨678, true, ((mkRat (64391) 500000))⟩,
    ⟨459, true, ((mkRat (78633) 500000))⟩,
    ⟨456, true, ((mkRat (88391) 500000))⟩,
    ⟨467, false, ((mkRat (98067) 200000))⟩,
    ⟨36, false, ((mkRat (275653) 500000))⟩,
    ⟨78, true, ((mkRat (394653) 1000000))⟩,
    ⟨79, true, ((mkRat (92713) 250000))⟩,
    ⟨345, true, ((mkRat (366667) 1000000))⟩,
    ⟨358, true, ((mkRat (177671) 500000))⟩,
    ⟨458, true, ((mkRat (354963) 1000000))⟩,
    ⟨45, true, ((mkRat (104669) 500000))⟩,
    ⟨58, true, ((mkRat (18279) 125000))⟩,
    ⟨59, true, ((mkRat (148253) 1000000))⟩,
    ⟨459, true, ((mkRat (165157) 1000000))⟩,
    ⟨357, true, ((mkRat (95221) 500000))⟩,
    ⟨456, true, ((mkRat (181941) 1000000))⟩,
    ⟨678, true, ((mkRat (28623) 200000))⟩,
    ⟨379, true, ((mkRat (38521) 200000))⟩,
    ⟨368, true, ((mkRat (91423) 500000))⟩,
    ⟨356, true, ((mkRat (60697) 500000))⟩,
    ⟨68, true, ((mkRat (11701) 62500))⟩,
    ⟨679, true, ((mkRat (21783) 200000))⟩,
    ⟨389, true, ((mkRat (85757) 500000))⟩,
    ⟨345, false, ((mkRat (687077) 1000000))⟩,
    ⟨36, true, ((mkRat (153697) 500000))⟩,
    ⟨37, true, ((mkRat (188221) 500000))⟩,
    ⟨78, true, ((mkRat (423331) 1000000))⟩,
    ⟨79, true, ((mkRat (386767) 1000000))⟩,
    ⟨345, true, ((mkRat (79267) 200000))⟩,
    ⟨347, true, ((mkRat (75721) 200000))⟩,
    ⟨348, true, ((mkRat (178757) 500000))⟩,
    ⟨358, true, ((mkRat (9931) 25000))⟩,
    ⟨458, true, ((mkRat (181427) 500000))⟩,
    ⟨467, true, ((mkRat (58983) 200000))⟩,
    ⟨45, false, ((mkRat (6251) 12500))⟩,
    ⟨369, true, ((mkRat (753) 8000))⟩,
    ⟨456, false, ((mkRat (362123) 1000000))⟩,
    ⟨589, true, ((mkRat (26561) 250000))⟩,
    ⟨46, false, ((mkRat (554263) 1000000))⟩,
    ⟨567, true, ((mkRat (97613) 1000000))⟩,
    ⟨49, false, ((mkRat (462411) 1000000))⟩,
    ⟨46, true, ((mkRat (338943) 1000000))⟩,
    ⟨69, true, ((mkRat (188749) 1000000))⟩,
    ⟨459, true, ((mkRat (20767) 125000))⟩,
    ⟨456, true, ((mkRat (18439) 100000))⟩,
    ⟨467, false, ((mkRat (48781) 100000))⟩,
    ⟨36, false, ((mkRat (136571) 250000))⟩,
    ⟨47, true, ((mkRat (363429) 500000))⟩,
    ⟨79, true, ((mkRat (48833) 125000))⟩,
    ⟨345, true, ((mkRat (6231) 15625))⟩,
    ⟨458, true, ((mkRat (18269) 50000))⟩,
    ⟨45, true, ((mkRat (42727) 200000))⟩,
    ⟨58, true, ((mkRat (150019) 1000000))⟩,
    ⟨59, true, ((mkRat (3757) 25000))⟩,
    ⟨49, true, ((mkRat (109521) 500000))⟩,
    ⟨459, true, ((mkRat (167463) 1000000))⟩,
    ⟨357, true, ((mkRat (8129) 40000))⟩,
    ⟨456, true, ((mkRat (36969) 200000))⟩,
    ⟨678, true, ((mkRat (75473) 500000))⟩,
    ⟨379, true, ((mkRat (218147) 1000000))⟩,
    ⟨368, true, ((mkRat (47137) 250000))⟩,
    ⟨356, true, ((mkRat (128749) 1000000))⟩,
    ⟨68, true, ((mkRat (192677) 1000000))⟩,
    ⟨679, true, ((mkRat (117687) 1000000))⟩,
    ⟨389, true, ((mkRat (174377) 1000000))⟩,
    ⟨345, false, ((mkRat (34139) 50000))⟩,
    ⟨36, true, ((mkRat (314749) 1000000))⟩,
    ⟨37, true, ((mkRat (15569) 40000))⟩,
    ⟨38, true, ((mkRat (347987) 500000))⟩,
    ⟨48, true, ((mkRat (202521) 500000))⟩,
    ⟨78, true, ((mkRat (436623) 1000000))⟩,
    ⟨79, true, ((mkRat (99859) 250000))⟩,
    ⟨345, true, ((mkRat (203297) 500000))⟩,
    ⟨347, true, ((mkRat (404147) 1000000))⟩,
    ⟨348, true, ((mkRat (360377) 1000000))⟩,
    ⟨358, true, ((mkRat (410297) 1000000))⟩,
    ⟨458, true, ((mkRat (366707) 1000000))⟩,
    ⟨467, true, ((mkRat (303687) 1000000))⟩,
    ⟨45, false, ((mkRat (489821) 1000000))⟩,
    ⟨369, true, ((mkRat (94817) 1000000))⟩,
    ⟨456, false, ((mkRat (174857) 500000))⟩,
    ⟨589, true, ((mkRat (106853) 1000000))⟩,
    ⟨46, false, ((mkRat (545491) 1000000))⟩,
    ⟨567, true, ((mkRat (98479) 1000000))⟩,
    ⟨49, false, ((mkRat (224871) 500000))⟩,
    ⟨46, true, ((mkRat (344151) 1000000))⟩,
    ⟨69, true, ((mkRat (593) 3125))⟩,
    ⟨459, true, ((mkRat (3351) 20000))⟩,
    ⟨456, true, ((mkRat (18567) 100000))⟩,
    ⟨467, false, ((mkRat (243209) 500000))⟩,
    ⟨36, false, ((mkRat (544581) 1000000))⟩,
    ⟨47, true, ((mkRat (370419) 500000))⟩,
    ⟨79, true, ((mkRat (400447) 1000000))⟩,
    ⟨345, true, ((mkRat (407419) 1000000))⟩,
    ⟨458, true, ((mkRat (367403) 1000000))⟩,
    ⟨45, true, ((mkRat (215193) 1000000))⟩,
    ⟨59, true, ((mkRat (75461) 500000))⟩,
    ⟨49, true, ((mkRat (110453) 500000))⟩,
    ⟨459, true, ((mkRat (168187) 1000000))⟩,
    ⟨357, true, ((mkRat (209121) 1000000))⟩,
    ⟨58, true, ((mkRat (15493) 100000))⟩,
    ⟨456, true, ((mkRat (46449) 250000))⟩,
    ⟨678, true, ((mkRat (6373) 40000))⟩,
    ⟨379, true, ((mkRat (45263) 200000))⟩,
    ⟨368, true, ((mkRat (24241) 125000))⟩,
    ⟨356, true, ((mkRat (132927) 1000000))⟩,
    ⟨68, true, ((mkRat (194949) 1000000))⟩,
    ⟨679, true, ((mkRat (30973) 250000))⟩,
    ⟨389, true, ((mkRat (177093) 1000000))⟩,
    ⟨345, false, ((mkRat (340611) 500000))⟩,
    ⟨36, true, ((mkRat (318927) 1000000))⟩,
    ⟨37, true, ((mkRat (395121) 1000000))⟩,
    ⟨38, true, ((mkRat (176951) 250000))⟩,
    ⟨48, true, ((mkRat (203453) 500000))⟩,
    ⟨79, true, ((mkRat (101663) 250000))⟩,
    ⟨345, true, ((mkRat (411723) 1000000))⟩,
    ⟨347, true, ((mkRat (82463) 200000))⟩,
    ⟨348, true, ((mkRat (363093) 1000000))⟩,
    ⟨358, true, ((mkRat (83971) 200000))⟩,
    ⟨458, true, ((mkRat (9201) 25000))⟩,
    ⟨467, true, ((mkRat (77473) 250000))⟩,
    ⟨45, false, ((mkRat (121173) 250000))⟩,
    ⟨369, true, ((mkRat (9521) 100000))⟩,
    ⟨456, false, ((mkRat (343299) 1000000))⟩,
    ⟨589, true, ((mkRat (671) 6250))⟩,
    ⟨46, false, ((mkRat (269643) 500000))⟩,
    ⟨567, true, ((mkRat (99091) 1000000))⟩,
    ⟨49, false, ((mkRat (221263) 500000))⟩,
    ⟨46, true, ((mkRat (173359) 500000))⟩,
    ⟨69, true, ((mkRat (47597) 250000))⟩,
    ⟨459, true, ((mkRat (168211) 1000000))⟩,
    ⟨456, true, ((mkRat (186327) 1000000))⟩,
    ⟨467, false, ((mkRat (97087) 200000))⟩,
    ⟨36, false, ((mkRat (13589) 25000))⟩,
    ⟨47, true, ((mkRat (74961) 100000))⟩,
    ⟨79, true, ((mkRat (5091) 12500))⟩,
    ⟨345, true, ((mkRat (206127) 500000))⟩,
    ⟨458, true, ((mkRat (368571) 1000000))⟩,
    ⟨45, true, ((mkRat (54009) 250000))⟩,
    ⟨59, true, ((mkRat (151313) 1000000))⟩,
    ⟨49, true, ((mkRat (55519) 250000))⟩,
    ⟨357, true, ((mkRat (212261) 1000000))⟩,
    ⟨58, true, ((mkRat (15837) 100000))⟩,
    ⟨368, true, ((mkRat (24827) 125000))⟩,
    ⟨678, true, ((mkRat (164481) 1000000))⟩,
    ⟨379, true, ((mkRat (231441) 1000000))⟩,
    ⟨356, true, ((mkRat (67811) 500000))⟩,
    ⟨456, true, ((mkRat (186947) 1000000))⟩,
    ⟨68, true, ((mkRat (39247) 200000))⟩,
    ⟨679, true, ((mkRat (126363) 1000000))⟩,
    ⟨389, true, ((mkRat (179067) 1000000))⟩,
    ⟨345, false, ((mkRat (680379) 1000000))⟩,
    ⟨36, true, ((mkRat (160811) 500000))⟩,
    ⟨37, true, ((mkRat (398261) 1000000))⟩,
    ⟨38, true, ((mkRat (716473) 1000000))⟩,
    ⟨48, true, ((mkRat (102019) 250000))⟩,
    ⟨79, true, ((mkRat (409751) 1000000))⟩,
    ⟨345, true, ((mkRat (415569) 1000000))⟩,
    ⟨347, true, ((mkRat (417441) 1000000))⟩,
    ⟨348, true, ((mkRat (365067) 1000000))⟩,
    ⟨358, true, ((mkRat (213619) 500000))⟩,
    ⟨467, true, ((mkRat (312363) 1000000))⟩,
    ⟨45, false, ((mkRat (240423) 500000))⟩,
    ⟨369, true, ((mkRat (95463) 1000000))⟩,
    ⟨456, false, ((mkRat (338837) 1000000))⟩,
    ⟨589, true, ((mkRat (4309) 40000))⟩,
    ⟨46, false, ((mkRat (107363) 200000))⟩,
    ⟨567, true, ((mkRat (19867) 200000))⟩,
    ⟨49, false, ((mkRat (439427) 1000000))⟩,
    ⟨46, true, ((mkRat (348261) 1000000))⟩,
    ⟨69, true, ((mkRat (38179) 200000))⟩,
    ⟨459, true, ((mkRat (42193) 250000))⟩,
    ⟨467, false, ((mkRat (485043) 1000000))⟩,
    ⟨36, false, ((mkRat (1357) 2500))⟩,
    ⟨47, true, ((mkRat (94203) 125000))⟩,
    ⟨79, true, ((mkRat (205129) 500000))⟩,
    ⟨458, true, ((mkRat (369497) 1000000))⟩,
    ⟨45, true, ((mkRat (216603) 1000000))⟩,
    ⟨59, true, ((mkRat (37903) 250000))⟩,
    ⟨49, true, ((mkRat (222611) 1000000))⟩,
    ⟨357, true, ((mkRat (1073) 5000))⟩,
    ⟨58, true, ((mkRat (32173) 200000))⟩,
    ⟨368, true, ((mkRat (201153) 1000000))⟩,
    ⟨678, true, ((mkRat (83763) 500000))⟩,
    ⟨379, true, ((mkRat (29213) 125000))⟩,
    ⟨356, true, ((mkRat (137369) 1000000))⟩,
    ⟨456, true, ((mkRat (23451) 125000))⟩,
    ⟨68, true, ((mkRat (197089) 1000000))⟩,
    ⟨679, true, ((mkRat (127843) 1000000))⟩,
    ⟨389, true, ((mkRat (45107) 250000))⟩,
    ⟨345, false, ((mkRat (169953) 250000))⟩,
    ⟨36, true, ((mkRat (323369) 1000000))⟩,
    ⟨37, true, ((mkRat (2003) 5000))⟩,
    ⟨38, true, ((mkRat (721611) 1000000))⟩,
    ⟨48, true, ((mkRat (408611) 1000000))⟩,
    ⟨79, true, ((mkRat (205869) 500000))⟩,
    ⟨345, true, ((mkRat (417977) 1000000))⟩,
    ⟨347, true, ((mkRat (52463) 125000))⟩,
    ⟨348, true, ((mkRat (91607) 250000))⟩,
    ⟨358, true, ((mkRat (215761) 500000))⟩,
    ⟨467, true, ((mkRat (313843) 1000000))⟩,
    ⟨45, false, ((mkRat (239219) 500000))⟩,
    ⟨369, true, ((mkRat (95627) 1000000))⟩,
    ⟨456, false, ((mkRat (84233) 250000))⟩,
    ⟨589, true, ((mkRat (107979) 1000000))⟩,
    ⟨46, false, ((mkRat (107067) 200000))⟩,
    ⟨567, true, ((mkRat (99481) 1000000))⟩,
    ⟨49, false, ((mkRat (1367) 3125))⟩,
    ⟨46, true, ((mkRat (21827) 62500))⟩,
    ⟨69, true, ((mkRat (47799) 250000))⟩,
    ⟨459, true, ((mkRat (33807) 200000))⟩,
    ⟨467, false, ((mkRat (60601) 125000))⟩,
    ⟨36, false, ((mkRat (108467) 200000))⟩,
    ⟨47, true, ((mkRat (30243) 40000))⟩,
    ⟨79, true, ((mkRat (412039) 1000000))⟩,
    ⟨458, true, ((mkRat (185007) 500000))⟩,
    ⟨45, true, ((mkRat (43391) 200000))⟩,
    ⟨59, true, ((mkRat (75897) 500000))⟩,
    ⟨49, true, ((mkRat (111469) 500000))⟩,
    ⟨357, true, ((mkRat (54037) 250000))⟩,
    ⟨58, true, ((mkRat (32403) 200000))⟩,
    ⟨368, true, ((mkRat (12673) 62500))⟩,
    ⟨678, true, ((mkRat (169003) 1000000))⟩,
    ⟨379, true, ((mkRat (29393) 125000))⟩,
    ⟨356, true, ((mkRat (138471) 1000000))⟩,
    ⟨456, true, ((mkRat (37601) 200000))⟩,
    ⟨68, true, ((mkRat (197597) 1000000))⟩,
    ⟨679, true, ((mkRat (5143) 40000))⟩,
    ⟨389, true, ((mkRat (181159) 1000000))⟩,
    ⟨345, false, ((mkRat (33973) 50000))⟩,
    ⟨36, true, ((mkRat (324471) 1000000))⟩,
    ⟨37, true, ((mkRat (100537) 250000))⟩,
    ⟨358, false, ((mkRat (17229) 25000))⟩,
    ⟨38, true, ((mkRat (181209) 250000))⟩,
    ⟨48, true, ((mkRat (204469) 500000))⟩,
    ⟨79, true, ((mkRat (412771) 1000000))⟩,
    ⟨345, true, ((mkRat (104869) 250000))⟩,
    ⟨347, true, ((mkRat (52643) 125000))⟩,
    ⟨348, true, ((mkRat (367159) 1000000))⟩,
    ⟨358, true, ((mkRat (434239) 1000000))⟩,
    ⟨467, true, ((mkRat (12583) 40000))⟩,
    ⟨45, false, ((mkRat (476939) 1000000))⟩,
    ⟨369, true, ((mkRat (95731) 1000000))⟩,
    ⟨456, false, ((mkRat (335789) 1000000))⟩,
    ⟨589, true, ((mkRat (108117) 1000000))⟩,
    ⟨46, false, ((mkRat (534603) 1000000))⟩,
    ⟨567, true, ((mkRat (99553) 1000000))⟩,
    ⟨49, false, ((mkRat (436407) 1000000))⟩,
    ⟨46, true, ((mkRat (349857) 1000000))⟩,
    ⟨69, true, ((mkRat (191401) 1000000))⟩,
    ⟨459, true, ((mkRat (169193) 1000000))⟩,
    ⟨467, false, ((mkRat (484693) 1000000))⟩,
    ⟨36, false, ((mkRat (271013) 500000))⟩,
    ⟨47, true, ((mkRat (94679) 125000))⟩,
    ⟨79, true, ((mkRat (25811) 62500))⟩,
    ⟨458, true, ((mkRat (37031) 100000))⟩,
    ⟨45, true, ((mkRat (108593) 500000))⟩,
    ⟨59, true, ((mkRat (30383) 200000))⟩,
    ⟨49, true, ((mkRat (111559) 500000))⟩,
    ⟨357, true, ((mkRat (1357) 6250))⟩,
    ⟨58, true, ((mkRat (20339) 125000))⟩,
    ⟨368, true, ((mkRat (203709) 1000000))⟩,
    ⟨678, true, ((mkRat (169841) 1000000))⟩,
    ⟨379, true, ((mkRat (2359) 10000))⟩,
    ⟨356, true, ((mkRat (4349) 31250))⟩,
    ⟨456, true, ((mkRat (94113) 500000))⟩,
    ⟨68, true, ((mkRat (39579) 200000))⟩,
    ⟨679, true, ((mkRat (32257) 250000))⟩,
    ⟨389, true, ((mkRat (181619) 1000000))⟩,
    ⟨345, false, ((mkRat (679229) 1000000))⟩,
    ⟨36, true, ((mkRat (20323) 62500))⟩,
    ⟨37, true, ((mkRat (5039) 12500))⟩,
    ⟨358, false, ((mkRat (688463) 1000000))⟩,
    ⟨38, true, ((mkRat (181693) 250000))⟩,
    ⟨48, true, ((mkRat (204559) 500000))⟩,
    ⟨79, true, ((mkRat (413429) 1000000))⟩,
    ⟨345, true, ((mkRat (210197) 500000))⟩,
    ⟨347, true, ((mkRat (4219) 10000))⟩,
    ⟨348, true, ((mkRat (367619) 1000000))⟩,
    ⟨358, true, ((mkRat (435877) 1000000))⟩,
    ⟨467, true, ((mkRat (78757) 250000))⟩,
    ⟨45, false, ((mkRat (476021) 1000000))⟩,
    ⟨369, true, ((mkRat (23949) 250000))⟩,
    ⟨456, false, ((mkRat (167597) 500000))⟩,
    ⟨589, true, ((mkRat (21641) 200000))⟩,
    ⟨46, false, ((mkRat (10683) 20000))⟩,
    ⟨567, true, ((mkRat (49799) 500000))⟩,
    ⟨49, false, ((mkRat (435749) 1000000))⟩,
    ⟨46, true, ((mkRat (43797) 125000))⟩,
    ⟨69, true, ((mkRat (191617) 1000000))⟩,
    ⟨459, true, ((mkRat (42319) 250000))⟩,
    ⟨467, false, ((mkRat (24231) 50000))⟩,
    ⟨36, false, ((mkRat (108349) 200000))⟩,
    ⟨47, true, ((mkRat (189601) 250000))⟩,
    ⟨79, true, ((mkRat (82729) 200000))⟩,
    ⟨458, true, ((mkRat (370481) 1000000))⟩,
    ⟨45, true, ((mkRat (54347) 250000))⟩,
    ⟨59, true, ((mkRat (152031) 1000000))⟩,
    ⟨49, true, ((mkRat (13953) 62500))⟩,
    ⟨357, true, ((mkRat (108859) 500000))⟩,
    ⟨58, true, ((mkRat (5097) 31250))⟩,
    ⟨368, true, ((mkRat (102149) 500000))⟩,
    ⟨379, true, ((mkRat (236399) 1000000))⟩,
    ⟨356, true, ((mkRat (34899) 250000))⟩,
    ⟨456, true, ((mkRat (188379) 1000000))⟩,
    ⟨68, true, ((mkRat (198079) 1000000))⟩,
    ⟨679, true, ((mkRat (12933) 100000))⟩,
    ⟨389, true, ((mkRat (36377) 200000))⟩,
    ⟨345, false, ((mkRat (679027) 1000000))⟩,
    ⟨36, true, ((mkRat (81399) 250000))⟩,
    ⟨37, true, ((mkRat (201859) 500000))⟩,
    ⟨358, false, ((mkRat (688071) 1000000))⟩,
    ⟨48, true, ((mkRat (12789) 31250))⟩,
    ⟨79, true, ((mkRat (413947) 1000000))⟩,
    ⟨347, true, ((mkRat (422399) 1000000))⟩,
    ⟨348, true, ((mkRat (73577) 200000))⟩,
    ⟨358, true, ((mkRat (218447) 500000))⟩,
    ⟨467, true, ((mkRat (31533) 100000))⟩,
    ⟨369, true, ((mkRat (23959) 250000))⟩,
    ⟨456, false, ((mkRat (334793) 1000000))⟩,
    ⟨589, true, ((mkRat (54129) 500000))⟩,
    ⟨46, false, ((mkRat (66731) 125000))⟩,
    ⟨49, false, ((mkRat (435231) 1000000))⟩,
    ⟨46, true, ((mkRat (350731) 1000000))⟩,
    ⟨69, true, ((mkRat (95879) 500000))⟩,
    ⟨459, true, ((mkRat (169331) 1000000))⟩,
    ⟨36, false, ((mkRat (135391) 250000))⟩,
    ⟨47, true, ((mkRat (759061) 1000000))⟩,
    ⟨79, true, ((mkRat (51761) 125000))⟩,
    ⟨458, true, ((mkRat (370589) 1000000))⟩,
    ⟨45, true, ((mkRat (217521) 1000000))⟩,
    ⟨49, true, ((mkRat (27917) 125000))⟩,
    ⟨58, true, ((mkRat (163367) 1000000))⟩,
    ⟨368, true, ((mkRat (204669) 1000000))⟩,
    ⟨379, true, ((mkRat (9471) 40000))⟩,
    ⟨356, true, ((mkRat (69931) 500000))⟩,
    ⟨456, true, ((mkRat (94241) 500000))⟩,
    ⟨68, true, ((mkRat (19821) 100000))⟩,
    ⟨679, true, ((mkRat (16191) 125000))⟩,
    ⟨36, true, ((mkRat (162931) 500000))⟩,
    ⟨36, false, ((mkRat (33831) 62500))⟩,
    ⟨38, true, ((mkRat (728741) 1000000))⟩,
    ⟨79, true, ((mkRat (207143) 500000))⟩,
    ⟨345, true, ((mkRat (13167) 31250))⟩,
    ⟨347, true, ((mkRat (16911) 40000))⟩,
    ⟨358, true, ((mkRat (437531) 1000000))⟩,
    ⟨467, true, ((mkRat (39441) 125000))⟩,
    ⟨45, false, ((mkRat (475071) 1000000))⟩,
    ⟨45, true, ((mkRat (217629) 1000000))⟩,
    ⟨46, false, ((mkRat (10673) 20000))⟩,
    ⟨49, false, ((mkRat (108723) 250000))⟩,
    ⟨569, true, ((mkRat (20813) 200000))⟩]
theorem bittt_node_rpmppmpppmpStage1Records_eq : bittt_node_rpmppmpppmpStage1Records = bittt_node_rpmppmpppmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmpStage1Area0_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area1_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area2_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area3_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area4_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area5_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area6_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area7_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area8_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area9_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area10_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area11_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area12_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area13_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area14_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area15_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area16_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area17_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area18_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area19_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area20_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area21_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area22_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area23_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area24_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area25_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area26_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area27_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area28_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area29_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area30_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area31_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area32_checked :
    bittt_node_rpmppmpppmpStage1.area.checkSlice .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records (384,7) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Area_checked :
    bittt_node_rpmppmpppmpStage1.area.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 7)] bittt_node_rpmppmpppmpStage1Records_eq (by decide +kernel) bittt_node_rpmppmpppmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage1Area0_checked, bittt_node_rpmppmpppmpStage1Area1_checked, bittt_node_rpmppmpppmpStage1Area2_checked, bittt_node_rpmppmpppmpStage1Area3_checked, bittt_node_rpmppmpppmpStage1Area4_checked, bittt_node_rpmppmpppmpStage1Area5_checked, bittt_node_rpmppmpppmpStage1Area6_checked, bittt_node_rpmppmpppmpStage1Area7_checked, bittt_node_rpmppmpppmpStage1Area8_checked, bittt_node_rpmppmpppmpStage1Area9_checked, bittt_node_rpmppmpppmpStage1Area10_checked, bittt_node_rpmppmpppmpStage1Area11_checked, bittt_node_rpmppmpppmpStage1Area12_checked, bittt_node_rpmppmpppmpStage1Area13_checked, bittt_node_rpmppmpppmpStage1Area14_checked, bittt_node_rpmppmpppmpStage1Area15_checked, bittt_node_rpmppmpppmpStage1Area16_checked, bittt_node_rpmppmpppmpStage1Area17_checked, bittt_node_rpmppmpppmpStage1Area18_checked, bittt_node_rpmppmpppmpStage1Area19_checked, bittt_node_rpmppmpppmpStage1Area20_checked, bittt_node_rpmppmpppmpStage1Area21_checked, bittt_node_rpmppmpppmpStage1Area22_checked, bittt_node_rpmppmpppmpStage1Area23_checked, bittt_node_rpmppmpppmpStage1Area24_checked, bittt_node_rpmppmpppmpStage1Area25_checked, bittt_node_rpmppmpppmpStage1Area26_checked, bittt_node_rpmppmpppmpStage1Area27_checked, bittt_node_rpmppmpppmpStage1Area28_checked, bittt_node_rpmppmpppmpStage1Area29_checked, bittt_node_rpmppmpppmpStage1Area30_checked, bittt_node_rpmppmpppmpStage1Area31_checked, bittt_node_rpmppmpppmpStage1Area32_checked]

theorem bittt_node_rpmppmpppmpStage1Factors0_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Factors1_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Factors2_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Factors3_checked :
    (listSlice bittt_node_rpmppmpppmpStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Factors_checked : bittt_node_rpmppmpppmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpStage1Factors0_checked, bittt_node_rpmppmpppmpStage1Factors1_checked, bittt_node_rpmppmpppmpStage1Factors2_checked, bittt_node_rpmppmpppmpStage1Factors3_checked]

def bittt_node_rpmppmpppmpStage1CutData1 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmpStage1CutBox1 : Box := [((mkRat (228131) 500000), (mkRat (228593) 250000)), ((mkRat (228131) 500000), (mkRat (893001) 1000000)), ((mkRat (104119) 1000000), (mkRat (49581) 125000)), ((mkRat (101709) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (568679) 1000000), (mkRat (110069) 125000)), ((mkRat (134061) 250000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (340981) 1000000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1CutData1 = some bittt_node_rpmppmpppmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData2 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmpStage1CutBox2 : Box := [((mkRat (228131) 500000), (mkRat (228593) 250000)), ((mkRat (91343) 200000), (mkRat (893001) 1000000)), ((mkRat (104119) 1000000), (mkRat (49581) 125000)), ((mkRat (101709) 1000000), (mkRat (211883) 1000000)), ((mkRat (57237) 250000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (10099) 25000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (287381) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (170613) 500000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (172931) 200000))]
theorem bittt_node_rpmppmpppmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox1 bittt_node_rpmppmpppmpStage1CutData2 = some bittt_node_rpmppmpppmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData3 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmpStage1CutBox3 : Box := [((mkRat (228131) 500000), (mkRat (914097) 1000000)), ((mkRat (91343) 200000), (mkRat (893001) 1000000)), ((mkRat (104119) 1000000), (mkRat (49581) 125000)), ((mkRat (101709) 1000000), (mkRat (211883) 1000000)), ((mkRat (229497) 1000000), (mkRat (529843) 1000000)), ((mkRat (58417) 500000), (mkRat (8421) 40000)), ((mkRat (404711) 1000000), (mkRat (83833) 125000)), ((mkRat (71623) 200000), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (287381) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (170613) 500000), (mkRat (62729) 100000)), ((mkRat (729497) 1000000), (mkRat (864619) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox2 bittt_node_rpmppmpppmpStage1CutData3 = some bittt_node_rpmppmpppmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData4 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmpStage1CutBox4 : Box := [((mkRat (228131) 500000), (mkRat (914097) 1000000)), ((mkRat (91343) 200000), (mkRat (893001) 1000000)), ((mkRat (104119) 1000000), (mkRat (49581) 125000)), ((mkRat (101709) 1000000), (mkRat (211883) 1000000)), ((mkRat (114759) 500000), (mkRat (259839) 500000)), ((mkRat (58447) 500000), (mkRat (8421) 40000)), ((mkRat (404711) 1000000), (mkRat (83833) 125000)), ((mkRat (46) 125), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (287381) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (170613) 500000), (mkRat (62729) 100000)), ((mkRat (91191) 125000), (mkRat (864619) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox3 bittt_node_rpmppmpppmpStage1CutData4 = some bittt_node_rpmppmpppmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData5 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmpStage1CutBox5 : Box := [((mkRat (228131) 500000), (mkRat (914097) 1000000)), ((mkRat (91343) 200000), (mkRat (893001) 1000000)), ((mkRat (104119) 1000000), (mkRat (49581) 125000)), ((mkRat (101709) 1000000), (mkRat (52933) 250000)), ((mkRat (114759) 500000), (mkRat (63739) 125000)), ((mkRat (58447) 500000), (mkRat (105213) 500000)), ((mkRat (404711) 1000000), (mkRat (331543) 500000)), ((mkRat (46) 125), (mkRat (610883) 1000000)), ((mkRat (904701) 1000000), 1), ((mkRat (287381) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (170613) 500000), (mkRat (618091) 1000000)), ((mkRat (91191) 125000), (mkRat (864619) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox4 bittt_node_rpmppmpppmpStage1CutData5 = some bittt_node_rpmppmpppmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData6 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmpStage1CutBox6 : Box := [((mkRat (91343) 200000), (mkRat (914097) 1000000)), ((mkRat (91343) 200000), (mkRat (893001) 1000000)), ((mkRat (104143) 1000000), (mkRat (99157) 250000)), ((mkRat (101709) 1000000), (mkRat (52933) 250000)), ((mkRat (114759) 500000), (mkRat (63739) 125000)), ((mkRat (58447) 500000), (mkRat (105213) 500000)), ((mkRat (404711) 1000000), (mkRat (331543) 500000)), ((mkRat (46) 125), (mkRat (608453) 1000000)), ((mkRat (45243) 50000), 1), ((mkRat (287381) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (392287) 500000), 1), ((mkRat (170613) 500000), (mkRat (618091) 1000000)), ((mkRat (91191) 125000), (mkRat (864619) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox5 bittt_node_rpmppmpppmpStage1CutData6 = some bittt_node_rpmppmpppmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData7 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmpStage1CutBox7 : Box := [((mkRat (91343) 200000), (mkRat (914097) 1000000)), ((mkRat (458539) 1000000), (mkRat (446489) 500000)), ((mkRat (104143) 1000000), (mkRat (99157) 250000)), ((mkRat (101739) 1000000), (mkRat (52933) 250000)), ((mkRat (114759) 500000), (mkRat (63739) 125000)), ((mkRat (58447) 500000), (mkRat (105213) 500000)), ((mkRat (404711) 1000000), (mkRat (331543) 500000)), ((mkRat (46) 125), (mkRat (608453) 1000000)), ((mkRat (45243) 50000), 1), ((mkRat (287401) 500000), (mkRat (440271) 500000)), ((mkRat (268183) 500000), (mkRat (440111) 500000)), ((mkRat (784599) 1000000), 1), ((mkRat (170613) 500000), (mkRat (618091) 1000000)), ((mkRat (91191) 125000), (mkRat (864619) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox6 bittt_node_rpmppmpppmpStage1CutData7 = some bittt_node_rpmppmpppmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData8 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmpStage1CutBox8 : Box := [((mkRat (91343) 200000), (mkRat (912067) 1000000)), ((mkRat (458539) 1000000), (mkRat (446489) 500000)), ((mkRat (104143) 1000000), (mkRat (99157) 250000)), ((mkRat (101739) 1000000), (mkRat (52933) 250000)), ((mkRat (115299) 500000), (mkRat (63739) 125000)), ((mkRat (58447) 500000), (mkRat (105213) 500000)), ((mkRat (404711) 1000000), (mkRat (331543) 500000)), ((mkRat (46) 125), (mkRat (608453) 1000000)), ((mkRat (45243) 50000), 1), ((mkRat (287401) 500000), (mkRat (440271) 500000)), ((mkRat (271597) 500000), (mkRat (440111) 500000)), ((mkRat (784599) 1000000), 1), ((mkRat (170647) 500000), (mkRat (618091) 1000000)), ((mkRat (91191) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox7 bittt_node_rpmppmpppmpStage1CutData8 = some bittt_node_rpmppmpppmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData9 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmpStage1CutBox9 : Box := [((mkRat (91343) 200000), (mkRat (912067) 1000000)), ((mkRat (458539) 1000000), (mkRat (446489) 500000)), ((mkRat (104143) 1000000), (mkRat (99157) 250000)), ((mkRat (101739) 1000000), (mkRat (52933) 250000)), ((mkRat (115299) 500000), (mkRat (63739) 125000)), ((mkRat (23403) 200000), (mkRat (105213) 500000)), ((mkRat (410767) 1000000), (mkRat (662479) 1000000)), ((mkRat (1152) 3125), (mkRat (608453) 1000000)), ((mkRat (45243) 50000), 1), ((mkRat (287401) 500000), (mkRat (440271) 500000)), ((mkRat (271597) 500000), (mkRat (440111) 500000)), ((mkRat (784599) 1000000), 1), ((mkRat (170647) 500000), (mkRat (618091) 1000000)), ((mkRat (729543) 1000000), (mkRat (864609) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox8 bittt_node_rpmppmpppmpStage1CutData9 = some bittt_node_rpmppmpppmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData10 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmpStage1CutBox10 : Box := [((mkRat (91343) 200000), (mkRat (912067) 1000000)), ((mkRat (458539) 1000000), (mkRat (446489) 500000)), ((mkRat (104143) 1000000), (mkRat (99157) 250000)), ((mkRat (101739) 1000000), (mkRat (105719) 500000)), ((mkRat (115299) 500000), (mkRat (254943) 500000)), ((mkRat (23403) 200000), (mkRat (10513) 50000)), ((mkRat (410767) 1000000), (mkRat (662479) 1000000)), ((mkRat (1152) 3125), (mkRat (608453) 1000000)), ((mkRat (452571) 500000), 1), ((mkRat (287401) 500000), (mkRat (440271) 500000)), ((mkRat (271597) 500000), (mkRat (440111) 500000)), ((mkRat (784599) 1000000), 1), ((mkRat (170647) 500000), (mkRat (308979) 500000)), ((mkRat (729543) 1000000), (mkRat (864609) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox9 bittt_node_rpmppmpppmpStage1CutData10 = some bittt_node_rpmppmpppmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData11 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmpStage1CutBox11 : Box := [((mkRat (458539) 1000000), (mkRat (912067) 1000000)), ((mkRat (458539) 1000000), (mkRat (446489) 500000)), ((mkRat (104143) 1000000), (mkRat (6197) 15625)), ((mkRat (50983) 500000), (mkRat (105719) 500000)), ((mkRat (115299) 500000), (mkRat (254943) 500000)), ((mkRat (23403) 200000), (mkRat (10513) 50000)), ((mkRat (410767) 1000000), (mkRat (662479) 1000000)), ((mkRat (1152) 3125), (mkRat (303819) 500000)), ((mkRat (452571) 500000), 1), ((mkRat (287401) 500000), (mkRat (440271) 500000)), ((mkRat (271597) 500000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (170647) 500000), (mkRat (308979) 500000)), ((mkRat (729543) 1000000), (mkRat (864609) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox10 bittt_node_rpmppmpppmpStage1CutData11 = some bittt_node_rpmppmpppmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData12 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppmpStage1CutBox12 : Box := [((mkRat (458539) 1000000), (mkRat (912067) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (6197) 15625)), ((mkRat (50983) 500000), (mkRat (105719) 500000)), ((mkRat (115299) 500000), (mkRat (254943) 500000)), ((mkRat (23403) 200000), (mkRat (10513) 50000)), ((mkRat (410767) 1000000), (mkRat (662479) 1000000)), ((mkRat (1152) 3125), (mkRat (303819) 500000)), ((mkRat (452571) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (170647) 500000), (mkRat (308979) 500000)), ((mkRat (729543) 1000000), (mkRat (864609) 1000000))]
theorem bittt_node_rpmppmpppmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox11 bittt_node_rpmppmpppmpStage1CutData12 = some bittt_node_rpmppmpppmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData13 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppmpStage1CutBox13 : Box := [((mkRat (458539) 1000000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (6197) 15625)), ((mkRat (50983) 500000), (mkRat (105719) 500000)), ((mkRat (116077) 500000), (mkRat (254943) 500000)), ((mkRat (23403) 200000), (mkRat (10513) 50000)), ((mkRat (412427) 1000000), (mkRat (662479) 1000000)), ((mkRat (1152) 3125), (mkRat (303819) 500000)), ((mkRat (452571) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (308979) 500000)), ((mkRat (729543) 1000000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox12 bittt_node_rpmppmpppmpStage1CutData13 = some bittt_node_rpmppmpppmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData14 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpppmpStage1CutBox14 : Box := [((mkRat (458539) 1000000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (6197) 15625)), ((mkRat (50983) 500000), (mkRat (105719) 500000)), ((mkRat (116077) 500000), (mkRat (254943) 500000)), ((mkRat (117177) 1000000), (mkRat (10513) 50000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (303819) 500000)), ((mkRat (452571) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox13 bittt_node_rpmppmpppmpStage1CutData14 = some bittt_node_rpmppmpppmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData15 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpppmpStage1CutBox15 : Box := [((mkRat (458539) 1000000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (6197) 15625)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox14 bittt_node_rpmppmpppmpStage1CutData15 = some bittt_node_rpmppmpppmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpppmpStage1CutData16 : List Cut := (bittt_node_rpmppmpppmpStage1.coordinate.updates.drop 75).take 2
def bittt_node_rpmppmpppmpStage1CutBox16 : Box := [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1CutBox15 bittt_node_rpmppmpppmpStage1CutData16 = some bittt_node_rpmppmpppmpStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rpmppmpppmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1.coordinate.updates = some bittt_node_rpmppmpppmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmpStage1CutData1 ++ (bittt_node_rpmppmpppmpStage1CutData2 ++ (bittt_node_rpmppmpppmpStage1CutData3 ++ (bittt_node_rpmppmpppmpStage1CutData4 ++ (bittt_node_rpmppmpppmpStage1CutData5 ++ (bittt_node_rpmppmpppmpStage1CutData6 ++ (bittt_node_rpmppmpppmpStage1CutData7 ++ (bittt_node_rpmppmpppmpStage1CutData8 ++ (bittt_node_rpmppmpppmpStage1CutData9 ++ (bittt_node_rpmppmpppmpStage1CutData10 ++ (bittt_node_rpmppmpppmpStage1CutData11 ++ (bittt_node_rpmppmpppmpStage1CutData12 ++ (bittt_node_rpmppmpppmpStage1CutData13 ++ (bittt_node_rpmppmpppmpStage1CutData14 ++ (bittt_node_rpmppmpppmpStage1CutData15 ++ (bittt_node_rpmppmpppmpStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmpStage1CutBox16 = bittt_node_rpmppmpppmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1Input updates = some bittt_node_rpmppmpppmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpppmpStage1Cut15_checked (bittt_node_rpmppmpppmpStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rpmppmpppmpStage1Coordinate_checked :
    bittt_node_rpmppmpppmpStage1.coordinate.check .bittt bittt_node_rpmppmpppmpStage1Input bittt_node_rpmppmpppmpStage1Facts6 bittt_node_rpmppmpppmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmpStage1Factors_checked bittt_node_rpmppmpppmpStage1Cuts_checked

theorem bittt_node_rpmppmpppmpStage1_checked : bittt_node_rpmppmpppmpStage1.check .bittt bittt_node_rpmppmpppmpStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmpStage1Signs_checked bittt_node_rpmppmpppmpStage1Area_checked (bittt_node_rpmppmpppmpStage1Records_eq ▸ bittt_node_rpmppmpppmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
