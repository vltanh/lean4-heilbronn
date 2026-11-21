module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmLHH of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-26322504421) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-25102449583) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-880474488641) 2000000000000)),
    .box (0, 4, 6) false ((mkRat (-36085677779) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-3044079313) 12500000000)),
    .box (0, 6, 8) true ((mkRat (-16507085007) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-68768367967) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-11788244703) 125000000000)),
    .box (1, 3, 9) true ((mkRat (5183379881) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-3563339419) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-41792564053) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-173603223751) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-17564145031) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-71027168589) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-534255931481) 2000000000000)),
    .box (1, 6, 9) true ((mkRat (25499017149) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-7324702157) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-36345590691) 200000000000)),
    .box (2, 4, 9) false ((mkRat (5257735027) 100000000000)),
    .box (2, 5, 6) false ((mkRat (5571560007) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-33096136167) 100000000000)),
    .box (2, 5, 8) false ((mkRat (-840389726463) 2000000000000)),
    .box (2, 5, 9) false ((mkRat (-20042008133) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-126502752237) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-1620108759) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-378185989929) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-975851735443) 2000000000000)),
    .box (3, 5, 9) false ((mkRat (-14043496633) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-44195682227) 500000000000)),
    .box (3, 6, 9) false ((mkRat (20981234763) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-39770872257) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-6909427011) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-66738985089) 500000000000)),
    .box (6, 7, 9) true ((mkRat (10222795797) 400000000000)),
    .box (6, 8, 9) true ((mkRat (12354218211) 200000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (337930576867) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (484730199) 1000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (1279841) 2000000))),
    (.floor (0, 2, 6) true, ((mkRat (328057804007) 2000000000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 2, 9) true, ((mkRat (73220983451) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (94642251739) 100000000000))),
    (.floor (0, 3, 6) true, ((mkRat (25102449583) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (20891) 50000))),
    (.floor (0, 3, 9) true, ((mkRat (880474488641) 2000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (8145574999) 50000000000))),
    (.floor (1, 3, 4) true, ((mkRat (180773829851) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (1014693892589) 2000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 5) true, ((mkRat (1785520521) 15625000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (1488861709) 10000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (92010848939) 125000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111343) 125000))),
    (.cap (0, 2, 3) true .box, ((mkRat (170007238171) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (826373) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988250590783) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (78282747931) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (1842792357737) 2000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (172756244231) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (731122692219) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (58127849967) 100000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (1128956595401) 2000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (21826979041) 25000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (278763621307) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (339417889591) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (137450847141) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (382390213567) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (115924866237) 200000000000))),
    (.cap (5, 6, 8) true .box, ((mkRat (251228449563) 500000000000)))], #[⟨.relation (.fan (3, 5, 8) 6), [64, 39, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (392781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 8, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (40239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 15, 12, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (110927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 10, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (119191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 20, 12, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (72919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [70, 69, 39, 9, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (42153) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [40, 21, 39, 22, 61], ⟨areaIndex (3, 6, 8), true, ((mkRat (100197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [40, 21, 39, 22, 67], ⟨areaIndex (1, 3, 5), true, ((mkRat (142223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 6, 8⟩), [28, 44, 35, 39, 64], ⟨areaIndex (2, 5, 6), true, ((mkRat (394) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 8, 9⟩), [28, 46, 35, 41, 64], ⟨areaIndex (2, 5, 9), true, ((mkRat (133537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 4⟩), [34, 3, 24, 7, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (45923) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 37, 77, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (16223) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 46, 66], ⟨areaIndex (2, 8, 9), true, ((mkRat (72833) 500000))⟩⟩,
    ⟨.relation (.six 0 1 3 5 6 8), [39, 3, 44, 0, 73, 2, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (84123) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [74, 77, 40, 1, 22, 13, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (15327) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [74, 17, 39, 3, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (144443) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 7 9), [26, 18, 45, 3, 27, 14, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (141149) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 5), [20, 35, 23, 31, 74, 34, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (48207) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [17, 38, 47, 9, 18, 70, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (90977) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [44, 38, 47, 84, 46, 70, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (106071) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [19, 73, 34, 21, 24, 29, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (121223) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 8), [19, 44, 34, 82, 24, 75, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (36061) 200000))⟩⟩,
    ⟨.relation (.six 5 9 1 2 4 8), [19, 46, 34, 83, 24, 76, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (157999) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 87, 18, 72, 78, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (165737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [34, 5, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (507547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 9, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (14317) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [89, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (343999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 85, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (183977) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (330443) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 90, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (388521) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 86], ⟨areaIndex (3, 5, 9), true, ((mkRat (292071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [50, 95, 69, 2, 9, 20], ⟨areaIndex (3, 4, 5), true, ((mkRat (198061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 95, 69, 2, 91, 24, 96], ⟨areaIndex (4, 5, 8), true, ((mkRat (6941) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 95, 69, 2, 93, 25, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (93057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 72, 80, 9, 20], ⟨areaIndex (3, 4, 6), true, ((mkRat (16629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [52, 36, 94, 6, 11, 30, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (25911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 94, 6, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (319479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [52, 79, 18, 8, 4, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (644821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 79, 18, 8, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (18899) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [54, 102, 16, 72, 15, 97, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (116649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 100, 15, 13, 9, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (224719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 100, 15, 13, 50, 20, 71], ⟨areaIndex (1, 3, 5), false, ((mkRat (110693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [58, 100, 15, 13, 53, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (657147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 0, 4, false⟩, [108, 39, 82, 21, 1, 53, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (669537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 8, false⟩, [108, 39, 82, 21, 22, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (40373) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [109, 88, 39, 101, 4, 5, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (184157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 88, 39, 101, 9, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (17943) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 8, false⟩, [109, 88, 39, 101, 64, 99], ⟨areaIndex (5, 6, 8), false, ((mkRat (115609) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 103, 111, 39, 9, 13, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (249959) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 5, false⟩, [64, 103, 111, 39, 95, 81], ⟨areaIndex (1, 5, 6), true, ((mkRat (8393) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 5, false⟩, [64, 103, 111, 39, 98, 99], ⟨areaIndex (4, 5, 6), true, ((mkRat (199237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 105, 90, 97, 20, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (20769) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [114, 47, 105, 106, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (158573) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 21, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (17693) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [101, 39, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (425269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 85, 115, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (54547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 113, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (33807) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [123, 107, 39, 9, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (180181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 118, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (45989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 119, 91, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (21937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [119, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (23987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 127, 114], ⟨areaIndex (2, 8, 9), true, ((mkRat (31773) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [120, 91, 40, 1, 22, 13, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (294789) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [120, 94, 39, 3, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (24953) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [121, 94, 39, 91, 123, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (117353) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 5), [125, 35, 23, 31, 120, 34, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (221681) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [94, 38, 47, 9, 18, 123, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (98081) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [103, 38, 47, 132, 127, 123, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (122107) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 123, 18, 124, 126, 110], ⟨areaIndex (3, 8, 9), true, ((mkRat (197471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [130, 2, 122], ⟨areaIndex (0, 1, 6), true, ((mkRat (200859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 9, 104], ⟨areaIndex (0, 4, 9), true, ((mkRat (394601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 124, 133], ⟨areaIndex (0, 3, 9), true, ((mkRat (469343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 133, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (191081) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 130], ⟨areaIndex (1, 3, 5), true, ((mkRat (48203) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [123, 39, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (231467) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 135, 126], ⟨areaIndex (3, 4, 8), true, ((mkRat (465967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (308107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 140, 107, 2, 91, 24, 142], ⟨areaIndex (4, 5, 8), true, ((mkRat (311407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 140, 107, 2, 137, 118, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (113153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 124, 136, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (333177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 124, 136, 9, 125], ⟨areaIndex (3, 4, 6), true, ((mkRat (17003) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 124, 136, 137, 118, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (126683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 139, 112, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (331411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 128, 18, 8, 91, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (7027) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 128, 18, 8, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (95981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 145, 15, 13, 9, 138], ⟨areaIndex (0, 3, 5), true, ((mkRat (226511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 131, 39, 147, 9, 152], ⟨areaIndex (0, 3, 6), true, ((mkRat (22603) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 131, 39, 147, 142, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (52399) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 131, 39, 147, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (113543) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 8, false⟩, [109, 131, 39, 147, 64, 144], ⟨areaIndex (5, 6, 8), false, ((mkRat (18167) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 149, 154, 39, 4, 68, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (184707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 149, 154, 39, 9, 13, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (513233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 5, false⟩, [64, 149, 154, 39, 140, 129], ⟨areaIndex (1, 5, 6), true, ((mkRat (101477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 5, false⟩, [64, 149, 154, 39, 141, 144], ⟨areaIndex (4, 5, 6), true, ((mkRat (59619) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 151, 135, 143, 125, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (20883) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [155, 47, 150, 148, 5, 157, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (93231) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [156, 47, 151, 134, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (161761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [154, 153, 139], ⟨areaIndex (0, 3, 8), true, ((mkRat (386291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 153, 133], ⟨areaIndex (0, 3, 9), true, ((mkRat (234993) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (206153) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 21, 159], ⟨areaIndex (1, 3, 5), true, ((mkRat (194477) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [147, 39, 160], ⟨areaIndex (3, 4, 5), true, ((mkRat (187) 400))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 135, 150], ⟨areaIndex (3, 4, 8), true, ((mkRat (233073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 162, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (162047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 15, 165, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (113307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 133, 158, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (113497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [125, 153, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (34039) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [173, 171, 39, 9, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (180891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 161, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (36977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 163, 91, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (88727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [163, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (96307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 177, 156], ⟨areaIndex (2, 8, 9), true, ((mkRat (40457) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [167, 139, 39, 3, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (54909) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [168, 139, 39, 91, 173, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (258873) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [169, 2, 91, 167, 164, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (31633) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 5), [175, 35, 23, 31, 167, 34, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (117999) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [139, 38, 47, 9, 18, 173, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (19821) 100000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [149, 38, 47, 182, 177, 173, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (127797) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 173, 18, 174, 176, 146], ⟨areaIndex (3, 8, 9), true, ((mkRat (99631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [179, 2, 172], ⟨areaIndex (0, 1, 6), true, ((mkRat (426133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [181, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (50233) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 174, 183], ⟨areaIndex (0, 3, 9), true, ((mkRat (472101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 183, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (38421) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 179], ⟨areaIndex (1, 3, 5), true, ((mkRat (101409) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 185, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (117429) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 184], ⟨areaIndex (3, 5, 9), true, ((mkRat (313797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 190, 171, 2, 91, 24, 191], ⟨areaIndex (4, 5, 8), true, ((mkRat (40139) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 190, 171, 2, 166, 161, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (7541) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 174, 186, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (166373) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 174, 186, 9, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (136359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 174, 186, 166, 161, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (25731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 189, 157, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (333131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 178, 18, 162, 91, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (35499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 178, 18, 162, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (48157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 194, 15, 13, 9, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (28369) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 180, 39, 196, 9, 201], ⟨areaIndex (0, 3, 6), true, ((mkRat (181031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 180, 39, 196, 191, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (2631) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 180, 39, 196, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (567661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 8, false⟩, [109, 180, 39, 196, 64, 193], ⟨areaIndex (5, 6, 8), false, ((mkRat (452411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 198, 203, 39, 4, 170, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (92543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 198, 203, 39, 9, 13, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (515153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 200, 185, 192, 175, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (104571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [204, 47, 199, 197, 5, 206, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (187471) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [205, 47, 200, 184, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (162461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [203, 202, 189], ⟨areaIndex (0, 3, 8), true, ((mkRat (775721) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 202, 183], ⟨areaIndex (0, 3, 9), true, ((mkRat (472241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [194, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (26707) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [196, 39, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (61029) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 185, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (469757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 209, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (16237) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 15, 212, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (9079) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 183, 207, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (28533) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [175, 202, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (34097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [219, 217, 39, 9, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (90523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 208, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (185139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 210, 91, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (44471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [210, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (48193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 181, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (325371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 223, 205], ⟨areaIndex (2, 8, 9), true, ((mkRat (6499) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [190, 189, 39, 187, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (229233) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [214, 189, 39, 91, 219, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (268581) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [215, 2, 91, 190, 211, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (325533) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [189, 38, 47, 9, 18, 219, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (99259) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [198, 38, 47, 214, 223, 219, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (5211) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 219, 18, 220, 222, 195], ⟨areaIndex (3, 8, 9), true, ((mkRat (199711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [226, 2, 218], ⟨areaIndex (0, 1, 6), true, ((mkRat (87273) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [228, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (511533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 220, 229], ⟨areaIndex (0, 3, 9), true, ((mkRat (118141) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [224, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (511371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 229, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (192259) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 226], ⟨areaIndex (1, 3, 5), true, ((mkRat (415233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 231, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (94119) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 230], ⟨areaIndex (3, 5, 9), true, ((mkRat (12651) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 237, 217, 2, 235, 24, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (327453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 237, 217, 2, 213, 208, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (15737) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 220, 232, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (83163) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 220, 232, 9, 221], ⟨areaIndex (3, 4, 6), true, ((mkRat (136443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 220, 232, 213, 208, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (8141) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 236, 206, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (333389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 225, 18, 209, 235, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (44661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 225, 18, 209, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (96387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 241, 15, 13, 9, 234], ⟨areaIndex (0, 3, 5), true, ((mkRat (113513) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 227, 39, 243, 9, 248], ⟨areaIndex (0, 3, 6), true, ((mkRat (7243) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 227, 39, 243, 238, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (210693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 227, 39, 243, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (567647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 8, false⟩, [109, 227, 39, 243, 64, 240], ⟨areaIndex (5, 6, 8), false, ((mkRat (56427) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 245, 250, 39, 4, 216, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (92597) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 245, 250, 39, 9, 13, 235], ⟨areaIndex (0, 4, 6), true, ((mkRat (103181) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 247, 231, 239, 221, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (26153) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [251, 47, 246, 244, 5, 253, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (376447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [252, 47, 247, 230, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (81417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [237, 248, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (735259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [250, 249, 236], ⟨areaIndex (0, 3, 8), true, ((mkRat (388143) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 249, 229], ⟨areaIndex (0, 3, 9), true, ((mkRat (472593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [240, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (513453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [241, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (13681) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [243, 39, 227], ⟨areaIndex (3, 4, 5), true, ((mkRat (62253) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 231, 246], ⟨areaIndex (3, 4, 8), true, ((mkRat (94271) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 256, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (16261) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 15, 260, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (227031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 229, 254, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (57151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [221, 249, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (136449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 258, 221, 260, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (157727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [268, 266, 39, 9, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (90539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 255, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (37041) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 257, 261, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (44819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [257, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (24107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 228, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (166343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 273, 252], ⟨areaIndex (2, 8, 9), true, ((mkRat (81421) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [237, 236, 39, 233, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (234303) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [263, 236, 39, 261, 268, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (34179) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [264, 2, 261, 237, 259, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (333147) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [236, 38, 47, 9, 18, 268, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (24821) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [245, 38, 47, 263, 273, 268, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (32913) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 268, 18, 270, 272, 242], ⟨areaIndex (3, 8, 9), true, ((mkRat (50041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [276, 2, 267], ⟨areaIndex (0, 1, 6), true, ((mkRat (88321) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [278, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (519147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 270, 279], ⟨areaIndex (0, 3, 9), true, ((mkRat (236323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [274, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (259343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 279, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (48071) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 276], ⟨areaIndex (1, 3, 5), true, ((mkRat (420303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 281, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (11811) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 280], ⟨areaIndex (3, 5, 9), true, ((mkRat (79413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 287, 266, 2, 285, 24, 288], ⟨areaIndex (4, 5, 8), true, ((mkRat (166739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 287, 266, 2, 262, 255, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (258651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 270, 282, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (133053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 270, 282, 9, 271], ⟨areaIndex (3, 4, 6), true, ((mkRat (136463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 270, 282, 262, 255, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (131359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 286, 253, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (333431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 275, 18, 256, 285, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (180313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 291, 15, 13, 9, 284], ⟨areaIndex (0, 3, 5), true, ((mkRat (227039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 291, 15, 13, 50, 271, 269], ⟨areaIndex (1, 3, 5), false, ((mkRat (275427) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 5, 8, false⟩, [298, 39, 276, 21, 278, 64], ⟨areaIndex (5, 6, 8), false, ((mkRat (225151) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 277, 39, 293, 9, 297], ⟨areaIndex (0, 3, 6), true, ((mkRat (36217) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 277, 39, 293, 288, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (8439) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 277, 39, 293, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (141911) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 295, 301, 39, 4, 265, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (92643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 295, 301, 39, 9, 13, 285], ⟨areaIndex (0, 4, 6), true, ((mkRat (258421) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 273, 281, 289, 271, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (837) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [302, 47, 296, 294, 5, 303, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (377493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [299, 47, 273, 280, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (32649) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [287, 297, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (370171) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [301, 300, 286], ⟨areaIndex (0, 3, 8), true, ((mkRat (194157) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 300, 279], ⟨areaIndex (0, 3, 9), true, ((mkRat (472653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [290, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (259739) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [291, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (444651) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [293, 39, 277], ⟨areaIndex (3, 4, 5), true, ((mkRat (100579) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 281, 296], ⟨areaIndex (3, 4, 8), true, ((mkRat (473477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 306, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (81389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 15, 310, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (1419) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 279, 304, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (114459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [271, 300, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (8529) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 308, 271, 310, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (19781) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 305, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (92613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 307, 311, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (90361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [307, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (48237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 278, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (338739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 322, 299], ⟨areaIndex (2, 8, 9), true, ((mkRat (32651) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [287, 286, 39, 283, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (23721) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [313, 286, 39, 311, 318, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (138051) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [314, 2, 311, 287, 309, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (13543) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [286, 38, 47, 9, 18, 318, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (198577) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [295, 38, 47, 313, 322, 318, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (16541) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 318, 18, 300, 321, 292], ⟨areaIndex (3, 8, 9), true, ((mkRat (200573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [325, 2, 317], ⟨areaIndex (0, 1, 6), true, ((mkRat (444669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [327, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (20983) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 300, 328], ⟨areaIndex (0, 3, 9), true, ((mkRat (236331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [323, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (524739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 328, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (384577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 325], ⟨areaIndex (1, 3, 5), true, ((mkRat (42321) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 330, 321], ⟨areaIndex (3, 4, 8), true, ((mkRat (94859) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 329], ⟨areaIndex (3, 5, 9), true, ((mkRat (39791) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 336, 316, 2, 312, 305, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (263039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 300, 331, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (83157) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 300, 331, 9, 320], ⟨areaIndex (3, 4, 6), true, ((mkRat (136469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 300, 331, 312, 305, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (66039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 335, 303, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (333439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 324, 18, 306, 334, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (22721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 324, 18, 306, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (3859) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 339, 15, 13, 9, 333], ⟨areaIndex (0, 3, 5), true, ((mkRat (113521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 339, 15, 13, 50, 320, 319], ⟨areaIndex (1, 3, 5), false, ((mkRat (550767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 5, 8, false⟩, [347, 39, 325, 21, 327, 64], ⟨areaIndex (5, 6, 8), false, ((mkRat (56167) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 326, 39, 341, 9, 346], ⟨areaIndex (0, 3, 6), true, ((mkRat (5659) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 326, 39, 341, 337, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (52811) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 326, 39, 341, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (567643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 343, 350, 39, 4, 315, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (185357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 343, 350, 39, 9, 13, 334], ⟨areaIndex (0, 4, 6), true, ((mkRat (517587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 345, 330, 338, 320, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (52317) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [351, 47, 344, 342, 5, 352, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (18909) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [348, 47, 345, 329, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (81803) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [336, 346, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (185813) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [350, 349, 335], ⟨areaIndex (0, 3, 8), true, ((mkRat (776909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 349, 328], ⟨areaIndex (0, 3, 9), true, ((mkRat (94533) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [339, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (449039) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [341, 39, 326], ⟨areaIndex (3, 4, 5), true, ((mkRat (505571) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 330, 344], ⟨areaIndex (3, 4, 8), true, ((mkRat (475341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 355, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (20361) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 328, 353, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (5729) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 357, 320, 359, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (79267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 354, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (185241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 356, 334, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (181991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [356, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (48257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 327, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (343053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 368, 348], ⟨areaIndex (2, 8, 9), true, ((mkRat (81807) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [336, 335, 39, 332, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (9559) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [361, 335, 39, 334, 341, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (69439) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [362, 2, 334, 336, 358, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (171279) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [335, 38, 47, 9, 18, 341, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (198579) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [343, 38, 47, 361, 368, 341, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (1327) 10000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 341, 18, 349, 367, 340], ⟨areaIndex (3, 8, 9), true, ((mkRat (200923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [371, 2, 364], ⟨areaIndex (0, 1, 6), true, ((mkRat (89311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [373, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (264279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 349, 374], ⟨areaIndex (0, 3, 9), true, ((mkRat (472667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [369, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (529053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 374, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (384579) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 371], ⟨areaIndex (1, 3, 5), true, ((mkRat (16999) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 376, 367], ⟨areaIndex (3, 4, 8), true, ((mkRat (237957) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 375], ⟨areaIndex (3, 5, 9), true, ((mkRat (3187) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 382, 346, 2, 360, 354, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (33229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 349, 377, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (665253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 349, 377, 9, 366], ⟨areaIndex (3, 4, 6), true, ((mkRat (17059) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 349, 377, 360, 354, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (66269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 381, 352, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (333441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 370, 18, 355, 380, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (3657) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 370, 18, 355, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (19303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [58, 385, 15, 13, 9, 379], ⟨areaIndex (0, 3, 5), true, ((mkRat (227043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 385, 15, 13, 50, 366, 365], ⟨areaIndex (1, 3, 5), false, ((mkRat (550719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 5, 8, false⟩, [393, 39, 371, 21, 373, 64], ⟨areaIndex (5, 6, 8), false, ((mkRat (112159) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 372, 39, 387, 9, 392], ⟨areaIndex (0, 3, 6), true, ((mkRat (181089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 372, 39, 387, 383, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (211477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 372, 39, 387, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (283821) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 389, 396, 39, 4, 363, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (185409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 389, 396, 39, 9, 13, 380], ⟨areaIndex (0, 4, 6), true, ((mkRat (259057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 391, 376, 384, 366, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (327) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [397, 47, 390, 388, 5, 398, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (5916) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [394, 47, 391, 375, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (163869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [382, 392, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (372509) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [396, 395, 381], ⟨areaIndex (0, 3, 8), true, ((mkRat (155429) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 395, 374], ⟨areaIndex (0, 3, 9), true, ((mkRat (118167) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [385, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (56479) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [387, 39, 372], ⟨areaIndex (3, 4, 5), true, ((mkRat (126807) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 376, 390], ⟨areaIndex (3, 4, 8), true, ((mkRat (476773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 401, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (162959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 374, 399, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (22933) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 403, 366, 405, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (39677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 400, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (185251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 402, 380, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (183013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [402, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (3017) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 373, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (346219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 414, 394], ⟨areaIndex (2, 8, 9), true, ((mkRat (1311) 8000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [382, 381, 39, 378, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (48023) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [407, 381, 39, 380, 387, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (69721) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [408, 2, 380, 382, 404, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (86377) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [381, 38, 47, 9, 18, 387, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (9929) 50000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [389, 38, 47, 407, 414, 387, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (132931) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 387, 18, 395, 413, 386], ⟨areaIndex (3, 8, 9), true, ((mkRat (100601) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [417, 2, 410], ⟨areaIndex (0, 1, 6), true, ((mkRat (22389) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [419, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (132877) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [415, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (532219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 420, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (19229) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 417], ⟨areaIndex (1, 3, 5), true, ((mkRat (85223) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 422, 413], ⟨areaIndex (3, 4, 8), true, ((mkRat (95443) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 421], ⟨areaIndex (3, 5, 9), true, ((mkRat (318931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 427, 392, 2, 406, 400, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (2141) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 395, 423, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (166313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 395, 423, 9, 412], ⟨areaIndex (3, 4, 6), true, ((mkRat (68237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 395, 423, 406, 400, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (132831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 5, 8, true⟩, [52, 36, 426, 398, 14, 35], ⟨areaIndex (5, 6, 8), true, ((mkRat (166721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 416, 18, 401, 425, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (36729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 5, 8, true⟩, [52, 416, 18, 401, 14, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (19309) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 430, 15, 13, 50, 412, 411], ⟨areaIndex (1, 3, 5), false, ((mkRat (55069) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 5, 8, false⟩, [437, 39, 417, 21, 419, 64], ⟨areaIndex (5, 6, 8), false, ((mkRat (448121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 418, 39, 432, 9, 392], ⟨areaIndex (0, 3, 6), true, ((mkRat (18109) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 418, 39, 432, 428, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (211663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 434, 440, 39, 4, 409, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (37089) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 434, 440, 39, 9, 13, 425], ⟨areaIndex (0, 4, 6), true, ((mkRat (1037) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 436, 422, 429, 412, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (20929) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [397, 47, 435, 433, 5, 441, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (94727) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [438, 47, 436, 421, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (5127) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [427, 392, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (373079) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [440, 439, 426], ⟨areaIndex (0, 3, 8), true, ((mkRat (777333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 439, 420], ⟨areaIndex (0, 3, 9), true, ((mkRat (47267) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [430, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (3629) 8000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [432, 39, 418], ⟨areaIndex (3, 4, 5), true, ((mkRat (254179) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 422, 435], ⟨areaIndex (3, 4, 8), true, ((mkRat (477847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 444, 13, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (40751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 420, 442, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (114727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [412, 439, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (5459) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 446, 412, 448, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (158821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 443, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (185259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 445, 425, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (91883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [445, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (48283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 419, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (87141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 458, 438], ⟨areaIndex (2, 8, 9), true, ((mkRat (41017) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [427, 426, 39, 424, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (240889) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [450, 426, 39, 425, 454, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (69919) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [451, 2, 425, 427, 447, 23, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (173801) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [434, 38, 47, 450, 458, 454, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (133089) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 454, 18, 439, 457, 431], ⟨areaIndex (3, 8, 9), true, ((mkRat (3147) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [461, 2, 453], ⟨areaIndex (0, 1, 6), true, ((mkRat (56077) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [463, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (266801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [459, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (133641) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 461], ⟨areaIndex (1, 3, 5), true, ((mkRat (426889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 465, 457], ⟨areaIndex (3, 4, 8), true, ((mkRat (239087) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 42, 464], ⟨areaIndex (3, 5, 9), true, ((mkRat (319089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 469, 392, 2, 449, 443, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (268797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [50, 21, 439, 466, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (2661) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 439, 466, 9, 456], ⟨areaIndex (3, 4, 6), true, ((mkRat (34119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 21, 439, 466, 449, 443, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (133019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 460, 18, 444, 468, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (36847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [58, 472, 15, 13, 50, 456, 455], ⟨areaIndex (1, 3, 5), false, ((mkRat (55067) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 5, 8, false⟩, [477, 39, 461, 21, 463, 64], ⟨areaIndex (5, 6, 8), false, ((mkRat (111939) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 462, 39, 474, 470, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (211801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 462, 39, 474, 63, 65], ⟨areaIndex (4, 6, 8), false, ((mkRat (567641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 2, false⟩, [64, 434, 479, 39, 4, 452, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (18547) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 434, 479, 39, 9, 13, 468], ⟨areaIndex (0, 4, 6), true, ((mkRat (103757) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 458, 465, 471, 456, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (104649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [480, 47, 476, 475, 5, 481, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (94773) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 2, 8, false⟩, [478, 47, 458, 464, 35, 36], ⟨areaIndex (2, 8, 9), true, ((mkRat (82101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [469, 392, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (186733) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [472, 13, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (454797) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [29, 32, 474], ⟨areaIndex (2, 3, 4), true, ((mkRat (80619) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [474, 39, 462], ⟨areaIndex (3, 4, 5), true, ((mkRat (15911) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [13, 420, 482, 15, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (28693) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 483, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (92633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 18, 485, 468, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (184321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 9⟩), [485, 14, 35, 18, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (48291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [34, 463, 35, 24, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (350229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 6, 9⟩), [35, 47, 36, 493, 478], ⟨areaIndex (2, 8, 9), true, ((mkRat (32841) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [469, 426, 39, 467, 21, 14, 55], ⟨areaIndex (1, 5, 6), true, ((mkRat (241423) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [489, 426, 39, 468, 474, 14, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (70061) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 487, 469, 448, 23, 53], ⟨areaIndex (1, 5, 9), true, ((mkRat (31211) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 47, 474, 18, 439, 492, 473], ⟨areaIndex (3, 8, 9), true, ((mkRat (5039) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [496, 2, 490], ⟨areaIndex (0, 1, 6), true, ((mkRat (89839) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [498, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (54461) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [494, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (536229) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 21, 496], ⟨areaIndex (1, 3, 5), true, ((mkRat (427423) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 499, 492], ⟨areaIndex (3, 4, 8), true, ((mkRat (478881) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [48, 45, 493], ⟨areaIndex (5, 7, 8), true, ((mkRat (141291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, true⟩, [50, 503, 392, 2, 49, 51], ⟨areaIndex (0, 2, 5), false, ((mkRat (161887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 3, true⟩, [50, 503, 392, 2, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (370321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 439, 500, 9, 491], ⟨areaIndex (3, 4, 6), true, ((mkRat (68239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [52, 495, 18, 484, 502, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (92327) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [109, 497, 39, 508, 504, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (211903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 434, 510, 39, 9, 13, 502], ⟨areaIndex (0, 4, 6), true, ((mkRat (518987) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 486 (0, 1, 3) false, [((mkRat (-186733) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 488 (2, 3, 4) true, [((mkRat (169381) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 33 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 34 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 43 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 506 (0, 2, 5) true, [((mkRat (161887) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 505 (5, 7, 8) true, [((mkRat (-141291) 500000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 500 (0, 1, 6) false, [((mkRat (-89839) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 509 (4, 8, 9) false, [((mkRat (-92327) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 501 (0, 1, 9) false, [((mkRat (-54461) 125000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 39 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 18 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 32 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 36 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 507 (0, 3, 5) true, [((mkRat (370321) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 511 (0, 4, 6) false, [((mkRat (-518987) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 473 (0, 4, 6) false, [((mkRat (2661) 4000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 426 (0, 6, 8) true, [((mkRat (-19229) 50000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 503 (1, 3, 5) false, [((mkRat (-427423) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 35 (2, 5, 8) false, [((mkRat (-347) 500), []), (-1, [1, 5]), (1, [1, 11]), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 510 (3, 6, 8) false, [((mkRat (-211903) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 508 (3, 4, 6) true, [((mkRat (431761) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 15 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 40 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 0, true, ((mkRat (186733) 250000))⟩,
    ⟨2, 1, false, ((mkRat (82597) 100000))⟩,
    ⟨3, 3, false, ((mkRat (253049) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (217301) 250000))⟩,
    ⟨3, 9, true, ((mkRat (164519) 250000))⟩,
    ⟨4, 3, false, ((mkRat (23101) 125000))⟩,
    ⟨4, 10, true, ((mkRat (798403) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (923551) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (233267) 500000))⟩,
    ⟨7, 9, false, ((mkRat (806093) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (504291) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (380777) 500000))⟩,
    ⟨10, 12, true, ((mkRat (61141) 125000))⟩,
    ⟨11, 7, true, ((mkRat (128169) 500000))⟩,
    ⟨12, 12, true, ((mkRat (274887) 500000))⟩,
    ⟨12, 13, false, ((mkRat (686381) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (452297) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (520327) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (756869) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (6426) 15625))⟩,
    ⟨17, 6, true, ((mkRat (545749) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (748839) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (589241) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (95407) 250000))⟩,
    ⟨21, 1, true, ((mkRat (772803) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (30427) 200000))⟩,
    ⟨21, 11, true, ((mkRat (953479) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (741589) 1000000))⟩,
    ⟨23, 0, true, ((mkRat (772803) 1000000))⟩,
    ⟨24, 12, true, ((mkRat (282079) 500000))⟩,
    ⟨24, 13, true, ((mkRat (24729) 40000))⟩,
    ⟨25, 8, true, ((mkRat (466247) 500000))⟩,
    ⟨25, 10, false, ((mkRat (865909) 1000000))⟩,
    ⟨26, 2, true, ((mkRat (56297) 500000))⟩,
    ⟨2, 2, true, ((mkRat (142547) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (174597) 250000))⟩,
    ⟨4, 3, false, ((mkRat (171909) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (37989) 40000))⟩,
    ⟨5, 10, false, ((mkRat (214961) 250000))⟩,
    ⟨27, 0, false, ((mkRat (883323) 1000000))⟩,
    ⟨28, 3, true, ((mkRat (112099) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (434901) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (280113) 1000000))⟩,
    ⟨30, 4, true, ((mkRat (24239) 200000))⟩,
    ⟨31, 5, true, ((mkRat (261971) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (18331) 31250))⟩,
    ⟨13, 7, false, ((mkRat (24441) 62500))⟩,
    ⟨14, 6, true, ((mkRat (60743) 100000))⟩,
    ⟨18, 6, false, ((mkRat (732477) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (608223) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (373779) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (12321) 15625))⟩,
    ⟨21, 4, false, ((mkRat (18079) 125000))⟩,
    ⟨21, 11, true, ((mkRat (483373) 500000))⟩,
    ⟨32, 2, false, ((mkRat (100243) 500000))⟩,
    ⟨22, 6, false, ((mkRat (45649) 62500))⟩,
    ⟨23, 0, true, ((mkRat (12321) 15625))⟩,
    ⟨24, 12, true, ((mkRat (293937) 500000))⟩,
    ⟨24, 13, true, ((mkRat (127707) 200000))⟩,
    ⟨2, 1, false, ((mkRat (81931) 100000))⟩,
    ⟨2, 2, true, ((mkRat (82061) 500000))⟩,
    ⟨3, 9, true, ((mkRat (89169) 125000))⟩,
    ⟨4, 3, false, ((mkRat (41461) 250000))⟩,
    ⟨4, 10, true, ((mkRat (806099) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (48039) 50000))⟩,
    ⟨5, 10, false, ((mkRat (427567) 500000))⟩,
    ⟨27, 0, false, ((mkRat (175971) 200000))⟩,
    ⟨7, 9, false, ((mkRat (159271) 200000))⟩,
    ⟨28, 3, true, ((mkRat (118533) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (299967) 1000000))⟩,
    ⟨30, 4, true, ((mkRat (31013) 250000))⟩,
    ⟨31, 5, true, ((mkRat (268657) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (303861) 500000))⟩,
    ⟨12, 13, false, ((mkRat (169957) 250000))⟩,
    ⟨13, 6, false, ((mkRat (716677) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (23353) 62500))⟩,
    ⟨14, 6, true, ((mkRat (126239) 200000))⟩,
    ⟨20, 5, false, ((mkRat (73631) 200000))⟩,
    ⟨21, 1, true, ((mkRat (159289) 200000))⟩,
    ⟨21, 4, false, ((mkRat (138499) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (814627) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (48961) 50000))⟩,
    ⟨32, 2, false, ((mkRat (4891) 25000))⟩,
    ⟨23, 0, true, ((mkRat (159289) 200000))⟩,
    ⟨24, 3, false, ((mkRat (15563) 100000))⟩,
    ⟨24, 12, true, ((mkRat (121931) 200000))⟩,
    ⟨24, 13, true, ((mkRat (651217) 1000000))⟩,
    ⟨25, 8, true, ((mkRat (240431) 250000))⟩,
    ⟨25, 10, false, ((mkRat (852903) 1000000))⟩],
    [((mkRat (159289) 200000), (mkRat (175971) 200000)), ((mkRat (159289) 200000), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (4891) 25000)), ((mkRat (118533) 1000000), (mkRat (15563) 100000)), ((mkRat (31013) 250000), (mkRat (138499) 1000000)), ((mkRat (268657) 1000000), (mkRat (73631) 200000)), ((mkRat (126239) 200000), (mkRat (716677) 1000000)), ((mkRat (299967) 1000000), (mkRat (23353) 62500)), ((mkRat (240431) 250000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (814627) 1000000), (mkRat (852903) 1000000)), ((mkRat (48961) 50000), 1), ((mkRat (121931) 200000), (mkRat (1282017) 2000000)), ((mkRat (651217) 1000000), (mkRat (169957) 250000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmLHHEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-6039026391) 25000000000)),
    .box (0, 3, 6) true ((mkRat (-3993907793) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-26290504853) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-3581526011) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-12596334209) 25000000000)),
    .box (0, 6, 8) true ((mkRat (-74848316939) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-69816520049) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-340713896823) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-7539883833) 40000000000)),
    .box (1, 5, 6) true ((mkRat (-50393200007) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-400388474553) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-37157020213) 100000000000)),
    .box (1, 5, 9) true ((mkRat (-120497603589) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-347063180067) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-114947129461) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-144752032659) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-51607262371) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-10209232691) 25000000000)),
    .box (2, 4, 9) false ((mkRat (-695452183) 3125000000)),
    .box (2, 5, 6) false ((mkRat (-33741338853) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-102750091059) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-324579301847) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-44962243479) 125000000000))],
   .unsigned (2, 6, 9) ((mkRat (2230929033) 125000000000)) ((mkRat (148802556339) 2000000000000))⟩

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input : Box := [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (1396917) 2000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs.drop 32).take 6
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (484730199) 1000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (1279841) 2000000))⟩,
    ⟨26, true, ((mkRat (328057804007) 2000000000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨29, true, ((mkRat (73220983451) 200000000000))⟩,
    ⟨34, true, ((mkRat (94642251739) 100000000000))⟩,
    ⟨36, true, ((mkRat (25102449583) 250000000000))⟩,
    ⟨37, true, ((mkRat (20891) 50000))⟩,
    ⟨39, true, ((mkRat (880474488641) 2000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (8145574999) 50000000000))⟩,
    ⟨134, true, ((mkRat (180773829851) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (1014693892589) 2000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (1785520521) 15625000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (1488861709) 10000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (92010848939) 125000000000))⟩,
    ⟨13, false, ((mkRat (111343) 125000))⟩,
    ⟨23, false, ((mkRat (170007238171) 1000000000000))⟩,
    ⟨28, false, ((mkRat (826373) 1000000))⟩,
    ⟨34, false, ((mkRat (988250590783) 1000000000000))⟩,
    ⟨37, false, ((mkRat (78282747931) 100000000000))⟩,
    ⟨38, false, ((mkRat (1842792357737) 2000000000000))⟩,
    ⟨45, false, ((mkRat (172756244231) 1000000000000))⟩,
    ⟨46, false, ((mkRat (731122692219) 1000000000000))⟩,
    ⟨49, false, ((mkRat (58127849967) 100000000000))⟩,
    ⟨78, false, ((mkRat (1128956595401) 2000000000000))⟩,
    ⟨128, false, ((mkRat (21826979041) 25000000000))⟩,
    ⟨135, false, ((mkRat (278763621307) 500000000000))⟩,
    ⟨345, false, ((mkRat (339417889591) 500000000000))⟩,
    ⟨348, false, ((mkRat (137450847141) 200000000000))⟩,
    ⟨358, false, ((mkRat (382390213567) 500000000000))⟩,
    ⟨458, false, ((mkRat (115924866237) 200000000000))⟩,
    ⟨568, false, ((mkRat (251228449563) 500000000000))⟩,
    ⟨368, false, ((mkRat (392781) 1000000))⟩,
    ⟨25, true, ((mkRat (40239) 250000))⟩,
    ⟨35, true, ((mkRat (110927) 500000))⟩,
    ⟨346, true, ((mkRat (119191) 1000000))⟩,
    ⟨139, true, ((mkRat (72919) 500000))⟩,
    ⟨36, true, ((mkRat (42153) 250000))⟩,
    ⟨368, true, ((mkRat (100197) 500000))⟩,
    ⟨135, true, ((mkRat (142223) 500000))⟩,
    ⟨256, true, ((mkRat (394) 3125))⟩,
    ⟨259, true, ((mkRat (133537) 500000))⟩,
    ⟨48, true, ((mkRat (45923) 100000))⟩,
    ⟨489, true, ((mkRat (16223) 125000))⟩,
    ⟨289, true, ((mkRat (72833) 500000))⟩,
    ⟨16, true, ((mkRat (84123) 250000))⟩,
    ⟨158, true, ((mkRat (15327) 62500))⟩,
    ⟨156, true, ((mkRat (144443) 1000000))⟩,
    ⟨159, true, ((mkRat (141149) 1000000))⟩,
    ⟨345, true, ((mkRat (48207) 125000))⟩,
    ⟨69, true, ((mkRat (90977) 500000))⟩,
    ⟨569, true, ((mkRat (106071) 1000000))⟩,
    ⟨346, true, ((mkRat (121223) 1000000))⟩,
    ⟨456, true, ((mkRat (36061) 200000))⟩,
    ⟨459, true, ((mkRat (157999) 1000000))⟩,
    ⟨389, true, ((mkRat (165737) 1000000))⟩,
    ⟨48, true, ((mkRat (507547) 1000000))⟩,
    ⟨39, true, ((mkRat (14317) 31250))⟩,
    ⟨49, true, ((mkRat (343999) 1000000))⟩,
    ⟨68, true, ((mkRat (183977) 500000))⟩,
    ⟨135, true, ((mkRat (330443) 1000000))⟩,
    ⟨348, true, ((mkRat (388521) 1000000))⟩,
    ⟨359, true, ((mkRat (292071) 1000000))⟩,
    ⟨345, true, ((mkRat (198061) 500000))⟩,
    ⟨458, true, ((mkRat (6941) 25000))⟩,
    ⟨459, true, ((mkRat (93057) 500000))⟩,
    ⟨346, true, ((mkRat (16629) 125000))⟩,
    ⟨367, true, ((mkRat (25911) 200000))⟩,
    ⟨568, true, ((mkRat (319479) 1000000))⟩,
    ⟨39, false, ((mkRat (644821) 1000000))⟩,
    ⟨589, true, ((mkRat (18899) 200000))⟩,
    ⟨569, true, ((mkRat (116649) 1000000))⟩,
    ⟨35, true, ((mkRat (224719) 1000000))⟩,
    ⟨135, false, ((mkRat (110693) 200000))⟩,
    ⟨345, false, ((mkRat (657147) 1000000))⟩,
    ⟨46, false, ((mkRat (669537) 1000000))⟩,
    ⟨368, true, ((mkRat (40373) 200000))⟩,
    ⟨26, true, ((mkRat (184157) 1000000))⟩,
    ⟨36, true, ((mkRat (17943) 100000))⟩,
    ⟨568, false, ((mkRat (115609) 250000))⟩,
    ⟨46, true, ((mkRat (249959) 500000))⟩,
    ⟨156, true, ((mkRat (8393) 50000))⟩,
    ⟨456, true, ((mkRat (199237) 1000000))⟩,
    ⟨149, true, ((mkRat (20769) 200000))⟩,
    ⟨289, true, ((mkRat (158573) 1000000))⟩,
    ⟨135, true, ((mkRat (17693) 50000))⟩,
    ⟨345, true, ((mkRat (425269) 1000000))⟩,
    ⟨56, true, ((mkRat (54547) 500000))⟩,
    ⟨346, true, ((mkRat (33807) 250000))⟩,
    ⟨36, true, ((mkRat (180181) 1000000))⟩,
    ⟨134, true, ((mkRat (45989) 250000))⟩,
    ⟨489, true, ((mkRat (21937) 125000))⟩,
    ⟨589, true, ((mkRat (23987) 250000))⟩,
    ⟨289, true, ((mkRat (31773) 200000))⟩,
    ⟨158, true, ((mkRat (294789) 1000000))⟩,
    ⟨156, true, ((mkRat (24953) 125000))⟩,
    ⟨456, true, ((mkRat (117353) 500000))⟩,
    ⟨345, true, ((mkRat (221681) 500000))⟩,
    ⟨69, true, ((mkRat (98081) 500000))⟩,
    ⟨569, true, ((mkRat (122107) 1000000))⟩,
    ⟨389, true, ((mkRat (197471) 1000000))⟩,
    ⟨16, true, ((mkRat (200859) 500000))⟩,
    ⟨49, true, ((mkRat (394601) 1000000))⟩,
    ⟨39, true, ((mkRat (469343) 1000000))⟩,
    ⟨68, true, ((mkRat (191081) 500000))⟩,
    ⟨135, true, ((mkRat (48203) 125000))⟩,
    ⟨345, true, ((mkRat (231467) 500000))⟩,
    ⟨348, true, ((mkRat (465967) 1000000))⟩,
    ⟨359, true, ((mkRat (308107) 1000000))⟩,
    ⟨458, true, ((mkRat (311407) 1000000))⟩,
    ⟨459, true, ((mkRat (113153) 500000))⟩,
    ⟨46, false, ((mkRat (333177) 500000))⟩,
    ⟨346, true, ((mkRat (17003) 125000))⟩,
    ⟨469, true, ((mkRat (126683) 1000000))⟩,
    ⟨568, true, ((mkRat (331411) 1000000))⟩,
    ⟨489, true, ((mkRat (7027) 40000))⟩,
    ⟨589, true, ((mkRat (95981) 1000000))⟩,
    ⟨35, true, ((mkRat (226511) 1000000))⟩,
    ⟨36, true, ((mkRat (22603) 125000))⟩,
    ⟨368, true, ((mkRat (52399) 250000))⟩,
    ⟨468, false, ((mkRat (113543) 200000))⟩,
    ⟨568, false, ((mkRat (18167) 40000))⟩,
    ⟨26, true, ((mkRat (184707) 1000000))⟩,
    ⟨46, true, ((mkRat (513233) 1000000))⟩,
    ⟨156, true, ((mkRat (101477) 500000))⟩,
    ⟨456, true, ((mkRat (59619) 250000))⟩,
    ⟨149, true, ((mkRat (20883) 200000))⟩,
    ⟨29, true, ((mkRat (93231) 250000))⟩,
    ⟨289, true, ((mkRat (161761) 1000000))⟩,
    ⟨38, true, ((mkRat (386291) 500000))⟩,
    ⟨39, true, ((mkRat (234993) 500000))⟩,
    ⟨49, true, ((mkRat (206153) 500000))⟩,
    ⟨135, true, ((mkRat (194477) 500000))⟩,
    ⟨345, true, ((mkRat (187) 400))⟩,
    ⟨348, true, ((mkRat (233073) 500000))⟩,
    ⟨25, true, ((mkRat (162047) 1000000))⟩,
    ⟨35, true, ((mkRat (113307) 500000))⟩,
    ⟨56, true, ((mkRat (113497) 1000000))⟩,
    ⟨346, true, ((mkRat (34039) 250000))⟩,
    ⟨36, true, ((mkRat (180891) 1000000))⟩,
    ⟨134, true, ((mkRat (36977) 200000))⟩,
    ⟨489, true, ((mkRat (88727) 500000))⟩,
    ⟨589, true, ((mkRat (96307) 1000000))⟩,
    ⟨289, true, ((mkRat (40457) 250000))⟩,
    ⟨156, true, ((mkRat (54909) 250000))⟩,
    ⟨456, true, ((mkRat (258873) 1000000))⟩,
    ⟨158, true, ((mkRat (31633) 100000))⟩,
    ⟨345, true, ((mkRat (117999) 250000))⟩,
    ⟨69, true, ((mkRat (19821) 100000))⟩,
    ⟨569, true, ((mkRat (127797) 1000000))⟩,
    ⟨389, true, ((mkRat (99631) 500000))⟩,
    ⟨16, true, ((mkRat (426133) 1000000))⟩,
    ⟨18, true, ((mkRat (50233) 100000))⟩,
    ⟨39, true, ((mkRat (472101) 1000000))⟩,
    ⟨68, true, ((mkRat (38421) 100000))⟩,
    ⟨135, true, ((mkRat (101409) 250000))⟩,
    ⟨348, true, ((mkRat (117429) 250000))⟩,
    ⟨359, true, ((mkRat (313797) 1000000))⟩,
    ⟨458, true, ((mkRat (40139) 125000))⟩,
    ⟨459, true, ((mkRat (7541) 31250))⟩,
    ⟨46, false, ((mkRat (166373) 250000))⟩,
    ⟨346, true, ((mkRat (136359) 1000000))⟩,
    ⟨469, true, ((mkRat (25731) 200000))⟩,
    ⟨568, true, ((mkRat (333131) 1000000))⟩,
    ⟨489, true, ((mkRat (35499) 200000))⟩,
    ⟨589, true, ((mkRat (48157) 500000))⟩,
    ⟨35, true, ((mkRat (28369) 125000))⟩,
    ⟨36, true, ((mkRat (181031) 1000000))⟩,
    ⟨368, true, ((mkRat (2631) 12500))⟩,
    ⟨468, false, ((mkRat (567661) 1000000))⟩,
    ⟨568, false, ((mkRat (452411) 1000000))⟩,
    ⟨26, true, ((mkRat (92543) 500000))⟩,
    ⟨46, true, ((mkRat (515153) 1000000))⟩,
    ⟨149, true, ((mkRat (104571) 1000000))⟩,
    ⟨29, true, ((mkRat (187471) 500000))⟩,
    ⟨289, true, ((mkRat (162461) 1000000))⟩,
    ⟨38, true, ((mkRat (775721) 1000000))⟩,
    ⟨39, true, ((mkRat (472241) 1000000))⟩,
    ⟨49, true, ((mkRat (26707) 62500))⟩,
    ⟨345, true, ((mkRat (61029) 125000))⟩,
    ⟨348, true, ((mkRat (469757) 1000000))⟩,
    ⟨25, true, ((mkRat (16237) 100000))⟩,
    ⟨35, true, ((mkRat (9079) 40000))⟩,
    ⟨56, true, ((mkRat (28533) 250000))⟩,
    ⟨346, true, ((mkRat (34097) 250000))⟩,
    ⟨36, true, ((mkRat (90523) 500000))⟩,
    ⟨134, true, ((mkRat (185139) 1000000))⟩,
    ⟨489, true, ((mkRat (44471) 250000))⟩,
    ⟨589, true, ((mkRat (48193) 500000))⟩,
    ⟨458, true, ((mkRat (325371) 1000000))⟩,
    ⟨289, true, ((mkRat (6499) 40000))⟩,
    ⟨156, true, ((mkRat (229233) 1000000))⟩,
    ⟨456, true, ((mkRat (268581) 1000000))⟩,
    ⟨158, true, ((mkRat (325533) 1000000))⟩,
    ⟨69, true, ((mkRat (99259) 500000))⟩,
    ⟨569, true, ((mkRat (5211) 40000))⟩,
    ⟨389, true, ((mkRat (199711) 1000000))⟩,
    ⟨16, true, ((mkRat (87273) 200000))⟩,
    ⟨18, true, ((mkRat (511533) 1000000))⟩,
    ⟨39, true, ((mkRat (118141) 250000))⟩,
    ⟨48, true, ((mkRat (511371) 1000000))⟩,
    ⟨68, true, ((mkRat (192259) 500000))⟩,
    ⟨135, true, ((mkRat (415233) 1000000))⟩,
    ⟨348, true, ((mkRat (94119) 200000))⟩,
    ⟨359, true, ((mkRat (12651) 40000))⟩,
    ⟨458, true, ((mkRat (327453) 1000000))⟩,
    ⟨459, true, ((mkRat (15737) 62500))⟩,
    ⟨46, false, ((mkRat (83163) 125000))⟩,
    ⟨346, true, ((mkRat (136443) 1000000))⟩,
    ⟨469, true, ((mkRat (8141) 62500))⟩,
    ⟨568, true, ((mkRat (333389) 1000000))⟩,
    ⟨489, true, ((mkRat (44661) 250000))⟩,
    ⟨589, true, ((mkRat (96387) 1000000))⟩,
    ⟨35, true, ((mkRat (113513) 500000))⟩,
    ⟨36, true, ((mkRat (7243) 40000))⟩,
    ⟨368, true, ((mkRat (210693) 1000000))⟩,
    ⟨468, false, ((mkRat (567647) 1000000))⟩,
    ⟨568, false, ((mkRat (56427) 125000))⟩,
    ⟨26, true, ((mkRat (92597) 500000))⟩,
    ⟨46, true, ((mkRat (103181) 200000))⟩,
    ⟨149, true, ((mkRat (26153) 250000))⟩,
    ⟨29, true, ((mkRat (376447) 1000000))⟩,
    ⟨289, true, ((mkRat (81417) 500000))⟩,
    ⟨13, true, ((mkRat (735259) 1000000))⟩,
    ⟨38, true, ((mkRat (388143) 500000))⟩,
    ⟨39, true, ((mkRat (472593) 1000000))⟩,
    ⟨48, true, ((mkRat (513453) 1000000))⟩,
    ⟨49, true, ((mkRat (13681) 31250))⟩,
    ⟨345, true, ((mkRat (62253) 125000))⟩,
    ⟨348, true, ((mkRat (94271) 200000))⟩,
    ⟨25, true, ((mkRat (16261) 100000))⟩,
    ⟨35, true, ((mkRat (227031) 1000000))⟩,
    ⟨56, true, ((mkRat (57151) 500000))⟩,
    ⟨346, true, ((mkRat (136449) 1000000))⟩,
    ⟨139, true, ((mkRat (157727) 1000000))⟩,
    ⟨36, true, ((mkRat (90539) 500000))⟩,
    ⟨134, true, ((mkRat (37041) 200000))⟩,
    ⟨489, true, ((mkRat (44819) 250000))⟩,
    ⟨589, true, ((mkRat (24107) 250000))⟩,
    ⟨458, true, ((mkRat (166343) 500000))⟩,
    ⟨289, true, ((mkRat (81421) 500000))⟩,
    ⟨156, true, ((mkRat (234303) 1000000))⟩,
    ⟨456, true, ((mkRat (34179) 125000))⟩,
    ⟨158, true, ((mkRat (333147) 1000000))⟩,
    ⟨69, true, ((mkRat (24821) 125000))⟩,
    ⟨569, true, ((mkRat (32913) 250000))⟩,
    ⟨389, true, ((mkRat (50041) 250000))⟩,
    ⟨16, true, ((mkRat (88321) 200000))⟩,
    ⟨18, true, ((mkRat (519147) 1000000))⟩,
    ⟨39, true, ((mkRat (236323) 500000))⟩,
    ⟨48, true, ((mkRat (259343) 500000))⟩,
    ⟨68, true, ((mkRat (48071) 125000))⟩,
    ⟨135, true, ((mkRat (420303) 1000000))⟩,
    ⟨348, true, ((mkRat (11811) 25000))⟩,
    ⟨359, true, ((mkRat (79413) 250000))⟩,
    ⟨458, true, ((mkRat (166739) 500000))⟩,
    ⟨459, true, ((mkRat (258651) 1000000))⟩,
    ⟨46, false, ((mkRat (133053) 200000))⟩,
    ⟨346, true, ((mkRat (136463) 1000000))⟩,
    ⟨469, true, ((mkRat (131359) 1000000))⟩,
    ⟨568, true, ((mkRat (333431) 1000000))⟩,
    ⟨489, true, ((mkRat (180313) 1000000))⟩,
    ⟨35, true, ((mkRat (227039) 1000000))⟩,
    ⟨135, false, ((mkRat (275427) 500000))⟩,
    ⟨568, false, ((mkRat (225151) 500000))⟩,
    ⟨36, true, ((mkRat (36217) 200000))⟩,
    ⟨368, true, ((mkRat (8439) 40000))⟩,
    ⟨468, false, ((mkRat (141911) 250000))⟩,
    ⟨26, true, ((mkRat (92643) 500000))⟩,
    ⟨46, true, ((mkRat (258421) 500000))⟩,
    ⟨149, true, ((mkRat (837) 8000))⟩,
    ⟨29, true, ((mkRat (377493) 1000000))⟩,
    ⟨289, true, ((mkRat (32649) 200000))⟩,
    ⟨13, true, ((mkRat (370171) 500000))⟩,
    ⟨38, true, ((mkRat (194157) 250000))⟩,
    ⟨39, true, ((mkRat (472653) 1000000))⟩,
    ⟨48, true, ((mkRat (259739) 500000))⟩,
    ⟨49, true, ((mkRat (444651) 1000000))⟩,
    ⟨345, true, ((mkRat (100579) 200000))⟩,
    ⟨348, true, ((mkRat (473477) 1000000))⟩,
    ⟨25, true, ((mkRat (81389) 500000))⟩,
    ⟨35, true, ((mkRat (1419) 6250))⟩,
    ⟨56, true, ((mkRat (114459) 1000000))⟩,
    ⟨346, true, ((mkRat (8529) 62500))⟩,
    ⟨139, true, ((mkRat (19781) 125000))⟩,
    ⟨134, true, ((mkRat (92613) 500000))⟩,
    ⟨489, true, ((mkRat (90361) 500000))⟩,
    ⟨589, true, ((mkRat (48237) 500000))⟩,
    ⟨458, true, ((mkRat (338739) 1000000))⟩,
    ⟨289, true, ((mkRat (32651) 200000))⟩,
    ⟨156, true, ((mkRat (23721) 100000))⟩,
    ⟨456, true, ((mkRat (138051) 500000))⟩,
    ⟨158, true, ((mkRat (13543) 40000))⟩,
    ⟨69, true, ((mkRat (198577) 1000000))⟩,
    ⟨569, true, ((mkRat (16541) 125000))⟩,
    ⟨389, true, ((mkRat (200573) 1000000))⟩,
    ⟨16, true, ((mkRat (444669) 1000000))⟩,
    ⟨18, true, ((mkRat (20983) 40000))⟩,
    ⟨39, true, ((mkRat (236331) 500000))⟩,
    ⟨48, true, ((mkRat (524739) 1000000))⟩,
    ⟨68, true, ((mkRat (384577) 1000000))⟩,
    ⟨135, true, ((mkRat (42321) 100000))⟩,
    ⟨348, true, ((mkRat (94859) 200000))⟩,
    ⟨359, true, ((mkRat (39791) 125000))⟩,
    ⟨459, true, ((mkRat (263039) 1000000))⟩,
    ⟨46, false, ((mkRat (83157) 125000))⟩,
    ⟨346, true, ((mkRat (136469) 1000000))⟩,
    ⟨469, true, ((mkRat (66039) 500000))⟩,
    ⟨568, true, ((mkRat (333439) 1000000))⟩,
    ⟨489, true, ((mkRat (22721) 125000))⟩,
    ⟨589, true, ((mkRat (3859) 40000))⟩,
    ⟨35, true, ((mkRat (113521) 500000))⟩,
    ⟨135, false, ((mkRat (550767) 1000000))⟩,
    ⟨568, false, ((mkRat (56167) 125000))⟩,
    ⟨36, true, ((mkRat (5659) 31250))⟩,
    ⟨368, true, ((mkRat (52811) 250000))⟩,
    ⟨468, false, ((mkRat (567643) 1000000))⟩,
    ⟨26, true, ((mkRat (185357) 1000000))⟩,
    ⟨46, true, ((mkRat (517587) 1000000))⟩,
    ⟨149, true, ((mkRat (52317) 500000))⟩,
    ⟨29, true, ((mkRat (18909) 50000))⟩,
    ⟨289, true, ((mkRat (81803) 500000))⟩,
    ⟨13, true, ((mkRat (185813) 250000))⟩,
    ⟨38, true, ((mkRat (776909) 1000000))⟩,
    ⟨39, true, ((mkRat (94533) 200000))⟩,
    ⟨49, true, ((mkRat (449039) 1000000))⟩,
    ⟨345, true, ((mkRat (505571) 1000000))⟩,
    ⟨348, true, ((mkRat (475341) 1000000))⟩,
    ⟨25, true, ((mkRat (20361) 125000))⟩,
    ⟨56, true, ((mkRat (5729) 50000))⟩,
    ⟨139, true, ((mkRat (79267) 500000))⟩,
    ⟨134, true, ((mkRat (185241) 1000000))⟩,
    ⟨489, true, ((mkRat (181991) 1000000))⟩,
    ⟨589, true, ((mkRat (48257) 500000))⟩,
    ⟨458, true, ((mkRat (343053) 1000000))⟩,
    ⟨289, true, ((mkRat (81807) 500000))⟩,
    ⟨156, true, ((mkRat (9559) 40000))⟩,
    ⟨456, true, ((mkRat (69439) 250000))⟩,
    ⟨158, true, ((mkRat (171279) 500000))⟩,
    ⟨69, true, ((mkRat (198579) 1000000))⟩,
    ⟨569, true, ((mkRat (1327) 10000))⟩,
    ⟨389, true, ((mkRat (200923) 1000000))⟩,
    ⟨16, true, ((mkRat (89311) 200000))⟩,
    ⟨18, true, ((mkRat (264279) 500000))⟩,
    ⟨39, true, ((mkRat (472667) 1000000))⟩,
    ⟨48, true, ((mkRat (529053) 1000000))⟩,
    ⟨68, true, ((mkRat (384579) 1000000))⟩,
    ⟨135, true, ((mkRat (16999) 40000))⟩,
    ⟨348, true, ((mkRat (237957) 500000))⟩,
    ⟨359, true, ((mkRat (3187) 10000))⟩,
    ⟨459, true, ((mkRat (33229) 125000))⟩,
    ⟨46, false, ((mkRat (665253) 1000000))⟩,
    ⟨346, true, ((mkRat (17059) 125000))⟩,
    ⟨469, true, ((mkRat (66269) 500000))⟩,
    ⟨568, true, ((mkRat (333441) 1000000))⟩,
    ⟨489, true, ((mkRat (3657) 20000))⟩,
    ⟨589, true, ((mkRat (19303) 200000))⟩,
    ⟨35, true, ((mkRat (227043) 1000000))⟩,
    ⟨135, false, ((mkRat (550719) 1000000))⟩,
    ⟨568, false, ((mkRat (112159) 250000))⟩,
    ⟨36, true, ((mkRat (181089) 1000000))⟩,
    ⟨368, true, ((mkRat (211477) 1000000))⟩,
    ⟨468, false, ((mkRat (283821) 500000))⟩,
    ⟨26, true, ((mkRat (185409) 1000000))⟩,
    ⟨46, true, ((mkRat (259057) 500000))⟩,
    ⟨149, true, ((mkRat (327) 3125))⟩,
    ⟨29, true, ((mkRat (5916) 15625))⟩,
    ⟨289, true, ((mkRat (163869) 1000000))⟩,
    ⟨13, true, ((mkRat (372509) 500000))⟩,
    ⟨38, true, ((mkRat (155429) 200000))⟩,
    ⟨39, true, ((mkRat (118167) 250000))⟩,
    ⟨49, true, ((mkRat (56479) 125000))⟩,
    ⟨345, true, ((mkRat (126807) 250000))⟩,
    ⟨348, true, ((mkRat (476773) 1000000))⟩,
    ⟨25, true, ((mkRat (162959) 1000000))⟩,
    ⟨56, true, ((mkRat (22933) 200000))⟩,
    ⟨139, true, ((mkRat (39677) 250000))⟩,
    ⟨134, true, ((mkRat (185251) 1000000))⟩,
    ⟨489, true, ((mkRat (183013) 1000000))⟩,
    ⟨589, true, ((mkRat (3017) 31250))⟩,
    ⟨458, true, ((mkRat (346219) 1000000))⟩,
    ⟨289, true, ((mkRat (1311) 8000))⟩,
    ⟨156, true, ((mkRat (48023) 200000))⟩,
    ⟨456, true, ((mkRat (69721) 250000))⟩,
    ⟨158, true, ((mkRat (86377) 250000))⟩,
    ⟨69, true, ((mkRat (9929) 50000))⟩,
    ⟨569, true, ((mkRat (132931) 1000000))⟩,
    ⟨389, true, ((mkRat (100601) 500000))⟩,
    ⟨16, true, ((mkRat (22389) 50000))⟩,
    ⟨18, true, ((mkRat (132877) 250000))⟩,
    ⟨48, true, ((mkRat (532219) 1000000))⟩,
    ⟨68, true, ((mkRat (19229) 50000))⟩,
    ⟨135, true, ((mkRat (85223) 200000))⟩,
    ⟨348, true, ((mkRat (95443) 200000))⟩,
    ⟨359, true, ((mkRat (318931) 1000000))⟩,
    ⟨459, true, ((mkRat (2141) 8000))⟩,
    ⟨46, false, ((mkRat (166313) 250000))⟩,
    ⟨346, true, ((mkRat (68237) 500000))⟩,
    ⟨469, true, ((mkRat (132831) 1000000))⟩,
    ⟨568, true, ((mkRat (166721) 500000))⟩,
    ⟨489, true, ((mkRat (36729) 200000))⟩,
    ⟨589, true, ((mkRat (19309) 200000))⟩,
    ⟨135, false, ((mkRat (55069) 100000))⟩,
    ⟨568, false, ((mkRat (448121) 1000000))⟩,
    ⟨36, true, ((mkRat (18109) 100000))⟩,
    ⟨368, true, ((mkRat (211663) 1000000))⟩,
    ⟨26, true, ((mkRat (37089) 200000))⟩,
    ⟨46, true, ((mkRat (1037) 2000))⟩,
    ⟨149, true, ((mkRat (20929) 200000))⟩,
    ⟨29, true, ((mkRat (94727) 250000))⟩,
    ⟨289, true, ((mkRat (5127) 31250))⟩,
    ⟨13, true, ((mkRat (373079) 500000))⟩,
    ⟨38, true, ((mkRat (777333) 1000000))⟩,
    ⟨39, true, ((mkRat (47267) 100000))⟩,
    ⟨49, true, ((mkRat (3629) 8000))⟩,
    ⟨345, true, ((mkRat (254179) 500000))⟩,
    ⟨348, true, ((mkRat (477847) 1000000))⟩,
    ⟨25, true, ((mkRat (40751) 250000))⟩,
    ⟨56, true, ((mkRat (114727) 1000000))⟩,
    ⟨346, true, ((mkRat (5459) 40000))⟩,
    ⟨139, true, ((mkRat (158821) 1000000))⟩,
    ⟨134, true, ((mkRat (185259) 1000000))⟩,
    ⟨489, true, ((mkRat (91883) 500000))⟩,
    ⟨589, true, ((mkRat (48283) 500000))⟩,
    ⟨458, true, ((mkRat (87141) 250000))⟩,
    ⟨289, true, ((mkRat (41017) 250000))⟩,
    ⟨156, true, ((mkRat (240889) 1000000))⟩,
    ⟨456, true, ((mkRat (69919) 250000))⟩,
    ⟨158, true, ((mkRat (173801) 500000))⟩,
    ⟨569, true, ((mkRat (133089) 1000000))⟩,
    ⟨389, true, ((mkRat (3147) 15625))⟩,
    ⟨16, true, ((mkRat (56077) 125000))⟩,
    ⟨18, true, ((mkRat (266801) 500000))⟩,
    ⟨48, true, ((mkRat (133641) 250000))⟩,
    ⟨135, true, ((mkRat (426889) 1000000))⟩,
    ⟨348, true, ((mkRat (239087) 500000))⟩,
    ⟨359, true, ((mkRat (319089) 1000000))⟩,
    ⟨459, true, ((mkRat (268797) 1000000))⟩,
    ⟨46, false, ((mkRat (2661) 4000))⟩,
    ⟨346, true, ((mkRat (34119) 250000))⟩,
    ⟨469, true, ((mkRat (133019) 1000000))⟩,
    ⟨489, true, ((mkRat (36847) 200000))⟩,
    ⟨135, false, ((mkRat (55067) 100000))⟩,
    ⟨568, false, ((mkRat (111939) 250000))⟩,
    ⟨368, true, ((mkRat (211801) 1000000))⟩,
    ⟨468, false, ((mkRat (567641) 1000000))⟩,
    ⟨26, true, ((mkRat (18547) 100000))⟩,
    ⟨46, true, ((mkRat (103757) 200000))⟩,
    ⟨149, true, ((mkRat (104649) 1000000))⟩,
    ⟨29, true, ((mkRat (94773) 250000))⟩,
    ⟨289, true, ((mkRat (82101) 500000))⟩,
    ⟨13, true, ((mkRat (186733) 250000))⟩,
    ⟨49, true, ((mkRat (454797) 1000000))⟩,
    ⟨234, true, ((mkRat (80619) 250000))⟩,
    ⟨345, true, ((mkRat (15911) 31250))⟩,
    ⟨56, true, ((mkRat (28693) 250000))⟩,
    ⟨134, true, ((mkRat (92633) 500000))⟩,
    ⟨489, true, ((mkRat (184321) 1000000))⟩,
    ⟨589, true, ((mkRat (48291) 500000))⟩,
    ⟨458, true, ((mkRat (350229) 1000000))⟩,
    ⟨289, true, ((mkRat (32841) 200000))⟩,
    ⟨156, true, ((mkRat (241423) 1000000))⟩,
    ⟨456, true, ((mkRat (70061) 250000))⟩,
    ⟨159, true, ((mkRat (31211) 125000))⟩,
    ⟨389, true, ((mkRat (5039) 25000))⟩,
    ⟨16, true, ((mkRat (89839) 200000))⟩,
    ⟨19, true, ((mkRat (54461) 125000))⟩,
    ⟨48, true, ((mkRat (536229) 1000000))⟩,
    ⟨135, true, ((mkRat (427423) 1000000))⟩,
    ⟨348, true, ((mkRat (478881) 1000000))⟩,
    ⟨578, true, ((mkRat (141291) 500000))⟩,
    ⟨25, false, ((mkRat (161887) 500000))⟩,
    ⟨35, false, ((mkRat (370321) 1000000))⟩,
    ⟨346, true, ((mkRat (68239) 500000))⟩,
    ⟨489, true, ((mkRat (92327) 500000))⟩,
    ⟨368, true, ((mkRat (211903) 1000000))⟩,
    ⟨46, true, ((mkRat (518987) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records = bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area19_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area20_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area21_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area22_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area23_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area24_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area25_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area26_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area27_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area28_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area29_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area30_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area31_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area32_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area33_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area34_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area35_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area36_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area37_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records (444,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 1)] bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area17_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area18_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area19_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area20_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area21_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area22_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area23_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area24_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area25_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area26_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area27_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area28_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area29_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area30_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area31_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area32_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area33_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area34_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area35_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area36_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area37_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors4_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox1 : Box := [((mkRat (186733) 250000), (mkRat (111343) 125000)), ((mkRat (347) 500), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (253049) 1000000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (217301) 250000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (1396917) 2000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox2 : Box := [((mkRat (186733) 250000), (mkRat (111343) 125000)), ((mkRat (347) 500), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (233267) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (923551) 1000000), 1), ((mkRat (164519) 250000), (mkRat (219979) 250000)), ((mkRat (798403) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox3 : Box := [((mkRat (186733) 250000), (mkRat (111343) 125000)), ((mkRat (347) 500), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (233267) 500000)), ((mkRat (504291) 1000000), (mkRat (189471) 250000)), ((mkRat (128169) 500000), (mkRat (467447) 1000000)), ((mkRat (923551) 1000000), 1), ((mkRat (164519) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (61141) 125000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (380777) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox4 : Box := [((mkRat (186733) 250000), (mkRat (111343) 125000)), ((mkRat (347) 500), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (233267) 500000)), ((mkRat (520327) 1000000), (mkRat (756869) 1000000)), ((mkRat (128169) 500000), (mkRat (452297) 1000000)), ((mkRat (923551) 1000000), 1), ((mkRat (164519) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (274887) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox5 : Box := [((mkRat (186733) 250000), (mkRat (111343) 125000)), ((mkRat (347) 500), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (95407) 250000)), ((mkRat (589241) 1000000), (mkRat (748839) 1000000)), ((mkRat (128169) 500000), (mkRat (452297) 1000000)), ((mkRat (923551) 1000000), 1), ((mkRat (164519) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (274887) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox4 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox6 : Box := [((mkRat (772803) 1000000), (mkRat (111343) 125000)), ((mkRat (772803) 1000000), (mkRat (82597) 100000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (30427) 200000)), ((mkRat (251523) 1000000), (mkRat (95407) 250000)), ((mkRat (589241) 1000000), (mkRat (741589) 1000000)), ((mkRat (128169) 500000), (mkRat (452297) 1000000)), ((mkRat (923551) 1000000), 1), ((mkRat (164519) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (109851) 125000)), ((mkRat (953479) 1000000), 1), ((mkRat (274887) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData6 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox7 : Box := [((mkRat (772803) 1000000), (mkRat (111343) 125000)), ((mkRat (772803) 1000000), (mkRat (82597) 100000)), ((mkRat (56297) 500000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (23101) 125000)), ((mkRat (59629) 500000), (mkRat (30427) 200000)), ((mkRat (251523) 1000000), (mkRat (95407) 250000)), ((mkRat (589241) 1000000), (mkRat (741589) 1000000)), ((mkRat (128169) 500000), (mkRat (452297) 1000000)), ((mkRat (466247) 500000), 1), ((mkRat (164519) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (865909) 1000000)), ((mkRat (953479) 1000000), 1), ((mkRat (282079) 500000), (mkRat (1282017) 2000000)), ((mkRat (24729) 40000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox6 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData7 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox8 : Box := [((mkRat (772803) 1000000), (mkRat (111343) 125000)), ((mkRat (772803) 1000000), (mkRat (82597) 100000)), ((mkRat (142547) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (171909) 1000000)), ((mkRat (59629) 500000), (mkRat (30427) 200000)), ((mkRat (251523) 1000000), (mkRat (95407) 250000)), ((mkRat (589241) 1000000), (mkRat (741589) 1000000)), ((mkRat (128169) 500000), (mkRat (452297) 1000000)), ((mkRat (37989) 40000), 1), ((mkRat (174597) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (214961) 250000)), ((mkRat (953479) 1000000), 1), ((mkRat (282079) 500000), (mkRat (1282017) 2000000)), ((mkRat (24729) 40000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox7 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData8 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox9 : Box := [((mkRat (772803) 1000000), (mkRat (883323) 1000000)), ((mkRat (772803) 1000000), (mkRat (82597) 100000)), ((mkRat (142547) 1000000), (mkRat (205727) 1000000)), ((mkRat (112099) 1000000), (mkRat (171909) 1000000)), ((mkRat (24239) 200000), (mkRat (30427) 200000)), ((mkRat (251523) 1000000), (mkRat (95407) 250000)), ((mkRat (589241) 1000000), (mkRat (741589) 1000000)), ((mkRat (280113) 1000000), (mkRat (434901) 1000000)), ((mkRat (37989) 40000), 1), ((mkRat (174597) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (214961) 250000)), ((mkRat (953479) 1000000), 1), ((mkRat (282079) 500000), (mkRat (1282017) 2000000)), ((mkRat (24729) 40000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox8 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData9 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox10 : Box := [((mkRat (772803) 1000000), (mkRat (883323) 1000000)), ((mkRat (772803) 1000000), (mkRat (82597) 100000)), ((mkRat (142547) 1000000), (mkRat (205727) 1000000)), ((mkRat (112099) 1000000), (mkRat (171909) 1000000)), ((mkRat (24239) 200000), (mkRat (30427) 200000)), ((mkRat (261971) 1000000), (mkRat (95407) 250000)), ((mkRat (60743) 100000), (mkRat (732477) 1000000)), ((mkRat (280113) 1000000), (mkRat (24441) 62500)), ((mkRat (37989) 40000), 1), ((mkRat (174597) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (214961) 250000)), ((mkRat (953479) 1000000), 1), ((mkRat (18331) 31250), (mkRat (1282017) 2000000)), ((mkRat (24729) 40000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox9 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData10 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox11 : Box := [((mkRat (772803) 1000000), (mkRat (883323) 1000000)), ((mkRat (12321) 15625), (mkRat (82597) 100000)), ((mkRat (142547) 1000000), (mkRat (205727) 1000000)), ((mkRat (112099) 1000000), (mkRat (171909) 1000000)), ((mkRat (24239) 200000), (mkRat (18079) 125000)), ((mkRat (261971) 1000000), (mkRat (373779) 1000000)), ((mkRat (608223) 1000000), (mkRat (732477) 1000000)), ((mkRat (280113) 1000000), (mkRat (24441) 62500)), ((mkRat (37989) 40000), 1), ((mkRat (174597) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (214961) 250000)), ((mkRat (483373) 500000), 1), ((mkRat (18331) 31250), (mkRat (1282017) 2000000)), ((mkRat (24729) 40000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox10 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData11 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox12 : Box := [((mkRat (12321) 15625), (mkRat (883323) 1000000)), ((mkRat (12321) 15625), (mkRat (82597) 100000)), ((mkRat (142547) 1000000), (mkRat (100243) 500000)), ((mkRat (112099) 1000000), (mkRat (171909) 1000000)), ((mkRat (24239) 200000), (mkRat (18079) 125000)), ((mkRat (261971) 1000000), (mkRat (373779) 1000000)), ((mkRat (608223) 1000000), (mkRat (45649) 62500)), ((mkRat (280113) 1000000), (mkRat (24441) 62500)), ((mkRat (37989) 40000), 1), ((mkRat (174597) 250000), (mkRat (806093) 1000000)), ((mkRat (798403) 1000000), (mkRat (214961) 250000)), ((mkRat (483373) 500000), 1), ((mkRat (293937) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox11 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData12 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox13 : Box := [((mkRat (12321) 15625), (mkRat (883323) 1000000)), ((mkRat (12321) 15625), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (100243) 500000)), ((mkRat (112099) 1000000), (mkRat (41461) 250000)), ((mkRat (24239) 200000), (mkRat (18079) 125000)), ((mkRat (261971) 1000000), (mkRat (373779) 1000000)), ((mkRat (608223) 1000000), (mkRat (45649) 62500)), ((mkRat (280113) 1000000), (mkRat (24441) 62500)), ((mkRat (37989) 40000), 1), ((mkRat (89169) 125000), (mkRat (806093) 1000000)), ((mkRat (806099) 1000000), (mkRat (214961) 250000)), ((mkRat (483373) 500000), 1), ((mkRat (293937) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox12 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData13 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox14 : Box := [((mkRat (12321) 15625), (mkRat (175971) 200000)), ((mkRat (12321) 15625), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (100243) 500000)), ((mkRat (118533) 1000000), (mkRat (41461) 250000)), ((mkRat (24239) 200000), (mkRat (18079) 125000)), ((mkRat (261971) 1000000), (mkRat (373779) 1000000)), ((mkRat (608223) 1000000), (mkRat (45649) 62500)), ((mkRat (280113) 1000000), (mkRat (24441) 62500)), ((mkRat (48039) 50000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (806099) 1000000), (mkRat (427567) 500000)), ((mkRat (483373) 500000), 1), ((mkRat (293937) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (686381) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox13 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData14 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox15 : Box := [((mkRat (12321) 15625), (mkRat (175971) 200000)), ((mkRat (12321) 15625), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (100243) 500000)), ((mkRat (118533) 1000000), (mkRat (41461) 250000)), ((mkRat (31013) 250000), (mkRat (18079) 125000)), ((mkRat (268657) 1000000), (mkRat (373779) 1000000)), ((mkRat (608223) 1000000), (mkRat (45649) 62500)), ((mkRat (299967) 1000000), (mkRat (24441) 62500)), ((mkRat (48039) 50000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (806099) 1000000), (mkRat (427567) 500000)), ((mkRat (483373) 500000), 1), ((mkRat (303861) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (169957) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox14 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData15 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox16 : Box := [((mkRat (12321) 15625), (mkRat (175971) 200000)), ((mkRat (159289) 200000), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (100243) 500000)), ((mkRat (118533) 1000000), (mkRat (41461) 250000)), ((mkRat (31013) 250000), (mkRat (18079) 125000)), ((mkRat (268657) 1000000), (mkRat (73631) 200000)), ((mkRat (126239) 200000), (mkRat (716677) 1000000)), ((mkRat (299967) 1000000), (mkRat (23353) 62500)), ((mkRat (48039) 50000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (806099) 1000000), (mkRat (427567) 500000)), ((mkRat (483373) 500000), 1), ((mkRat (303861) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (169957) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox15 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData16 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData17 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox17 : Box := [((mkRat (159289) 200000), (mkRat (175971) 200000)), ((mkRat (159289) 200000), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (4891) 25000)), ((mkRat (118533) 1000000), (mkRat (41461) 250000)), ((mkRat (31013) 250000), (mkRat (138499) 1000000)), ((mkRat (268657) 1000000), (mkRat (73631) 200000)), ((mkRat (126239) 200000), (mkRat (716677) 1000000)), ((mkRat (299967) 1000000), (mkRat (23353) 62500)), ((mkRat (48039) 50000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (814627) 1000000), (mkRat (427567) 500000)), ((mkRat (48961) 50000), 1), ((mkRat (303861) 500000), (mkRat (1282017) 2000000)), ((mkRat (127707) 200000), (mkRat (169957) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox16 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData17 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData18 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox18 : Box := [((mkRat (159289) 200000), (mkRat (175971) 200000)), ((mkRat (159289) 200000), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (4891) 25000)), ((mkRat (118533) 1000000), (mkRat (15563) 100000)), ((mkRat (31013) 250000), (mkRat (138499) 1000000)), ((mkRat (268657) 1000000), (mkRat (73631) 200000)), ((mkRat (126239) 200000), (mkRat (716677) 1000000)), ((mkRat (299967) 1000000), (mkRat (23353) 62500)), ((mkRat (240431) 250000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (814627) 1000000), (mkRat (852903) 1000000)), ((mkRat (48961) 50000), 1), ((mkRat (121931) 200000), (mkRat (1282017) 2000000)), ((mkRat (651217) 1000000), (mkRat (169957) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox17 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData18 = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData12 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData13 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData14 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData15 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData16 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData17 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmLHHStage0CutBox18 = bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut17_checked (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput : Box := [((mkRat (159289) 200000), (mkRat (175971) 200000)), ((mkRat (159289) 200000), (mkRat (81931) 100000)), ((mkRat (82061) 500000), (mkRat (4891) 25000)), ((mkRat (118533) 1000000), (mkRat (15563) 100000)), ((mkRat (31013) 250000), (mkRat (138499) 1000000)), ((mkRat (268657) 1000000), (mkRat (73631) 200000)), ((mkRat (126239) 200000), (mkRat (716677) 1000000)), ((mkRat (299967) 1000000), (mkRat (23353) 62500)), ((mkRat (240431) 250000), 1), ((mkRat (89169) 125000), (mkRat (159271) 200000)), ((mkRat (814627) 1000000), (mkRat (852903) 1000000)), ((mkRat (48961) 50000), 1), ((mkRat (121931) 200000), (mkRat (1282017) 2000000)), ((mkRat (651217) 1000000), (mkRat (169957) 250000))]

def bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.signs.drop 16).take 7
def bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts3 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts3 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHHEndSignData3))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLHHEndFacts3)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns2_checked (bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns3_checked)))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHHEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHHEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHH : Branch :=
  .refine bittt_node_rmmppppmmmmpppmmmmmmLHHStage0 (.geometry bittt_node_rmmppppmmmmpppmmmmmmLHHEnd)

theorem bittt_node_rmmppppmmmmpppmmmmmmLHH_checked : bittt_node_rmmppppmmmmpppmmmmmmLHH.check .bittt [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (1396917) 2000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmLHHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) && (bittt_node_rmmppppmmmmpppmmmmmmLHHEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHHEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmLHHStage0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHHEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
