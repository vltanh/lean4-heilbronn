module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmpppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-132785839443) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-54416118107) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-3418126401) 15625000000)),
    .box (0, 6, 7) false ((mkRat (-73489330877) 250000000000)),
    .box (0, 6, 8) false ((mkRat (-17177491897) 125000000000)),
    .box (0, 6, 9) false ((mkRat (-35677936947) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-55254371) 7812500000)),
    .box (1, 5, 7) true ((mkRat (-4868424863) 50000000000)),
    .box (1, 5, 8) true ((mkRat (-190092072133) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (40952846829) 500000000000)),
    .box (1, 6, 7) true ((mkRat (86173582617) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (28208943879) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (90434280819) 1000000000000)),
    .box (2, 4, 6) true ((mkRat (-10751327461) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-53451927957) 200000000000)),
    .box (2, 6, 8) false ((mkRat (-52517466229) 200000000000)),
    .box (2, 6, 9) false ((mkRat (-1730380981) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-58417723249) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-80597189479) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (4321296949) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-202619568039) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-2401064597) 25000000000)),
    .box (4, 5, 9) true ((mkRat (42954167273) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-1582082451) 12500000000)),
    .box (4, 6, 9) true ((mkRat (-17129433243) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-6152276667) 100000000000)),
    .box (5, 6, 8) false ((mkRat (-550553427) 8000000000)),
    .box (5, 6, 9) false ((mkRat (48857956637) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(7, 8, 9), [], 6, ((6, 8, 9), false)⟩ true ((mkRat (130971749257) 500000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (364889) 500000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (3239849431) 20000000000))),
    (.floor (0, 1, 7) false, ((mkRat (296255933323) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (54781150459) 125000000000))),
    (.floor (0, 1, 9) false, ((mkRat (98778006523) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (206961) 500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28316162697) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 6) true, ((mkRat (132785839443) 250000000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5975912651) 12500000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (55386053937) 250000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 6) true, ((mkRat (10751327461) 100000000000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 6, 8) false, ((mkRat (52517466229) 200000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (49631) 125000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 9) false .box, ((mkRat (852061) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (229977) 250000))),
    (.cap (0, 2, 6) true .box, ((mkRat (17618307993) 25000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (19336236183) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (242667594079) 250000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (37746238339) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (189679798203) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58706039499) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (653242356841) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (13458406873) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (32490230957) 62500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (204969461927) 250000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (215441261807) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (584131) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (262539782197) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (43499) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [42, 24, 16], ⟨areaIndex (0, 1, 6), false, ((mkRat (26381) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [50, 38, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (7159) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (293513) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [34, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (448587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 5, 0, 18, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (182663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 9⟩), [7, 19, 9, 17, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (222221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [10, 18, 11, 65, 61], ⟨areaIndex (0, 4, 5), true, ((mkRat (91611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 12, 17, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (32809) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [15, 16, 12, 65, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (18541) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [11, 68, 12, 18, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (55167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [13, 18, 11, 19, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (25559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [14, 18, 11, 20, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (25559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 1, 24, 59, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (21663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 61], ⟨areaIndex (2, 3, 4), true, ((mkRat (162239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [36, 13, 38, 10, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (141703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 74, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (96773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [62, 16, 24, 7, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (165701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [23, 16, 24, 10, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (26413) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (248161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 1, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (311843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [73, 25, 35, 62, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (23319) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 17, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (25949) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 6 8), [22, 79, 28, 7, 63, 16, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (137533) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [35, 19, 39, 17, 36, 81, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (118243) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 77, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (7781) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [35, 8, 79, 29, 14, 84, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (2623) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [81, 36, 41, 10, 19, 35, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (246671) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 39, 25, 74, 4, 36, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (7123) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 35, 19, 79, 75, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (149467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 64], ⟨areaIndex (0, 1, 2), true, ((mkRat (368663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 46, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (822781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 72], ⟨areaIndex (0, 1, 4), true, ((mkRat (58863) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [84, 8, 66], ⟨areaIndex (0, 2, 4), true, ((mkRat (215921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [85, 8, 71], ⟨areaIndex (0, 2, 8), true, ((mkRat (388667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (426397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [75, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (568947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [76, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (351701) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [82, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (230533) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 75, 88], ⟨areaIndex (3, 4, 7), true, ((mkRat (8481) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 39, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (304243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 72, 90, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (68169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 72, 92, 96], ⟨areaIndex (2, 4, 6), true, ((mkRat (22941) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 72, 93, 97, 80], ⟨areaIndex (2, 6, 8), true, ((mkRat (18637) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 72, 10, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (67591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 72, 74, 87, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (149183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 67, 72, 79, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (14169) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [100, 33, 69, 8, 10, 73, 103], ⟨areaIndex (3, 4, 5), true, ((mkRat (139237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [100, 33, 69, 8, 74, 31, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (126641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 106, 66, 11, 13, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (231603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [50, 108, 70, 11, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (195547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 75, 19, 74, 79, 99, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (73403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 86, 74, 16, 103, 105], ⟨areaIndex (4, 6, 9), true, ((mkRat (72859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [95, 107, 18, 11, 10, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (54453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [95, 107, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (64321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [95, 107, 18, 11, 14, 86], ⟨areaIndex (0, 5, 8), true, ((mkRat (153761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [95, 107, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (319069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [95, 107, 18, 11, 16, 103, 111], ⟨areaIndex (4, 5, 6), true, ((mkRat (130609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 101, 24, 22, 89, 91], ⟨areaIndex (0, 1, 6), true, ((mkRat (28633) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 116, 26, 24, 54, 115], ⟨areaIndex (3, 4, 6), false, ((mkRat (116137) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 88, 75, 36, 0, 91, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (471087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 109], ⟨areaIndex (0, 1, 2), true, ((mkRat (381547) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 117], ⟨areaIndex (0, 1, 4), true, ((mkRat (75133) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [84, 8, 112], ⟨areaIndex (0, 2, 4), true, ((mkRat (7288) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (312641) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [101, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (46191) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [102, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (15131) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (166403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [14, 121, 79, 0, 48], ⟨areaIndex (0, 1, 8), true, ((mkRat (449323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [11, 3, 0, 113, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (98181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 67, 12, 113, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (130271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 121, 24, 120, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (14729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 95], ⟨areaIndex (2, 3, 4), true, ((mkRat (32663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 123, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (99667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [124, 16, 24, 122, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (39161) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [126, 121, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (4408) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [126, 121, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (177253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [131, 25, 126, 124, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (26579) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 6 8), [22, 135, 28, 122, 125, 16, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (152849) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 103, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (39097) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [126, 8, 135, 29, 14, 138, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (2776) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [81, 36, 41, 10, 19, 126, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (256201) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [121, 39, 25, 123, 127, 36, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (4727) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 126, 19, 135, 132, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (80141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 128], ⟨areaIndex (0, 1, 2), true, ((mkRat (191181) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 100, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (399869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 130], ⟨areaIndex (0, 1, 4), true, ((mkRat (37979) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [138, 8, 112], ⟨areaIndex (0, 2, 4), true, ((mkRat (292) 625))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [139, 8, 114], ⟨areaIndex (0, 2, 8), true, ((mkRat (16977) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [118, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (534569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (243319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 95], ⟨areaIndex (0, 4, 9), true, ((mkRat (43017) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [132, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (566053) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [133, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (76361) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [137, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (245849) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 132, 142], ⟨areaIndex (3, 4, 7), true, ((mkRat (352949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 130, 144, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (169073) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 130, 146, 152], ⟨areaIndex (2, 4, 6), true, ((mkRat (198861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 130, 147, 153, 136], ⟨areaIndex (2, 6, 8), true, ((mkRat (17793) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 130, 10, 134], ⟨areaIndex (3, 4, 6), true, ((mkRat (278317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 130, 123, 141, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (158093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 67, 130, 135, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (2933) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [155, 33, 129, 8, 123, 31, 159], ⟨areaIndex (3, 5, 9), true, ((mkRat (26431) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 132, 19, 123, 135, 126, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (78373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 140, 123, 16, 158, 160], ⟨areaIndex (4, 6, 9), true, ((mkRat (151641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [151, 161, 18, 11, 0, 119], ⟨areaIndex (0, 1, 5), true, ((mkRat (12331) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [151, 161, 18, 11, 10, 150], ⟨areaIndex (0, 4, 5), true, ((mkRat (109773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [151, 161, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (1293) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [151, 161, 18, 11, 14, 140], ⟨areaIndex (0, 5, 8), true, ((mkRat (156113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [151, 161, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (318219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [151, 161, 18, 11, 16, 158, 163], ⟨areaIndex (4, 5, 6), true, ((mkRat (133081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 156, 24, 22, 143, 145], ⟨areaIndex (0, 1, 6), true, ((mkRat (118543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 169, 26, 24, 54, 168], ⟨areaIndex (3, 4, 6), false, ((mkRat (463061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 142, 132, 36, 0, 145, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (484983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 164], ⟨areaIndex (0, 1, 2), true, ((mkRat (5989) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 170], ⟨areaIndex (0, 1, 4), true, ((mkRat (304543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [138, 8, 165], ⟨areaIndex (0, 2, 4), true, ((mkRat (234467) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [161, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (63631) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [156, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (384861) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [157, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (27093) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (171373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 172, 0, 18, 151], ⟨areaIndex (0, 1, 5), true, ((mkRat (199579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 148, 149, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (167247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 181, 148, 166, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (132101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 174, 24, 173, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (118827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 134, 176, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (162387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 151], ⟨areaIndex (2, 3, 4), true, ((mkRat (3283) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 176, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (100213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [177, 16, 24, 175, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (199983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [179, 174, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (288789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [179, 174, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (362897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [185, 25, 179, 177, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (141557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 149, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (209109) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 158, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (19671) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [179, 8, 189, 29, 14, 192, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (180121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [191, 36, 41, 10, 19, 179, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (25823) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 179, 19, 189, 186, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (162367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 180], ⟨areaIndex (0, 1, 2), true, ((mkRat (385579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 155, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (39717) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 183], ⟨areaIndex (0, 1, 4), true, ((mkRat (304827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [192, 8, 165], ⟨areaIndex (0, 2, 4), true, ((mkRat (234957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [193, 8, 167], ⟨areaIndex (0, 2, 8), true, ((mkRat (214617) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [171, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (67007) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [154, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (500347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 151], ⟨areaIndex (0, 4, 9), true, ((mkRat (54133) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [186, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (565507) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [187, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (385983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 186, 195], ⟨areaIndex (3, 4, 7), true, ((mkRat (17779) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 183, 197, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (168757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 183, 199, 205], ⟨areaIndex (2, 4, 6), true, ((mkRat (8019) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 183, 200, 178, 190], ⟨areaIndex (2, 6, 8), true, ((mkRat (75589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 183, 10, 188], ⟨areaIndex (3, 4, 6), true, ((mkRat (279881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 183, 176, 184, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (16199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 181, 183, 189, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (1181) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [207, 33, 182, 8, 176, 31, 211], ⟨areaIndex (3, 5, 9), true, ((mkRat (33381) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 186, 19, 176, 189, 179, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (159261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 194, 176, 16, 210, 212], ⟨areaIndex (4, 6, 9), true, ((mkRat (76439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [204, 213, 18, 11, 0, 172], ⟨areaIndex (0, 1, 5), true, ((mkRat (49943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [204, 213, 18, 11, 10, 203], ⟨areaIndex (0, 4, 5), true, ((mkRat (220233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [204, 213, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (5177) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [204, 213, 18, 11, 14, 194], ⟨areaIndex (0, 5, 8), true, ((mkRat (78299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [204, 213, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (127223) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [204, 213, 18, 11, 16, 210, 215], ⟨areaIndex (4, 5, 6), true, ((mkRat (6679) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 208, 24, 22, 196, 198], ⟨areaIndex (0, 1, 6), true, ((mkRat (11927) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 221, 26, 24, 54, 220], ⟨areaIndex (3, 4, 6), false, ((mkRat (462773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 195, 186, 36, 0, 198, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (97437) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 216], ⟨areaIndex (0, 1, 2), true, ((mkRat (96443) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 222], ⟨areaIndex (0, 1, 4), true, ((mkRat (30527) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [192, 8, 217], ⟨areaIndex (0, 2, 4), true, ((mkRat (470601) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [213, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (79881) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [208, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (15459) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [209, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (112789) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (345261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [13, 226, 202, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (297217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 224, 0, 18, 204], ⟨areaIndex (0, 1, 5), true, ((mkRat (100067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 201, 202, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (34281) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 234, 201, 218, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (66731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 226, 24, 225, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (5969) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 204], ⟨areaIndex (2, 3, 4), true, ((mkRat (164309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 228, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (100349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [229, 16, 24, 227, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (200751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 226, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (145173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 226, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (364853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [237, 25, 231, 229, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (286077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 202, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (211537) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 210, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (157561) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [231, 8, 241, 29, 14, 244, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (180687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [243, 36, 41, 10, 19, 231, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (51821) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [229, 39, 25, 31, 230, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (166123) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 231, 19, 241, 238, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (81439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 233], ⟨areaIndex (0, 1, 2), true, ((mkRat (193067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 207, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (198269) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 236], ⟨areaIndex (0, 1, 4), true, ((mkRat (15269) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [244, 8, 217], ⟨areaIndex (0, 2, 4), true, ((mkRat (235397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [245, 8, 219], ⟨areaIndex (0, 2, 8), true, ((mkRat (86057) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [223, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (67043) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [206, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (251489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 204], ⟨areaIndex (0, 4, 9), true, ((mkRat (43361) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [238, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (565371) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [239, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (386751) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 238, 248], ⟨areaIndex (3, 4, 7), true, ((mkRat (356227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 236, 250, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (168683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 236, 252, 258], ⟨areaIndex (2, 4, 6), true, ((mkRat (200861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 236, 253, 230, 242], ⟨areaIndex (2, 6, 8), true, ((mkRat (384939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 236, 10, 240], ⟨areaIndex (3, 4, 6), true, ((mkRat (56049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 236, 228, 247, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (32637) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 234, 236, 241, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (59141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [260, 33, 235, 8, 228, 31, 264], ⟨areaIndex (3, 5, 9), true, ((mkRat (16737) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 238, 19, 228, 241, 231, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (39969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 246, 228, 16, 263, 265], ⟨areaIndex (4, 6, 9), true, ((mkRat (153251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [257, 266, 18, 11, 0, 224], ⟨areaIndex (0, 1, 5), true, ((mkRat (100091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [257, 266, 18, 11, 10, 256], ⟨areaIndex (0, 4, 5), true, ((mkRat (27547) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [257, 266, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (8091) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [257, 266, 18, 11, 14, 246], ⟨areaIndex (0, 5, 8), true, ((mkRat (156779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [257, 266, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (127207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [257, 266, 18, 11, 16, 263, 268], ⟨areaIndex (4, 5, 6), true, ((mkRat (133711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 261, 24, 22, 249, 251], ⟨areaIndex (0, 1, 6), true, ((mkRat (59731) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 274, 26, 24, 54, 273], ⟨areaIndex (3, 4, 6), false, ((mkRat (4627) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 248, 238, 36, 0, 251, 232], ⟨areaIndex (0, 1, 9), true, ((mkRat (244111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 269], ⟨areaIndex (0, 1, 2), true, ((mkRat (193091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 275], ⟨areaIndex (0, 1, 4), true, ((mkRat (152731) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [244, 8, 270], ⟨areaIndex (0, 2, 4), true, ((mkRat (470937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [266, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (39987) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [261, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (386861) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [262, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (570939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (86469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [13, 279, 255, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (596549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 277, 0, 18, 257], ⟨areaIndex (0, 1, 5), true, ((mkRat (200353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 254, 255, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (86103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 287, 254, 271, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (133729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 279, 24, 278, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (29871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 257], ⟨areaIndex (2, 3, 4), true, ((mkRat (41087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 281, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (50193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [282, 16, 24, 280, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (5023) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [284, 279, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (58147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [284, 279, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (182671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [290, 25, 284, 282, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (143399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 255, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (212003) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 263, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (78803) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [284, 8, 294, 29, 14, 297, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (7233) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [296, 36, 41, 10, 19, 284, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (259297) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [282, 39, 25, 31, 283, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (83649) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 284, 19, 294, 291, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (32601) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 286], ⟨areaIndex (0, 1, 2), true, ((mkRat (386353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 260, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (39639) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 289], ⟨areaIndex (0, 1, 4), true, ((mkRat (76371) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [297, 8, 270], ⟨areaIndex (0, 2, 4), true, ((mkRat (235491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [298, 8, 272], ⟨areaIndex (0, 2, 8), true, ((mkRat (107651) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [276, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (536417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [259, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (4029) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 257], ⟨areaIndex (0, 4, 9), true, ((mkRat (216873) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [291, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (282667) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [292, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (9673) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 291, 301], ⟨areaIndex (3, 4, 7), true, ((mkRat (356391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 289, 303, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (674663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 289, 305, 311], ⟨areaIndex (2, 4, 6), true, ((mkRat (40189) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 289, 306, 283, 295], ⟨areaIndex (2, 6, 8), true, ((mkRat (77407) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 289, 10, 293], ⟨areaIndex (3, 4, 6), true, ((mkRat (280337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 289, 281, 300, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (40887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 287, 289, 294, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (118327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [313, 33, 288, 8, 281, 31, 317], ⟨areaIndex (3, 5, 9), true, ((mkRat (134001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 291, 19, 281, 294, 284, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (160029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 299, 281, 16, 316, 318], ⟨areaIndex (4, 6, 9), true, ((mkRat (7667) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [310, 319, 18, 11, 0, 277], ⟨areaIndex (0, 1, 5), true, ((mkRat (100183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [310, 319, 18, 11, 10, 309], ⟨areaIndex (0, 4, 5), true, ((mkRat (220413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [310, 319, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (25893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [310, 319, 18, 11, 14, 299], ⟨areaIndex (0, 5, 8), true, ((mkRat (156821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [310, 319, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (636013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [310, 319, 18, 11, 16, 316, 321], ⟨areaIndex (4, 5, 6), true, ((mkRat (133743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 314, 24, 22, 302, 304], ⟨areaIndex (0, 1, 6), true, ((mkRat (119517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 327, 26, 24, 54, 326], ⟨areaIndex (3, 4, 6), false, ((mkRat (462681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 301, 291, 36, 0, 304, 285], ⟨areaIndex (0, 1, 9), true, ((mkRat (488753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 322], ⟨areaIndex (0, 1, 2), true, ((mkRat (193183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 328], ⟨areaIndex (0, 1, 4), true, ((mkRat (305517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [297, 8, 323], ⟨areaIndex (0, 2, 4), true, ((mkRat (471019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [319, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (320001) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [314, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (77389) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [315, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (114607) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 320], ⟨areaIndex (3, 4, 8), true, ((mkRat (346029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [13, 332, 308, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (23883) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 330, 0, 18, 310], ⟨areaIndex (0, 1, 5), true, ((mkRat (200453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 307, 308, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (43101) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 340, 307, 324, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (133797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 332, 24, 331, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (4781) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 310], ⟨areaIndex (2, 3, 4), true, ((mkRat (164359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 334, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (25099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [335, 16, 24, 333, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (200959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [337, 332, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (72709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [337, 332, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (91367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [343, 25, 337, 335, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (28697) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 308, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (106059) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 316, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (157617) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [337, 8, 347, 29, 14, 350, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (180859) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [349, 36, 41, 10, 19, 337, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (16209) 62500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [335, 39, 25, 31, 336, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (33529) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 337, 19, 347, 344, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (81519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 339], ⟨areaIndex (0, 1, 2), true, ((mkRat (386453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 313, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (792711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 342], ⟨areaIndex (0, 1, 4), true, ((mkRat (12221) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [350, 8, 323], ⟨areaIndex (0, 2, 4), true, ((mkRat (47103) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [351, 8, 325], ⟨areaIndex (0, 2, 8), true, ((mkRat (10767) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [329, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (134109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [312, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (503789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 310], ⟨areaIndex (0, 4, 9), true, ((mkRat (433783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [344, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (141331) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [345, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (386959) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 344, 354], ⟨areaIndex (3, 4, 7), true, ((mkRat (178217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 342, 356, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (674647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 342, 358, 364], ⟨areaIndex (2, 4, 6), true, ((mkRat (40193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 342, 359, 336, 348], ⟨areaIndex (2, 6, 8), true, ((mkRat (77527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 342, 10, 346], ⟨areaIndex (3, 4, 6), true, ((mkRat (7009) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 342, 334, 353, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (81827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 340, 342, 347, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (118339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [366, 33, 341, 8, 334, 31, 370], ⟨areaIndex (3, 5, 9), true, ((mkRat (134031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 344, 19, 334, 347, 337, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (40017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 352, 334, 16, 369, 371], ⟨areaIndex (4, 6, 9), true, ((mkRat (153363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [363, 372, 18, 11, 0, 330], ⟨areaIndex (0, 1, 5), true, ((mkRat (200457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [363, 372, 18, 11, 10, 362], ⟨areaIndex (0, 4, 5), true, ((mkRat (220423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [363, 372, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (129467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [363, 372, 18, 11, 14, 352], ⟨areaIndex (0, 5, 8), true, ((mkRat (4901) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [363, 372, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (636007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [363, 372, 18, 11, 16, 369, 374], ⟨areaIndex (4, 5, 6), true, ((mkRat (16719) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 367, 24, 22, 355, 357], ⟨areaIndex (0, 1, 6), true, ((mkRat (59771) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 380, 26, 24, 54, 379], ⟨areaIndex (3, 4, 6), false, ((mkRat (115669) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 354, 344, 36, 0, 357, 338], ⟨areaIndex (0, 1, 9), true, ((mkRat (244447) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 375], ⟨areaIndex (0, 1, 2), true, ((mkRat (386457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 381], ⟨areaIndex (0, 1, 4), true, ((mkRat (152771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [350, 8, 376], ⟨areaIndex (0, 2, 4), true, ((mkRat (1472) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [372, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (320031) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [367, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (77393) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [368, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (114727) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 373], ⟨areaIndex (3, 4, 8), true, ((mkRat (86517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [13, 385, 361, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (18663) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 383, 0, 18, 363], ⟨areaIndex (0, 1, 5), true, ((mkRat (1253) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 360, 361, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (86227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 393, 360, 377, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (133813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 385, 24, 384, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (23909) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 363], ⟨areaIndex (2, 3, 4), true, ((mkRat (82181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 387, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (100399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [388, 16, 24, 386, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (200969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [390, 385, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (290867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [390, 385, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (91377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [396, 25, 390, 388, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (71753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 361, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (212147) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 369, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (7881) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [390, 8, 400, 29, 14, 403, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (180869) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [402, 36, 41, 10, 19, 390, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (64839) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [388, 39, 25, 31, 389, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (2621) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 390, 19, 400, 397, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (163047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 392], ⟨areaIndex (0, 1, 2), true, ((mkRat (4831) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 366, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (158539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 395], ⟨areaIndex (0, 1, 4), true, ((mkRat (61109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [403, 8, 376], ⟨areaIndex (0, 2, 4), true, ((mkRat (471043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [404, 8, 378], ⟨areaIndex (0, 2, 8), true, ((mkRat (430701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [382, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (536441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [365, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (62979) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 363], ⟨areaIndex (0, 4, 9), true, ((mkRat (433793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [397, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (565321) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [398, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (386969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 397, 407], ⟨areaIndex (3, 4, 7), true, ((mkRat (178223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 395, 409, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (674643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 395, 411, 417], ⟨areaIndex (2, 4, 6), true, ((mkRat (20097) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 395, 412, 389, 401], ⟨areaIndex (2, 6, 8), true, ((mkRat (387803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 395, 10, 399], ⟨areaIndex (3, 4, 6), true, ((mkRat (280367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 395, 387, 406, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (40921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 393, 395, 400, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (118343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [419, 33, 394, 8, 387, 31, 423], ⟨areaIndex (3, 5, 9), true, ((mkRat (3351) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 397, 19, 387, 400, 390, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (160079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 405, 387, 16, 422, 424], ⟨areaIndex (4, 6, 9), true, ((mkRat (153369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [416, 425, 18, 11, 0, 383], ⟨areaIndex (0, 1, 5), true, ((mkRat (200481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [416, 425, 18, 11, 10, 415], ⟨areaIndex (0, 4, 5), true, ((mkRat (110213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [416, 425, 18, 11, 13, 19], ⟨areaIndex (0, 5, 7), true, ((mkRat (32367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [416, 425, 18, 11, 14, 405], ⟨areaIndex (0, 5, 8), true, ((mkRat (78417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [416, 425, 18, 11, 48, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (127201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [416, 425, 18, 11, 16, 422, 427], ⟨areaIndex (4, 5, 6), true, ((mkRat (66877) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 420, 24, 22, 408, 410], ⟨areaIndex (0, 1, 6), true, ((mkRat (2391) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 4, true⟩, [56, 433, 26, 24, 54, 432], ⟨areaIndex (3, 4, 6), false, ((mkRat (231337) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 407, 397, 36, 0, 410, 391], ⟨areaIndex (0, 1, 9), true, ((mkRat (61117) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [21, 8, 428], ⟨areaIndex (0, 1, 2), true, ((mkRat (386481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 434], ⟨areaIndex (0, 1, 4), true, ((mkRat (6111) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [403, 8, 429], ⟨areaIndex (0, 2, 4), true, ((mkRat (235523) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [425, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (8001) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [420, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (38697) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [421, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (573803) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 426], ⟨areaIndex (3, 4, 8), true, ((mkRat (346079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [13, 438, 414, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (298627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 436, 0, 18, 416], ⟨areaIndex (0, 1, 5), true, ((mkRat (25061) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 413, 414, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (172467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 446, 413, 430, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (66909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 438, 24, 437, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (119551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 10, 36, 6, 416], ⟨areaIndex (2, 3, 4), true, ((mkRat (164363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 440, 39, 13, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (251) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [441, 16, 24, 439, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (200971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [443, 438, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (290877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [443, 438, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (4569) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [449, 25, 443, 441, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (17939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 414, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (42431) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [10, 33, 422, 8, 16, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (157621) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [443, 8, 453, 29, 14, 456, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (22609) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [455, 36, 41, 10, 19, 443, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (1621) 6250))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [441, 39, 25, 31, 442, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (41943) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 443, 19, 453, 450, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (3261) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 8, 445], ⟨areaIndex (0, 1, 2), true, ((mkRat (48311) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [22, 419, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (792691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 448], ⟨areaIndex (0, 1, 4), true, ((mkRat (305551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [456, 8, 429], ⟨areaIndex (0, 2, 4), true, ((mkRat (471047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [457, 8, 431], ⟨areaIndex (0, 2, 8), true, ((mkRat (215353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [435, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (536443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [418, 10, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (125961) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 10, 416], ⟨areaIndex (0, 4, 9), true, ((mkRat (108449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [450, 50, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (14133) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [451, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (386971) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 450, 460], ⟨areaIndex (3, 4, 7), true, ((mkRat (7129) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 24, 16, 448, 462, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (337321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 24, 16, 448, 464, 470], ⟨areaIndex (2, 4, 6), true, ((mkRat (50243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 8, false⟩, [42, 24, 16, 448, 465, 442, 454], ⟨areaIndex (2, 6, 8), true, ((mkRat (7757) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 24, 16, 448, 10, 452], ⟨areaIndex (3, 4, 6), true, ((mkRat (28037) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 448, 440, 459, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (163693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [43, 27, 446, 448, 453, 25, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (14793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [472, 33, 447, 8, 10, 449, 475], ⟨areaIndex (3, 4, 5), true, ((mkRat (141303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [472, 33, 447, 8, 440, 31, 476], ⟨areaIndex (3, 5, 9), true, ((mkRat (67021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 478, 429, 11, 13, 471], ⟨areaIndex (3, 5, 7), true, ((mkRat (118103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 450, 19, 440, 453, 443, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (160083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 6, false⟩, [51, 39, 458, 440, 16, 475, 477], ⟨areaIndex (4, 6, 9), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [469, 479, 18, 11, 10, 468], ⟨areaIndex (0, 4, 5), true, ((mkRat (220427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 6, false⟩, [469, 479, 18, 11, 16, 475, 482], ⟨areaIndex (4, 5, 6), true, ((mkRat (26751) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [53, 473, 24, 22, 461, 463], ⟨areaIndex (0, 1, 6), true, ((mkRat (1868) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [58, 460, 450, 36, 0, 463, 444], ⟨areaIndex (0, 1, 9), true, ((mkRat (488949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [24, 16, 485], ⟨areaIndex (0, 1, 4), true, ((mkRat (19097) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [479, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (160021) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [473, 22, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (96743) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [474, 22, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (11477) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [484, 24, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (63951) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 481], ⟨areaIndex (3, 4, 8), true, ((mkRat (346083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [11, 486, 0, 18, 469], ⟨areaIndex (0, 1, 5), true, ((mkRat (200491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [13, 16, 466, 467, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (172471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [11, 494, 466, 430, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (6691) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [22, 487, 24, 461, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (119553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [492, 487, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (909) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [492, 487, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (365523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 487, 25, 467, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (115231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 467, 40, 13, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (212157) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [471, 8, 467, 29, 13, 456, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (195119) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [500, 36, 41, 10, 19, 492, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (259361) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [489, 39, 25, 31, 490, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (167779) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 460, 497, 19, 487, 450, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (182059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [24, 16, 496], ⟨areaIndex (0, 1, 4), true, ((mkRat (305553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [501, 8, 430], ⟨areaIndex (0, 2, 7), true, ((mkRat (417587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [42, 24, 16, 496, 488, 503, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (32739) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 7, 9, true⟩, [42, 24, 16, 496, 19, 504, 460], ⟨areaIndex (6, 7, 9), true, ((mkRat (16869) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [472, 33, 495, 8, 488, 31, 507], ⟨areaIndex (3, 5, 9), true, ((mkRat (134043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 450, 19, 488, 498, 492, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (40021) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [51, 39, 502, 488, 0, 55], ⟨areaIndex (1, 3, 9), false, ((mkRat (22003) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [51, 39, 502, 488, 505, 497, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (42171) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [509, 11, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (320043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 510], ⟨areaIndex (3, 4, 8), true, ((mkRat (86521) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [514, 505, 25, 10, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (14621) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 41, 514, 19, 515, 450, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (163051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 450, 516], ⟨areaIndex (3, 4, 7), true, ((mkRat (356451) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 506 (0, 2, 7) true, [((mkRat (-417587) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 13 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 505 (0, 1, 4) false, [((mkRat (-305553) 1000000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 30 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 517 (3, 4, 7) false, [((mkRat (-1356451) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 514 (3, 4, 8) false, [((mkRat (-336521) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 499 (1, 4, 7) false, [((mkRat (-115231) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 493 (0, 1, 5) false, [((mkRat (-200491) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 480 (3, 5, 7) false, [((mkRat (-118103) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 491 (1, 4, 5) false, [((mkRat (-63951) 200000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 22 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 24 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 496 (0, 1, 6) false, [((mkRat (-119553) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 510 (4, 8, 9) false, [((mkRat (-40021) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 516 (4, 7, 9) false, [((mkRat (-163051) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 483 (0, 4, 5) false, [((mkRat (-220427) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 430 (0, 5, 7) true, [((mkRat (-32367) 250000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 504 (1, 7, 9) false, [((mkRat (-182059) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 508 (6, 7, 9) false, [((mkRat (-16869) 125000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 26 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (4107) 10000), (mkRat (5527) 10000)), ⟨.record 36, (mkRat (93) 1000)⟩, ⟨.record 512, (mkRat (42171) 250000)⟩, ⟨.record 505, (mkRat (305553) 1000000)⟩, ⟨.record 513, (mkRat (320043) 1000000)⟩, ⟨.record 511, (mkRat (22003) 50000)⟩, ⟨.record 0, (mkRat (364889) 500000)⟩, ⟨.record 44, (mkRat (852061) 1000000)⟩⟩, true, ⟨.record 469, (mkRat (14133) 25000)⟩⟩, [((mkRat (-104326489) 100000000), [0]), ((mkRat (160858489) 100000000), [0, 12])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 41 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (101097) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (24833) 50000))⟩,
    ⟨2, 2, false, ((mkRat (180797) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (776081) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (769561) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (305553) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (113827) 125000))⟩,
    ⟨5, 8, true, ((mkRat (82509) 100000))⟩,
    ⟨6, 10, true, ((mkRat (2158) 3125))⟩,
    ⟨6, 11, true, ((mkRat (762187) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (418239) 500000))⟩,
    ⟨7, 10, true, ((mkRat (720881) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (233471) 250000))⟩,
    ⟨8, 0, false, ((mkRat (956341) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (871999) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (229921) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (683457) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (339399) 500000))⟩,
    ⟨13, 5, false, ((mkRat (22387) 62500))⟩,
    ⟨14, 6, true, ((mkRat (7693) 62500))⟩,
    ⟨14, 7, true, ((mkRat (3931) 6250))⟩,
    ⟨15, 7, false, ((mkRat (705983) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (68551) 500000))⟩,
    ⟨17, 13, false, ((mkRat (179631) 250000))⟩,
    ⟨18, 12, true, ((mkRat (313233) 500000))⟩,
    ⟨18, 13, true, ((mkRat (426511) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (344821) 500000))⟩,
    ⟨20, 12, false, ((mkRat (85103) 100000))⟩,
    ⟨21, 5, true, ((mkRat (29061) 250000))⟩,
    ⟨22, 4, true, ((mkRat (51189) 200000))⟩,
    ⟨23, 3, true, ((mkRat (325931) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (18731) 100000))⟩,
    ⟨24, 4, true, ((mkRat (134719) 500000))⟩,
    ⟨25, 13, false, ((mkRat (83461) 125000))⟩,
    ⟨26, 13, false, ((mkRat (164389) 250000))⟩,
    ⟨27, 4, false, ((mkRat (461997) 1000000))⟩,
    ⟨27, 5, false, ((mkRat (45401) 250000))⟩,
    ⟨27, 6, true, ((mkRat (168571) 1000000))⟩,
    ⟨27, 7, true, ((mkRat (132109) 200000))⟩,
    ⟨28, 1, false, ((mkRat (871999) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (424149) 500000))⟩,
    ⟨30, 12, true, ((mkRat (8107) 12500))⟩,
    ⟨0, 1, true, ((mkRat (514389) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (106651) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (83979) 500000))⟩,
    ⟨2, 9, true, ((mkRat (784471) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (70081) 200000))⟩,
    ⟨31, 8, true, ((mkRat (86617) 100000))⟩,
    ⟨31, 10, false, ((mkRat (872573) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (434157) 500000))⟩,
    ⟨6, 10, true, ((mkRat (147561) 200000))⟩,
    ⟨7, 9, false, ((mkRat (821897) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (781901) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (481133) 500000))⟩,
    ⟨9, 0, false, ((mkRat (847219) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (825947) 1000000))⟩,
    ⟨14, 1, false, ((mkRat (804469) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (670129) 1000000))⟩,
    ⟨15, 0, true, ((mkRat (409471) 500000))⟩,
    ⟨15, 3, true, ((mkRat (387619) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (178869) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (67383) 100000))⟩,
    ⟨32, 8, true, ((mkRat (893953) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (726463) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (118959) 250000))⟩,
    ⟨19, 13, false, ((mkRat (127039) 200000))⟩,
    ⟨20, 12, false, ((mkRat (843237) 1000000))⟩,
    ⟨21, 5, true, ((mkRat (24347) 200000))⟩],
    [((mkRat (409471) 500000), (mkRat (825947) 1000000)), ((mkRat (514389) 1000000), (mkRat (804469) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (387619) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (24347) 200000), (mkRat (45401) 250000)), ((mkRat (178869) 1000000), (mkRat (18731) 100000)), ((mkRat (670129) 1000000), (mkRat (67383) 100000)), ((mkRat (893953) 1000000), 1), ((mkRat (784471) 1000000), (mkRat (821897) 1000000)), ((mkRat (781901) 1000000), (mkRat (872573) 1000000)), ((mkRat (481133) 500000), 1), ((mkRat (726463) 1000000), (mkRat (843237) 1000000)), ((mkRat (118959) 250000), (mkRat (127039) 200000))]⟩⟩

def bittt_node_rpmmpmpppmEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmpppmStage0, 23⟩

def bittt_node_rpmmpmpppmStage0Input : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]

def bittt_node_rpmmpmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmpppmStage0SignData1 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmpppmStage0Facts1 : List SFact := bittt_node_rpmmpmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts0
theorem bittt_node_rpmmpmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts0 bittt_node_rpmmpmpppmStage0SignData1 = some bittt_node_rpmmpmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0SignData2 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmpppmStage0Facts2 : List SFact := bittt_node_rpmmpmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts1
theorem bittt_node_rpmmpmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts1 bittt_node_rpmmpmpppmStage0SignData2 = some bittt_node_rpmmpmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0SignData3 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmpppmStage0Facts3 : List SFact := bittt_node_rpmmpmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts2
theorem bittt_node_rpmmpmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts2 bittt_node_rpmmpmpppmStage0SignData3 = some bittt_node_rpmmpmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0SignData4 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmpppmStage0Facts4 : List SFact := bittt_node_rpmmpmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts3
theorem bittt_node_rpmmpmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts3 bittt_node_rpmmpmpppmStage0SignData4 = some bittt_node_rpmmpmpppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0SignData5 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 32).take 8
def bittt_node_rpmmpmpppmStage0Facts5 : List SFact := bittt_node_rpmmpmpppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts4
theorem bittt_node_rpmmpmpppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts4 bittt_node_rpmmpmpppmStage0SignData5 = some bittt_node_rpmmpmpppmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0SignData6 : List SignStep := (bittt_node_rpmmpmpppmStage0.signs.drop 40).take 3
def bittt_node_rpmmpmpppmStage0Facts6 : List SFact := bittt_node_rpmmpmpppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppmStage0Facts5
theorem bittt_node_rpmmpmpppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts5 bittt_node_rpmmpmpppmStage0SignData6 = some bittt_node_rpmmpmpppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts0 bittt_node_rpmmpmpppmStage0.signs = some bittt_node_rpmmpmpppmStage0Facts6 := by
  let chunks := bittt_node_rpmmpmpppmStage0SignData1 ++ (bittt_node_rpmmpmpppmStage0SignData2 ++ (bittt_node_rpmmpmpppmStage0SignData3 ++ (bittt_node_rpmmpmpppmStage0SignData4 ++ (bittt_node_rpmmpmpppmStage0SignData5 ++ (bittt_node_rpmmpmpppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts0 steps = some bittt_node_rpmmpmpppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmpppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmpppmStage0Signs4_checked (replaySigns_compose bittt_node_rpmmpmpppmStage0Signs5_checked (bittt_node_rpmmpmpppmStage0Signs6_checked))))))

theorem bittt_node_rpmmpmpppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Seeds_checked : bittt_node_rpmmpmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppmStage0Seeds0_checked, bittt_node_rpmmpmpppmStage0Seeds1_checked, bittt_node_rpmmpmpppmStage0Seeds2_checked, bittt_node_rpmmpmpppmStage0Seeds3_checked, bittt_node_rpmmpmpppmStage0Seeds4_checked, bittt_node_rpmmpmpppmStage0Seeds5_checked, bittt_node_rpmmpmpppmStage0Seeds6_checked, bittt_node_rpmmpmpppmStage0Seeds7_checked]

def bittt_node_rpmmpmpppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (364889) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (3239849431) 20000000000))⟩,
    ⟨17, true, ((mkRat (296255933323) 500000000000))⟩,
    ⟨18, true, ((mkRat (54781150459) 125000000000))⟩,
    ⟨19, true, ((mkRat (98778006523) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (206961) 500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (28316162697) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (132785839443) 250000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5975912651) 12500000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (55386053937) 250000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (10751327461) 100000000000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (52517466229) 200000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (49631) 125000))⟩,
    ⟨17, false, (1)⟩,
    ⟨19, false, ((mkRat (852061) 1000000))⟩,
    ⟨24, false, ((mkRat (229977) 250000))⟩,
    ⟨26, false, ((mkRat (17618307993) 25000000000))⟩,
    ⟨27, false, ((mkRat (19336236183) 25000000000))⟩,
    ⟨34, false, ((mkRat (242667594079) 250000000000))⟩,
    ⟨36, false, ((mkRat (37746238339) 50000000000))⟩,
    ⟨37, false, ((mkRat (189679798203) 250000000000))⟩,
    ⟨38, false, ((mkRat (58706039499) 62500000000))⟩,
    ⟨48, false, ((mkRat (653242356841) 1000000000000))⟩,
    ⟨124, false, ((mkRat (13458406873) 25000000000))⟩,
    ⟨134, false, ((mkRat (32490230957) 62500000000))⟩,
    ⟨138, false, ((mkRat (204969461927) 250000000000))⟩,
    ⟨145, false, ((mkRat (215441261807) 500000000000))⟩,
    ⟨248, false, ((mkRat (584131) 1000000))⟩,
    ⟨347, false, ((mkRat (262539782197) 500000000000))⟩,
    ⟨12, true, ((mkRat (43499) 125000))⟩,
    ⟨16, false, ((mkRat (26381) 125000))⟩,
    ⟨39, false, ((mkRat (7159) 12500))⟩,
    ⟨124, true, ((mkRat (293513) 1000000))⟩,
    ⟨128, true, ((mkRat (448587) 1000000))⟩,
    ⟨15, true, ((mkRat (182663) 1000000))⟩,
    ⟨49, true, ((mkRat (222221) 1000000))⟩,
    ⟨45, true, ((mkRat (91611) 500000))⟩,
    ⟨67, true, ((mkRat (32809) 100000))⟩,
    ⟨69, true, ((mkRat (18541) 125000))⟩,
    ⟨56, true, ((mkRat (55167) 500000))⟩,
    ⟨57, true, ((mkRat (25559) 200000))⟩,
    ⟨58, true, ((mkRat (25559) 200000))⟩,
    ⟨16, true, ((mkRat (21663) 200000))⟩,
    ⟨234, true, ((mkRat (162239) 1000000))⟩,
    ⟨39, true, ((mkRat (141703) 500000))⟩,
    ⟨379, true, ((mkRat (96773) 1000000))⟩,
    ⟨246, true, ((mkRat (165701) 1000000))⟩,
    ⟨346, true, ((mkRat (26413) 100000))⟩,
    ⟨134, true, ((mkRat (248161) 1000000))⟩,
    ⟨48, true, ((mkRat (311843) 1000000))⟩,
    ⟨248, true, ((mkRat (23319) 125000))⟩,
    ⟨78, true, ((mkRat (25949) 125000))⟩,
    ⟨268, true, ((mkRat (137533) 500000))⟩,
    ⟨489, true, ((mkRat (118243) 1000000))⟩,
    ⟨245, true, ((mkRat (7781) 50000))⟩,
    ⟨258, true, ((mkRat (2623) 15625))⟩,
    ⟨89, true, ((mkRat (246671) 1000000))⟩,
    ⟨139, true, ((mkRat (7123) 50000))⟩,
    ⟨479, true, ((mkRat (149467) 1000000))⟩,
    ⟨12, true, ((mkRat (368663) 1000000))⟩,
    ⟨12, false, ((mkRat (822781) 1000000))⟩,
    ⟨14, true, ((mkRat (58863) 200000))⟩,
    ⟨24, true, ((mkRat (215921) 500000))⟩,
    ⟨28, true, ((mkRat (388667) 1000000))⟩,
    ⟨49, true, ((mkRat (426397) 1000000))⟩,
    ⟨39, false, ((mkRat (568947) 1000000))⟩,
    ⟨124, true, ((mkRat (351701) 1000000))⟩,
    ⟨128, true, ((mkRat (230533) 500000))⟩,
    ⟨347, true, ((mkRat (8481) 25000))⟩,
    ⟨348, true, ((mkRat (304243) 1000000))⟩,
    ⟨26, false, ((mkRat (68169) 100000))⟩,
    ⟨246, true, ((mkRat (22941) 125000))⟩,
    ⟨268, true, ((mkRat (18637) 62500))⟩,
    ⟨346, true, ((mkRat (67591) 250000))⟩,
    ⟨369, true, ((mkRat (149183) 1000000))⟩,
    ⟨468, true, ((mkRat (14169) 125000))⟩,
    ⟨345, true, ((mkRat (139237) 500000))⟩,
    ⟨359, true, ((mkRat (126641) 1000000))⟩,
    ⟨357, true, ((mkRat (231603) 1000000))⟩,
    ⟨15, true, ((mkRat (195547) 1000000))⟩,
    ⟨489, true, ((mkRat (73403) 500000))⟩,
    ⟨469, true, ((mkRat (72859) 500000))⟩,
    ⟨45, true, ((mkRat (54453) 250000))⟩,
    ⟨57, true, ((mkRat (64321) 500000))⟩,
    ⟨58, true, ((mkRat (153761) 1000000))⟩,
    ⟨345, false, ((mkRat (319069) 500000))⟩,
    ⟨456, true, ((mkRat (130609) 1000000))⟩,
    ⟨16, true, ((mkRat (28633) 250000))⟩,
    ⟨346, false, ((mkRat (116137) 250000))⟩,
    ⟨19, true, ((mkRat (471087) 1000000))⟩,
    ⟨12, true, ((mkRat (381547) 1000000))⟩,
    ⟨14, true, ((mkRat (75133) 250000))⟩,
    ⟨24, true, ((mkRat (7288) 15625))⟩,
    ⟨39, true, ((mkRat (312641) 1000000))⟩,
    ⟨124, true, ((mkRat (46191) 125000))⟩,
    ⟨128, true, ((mkRat (15131) 31250))⟩,
    ⟨348, true, ((mkRat (166403) 500000))⟩,
    ⟨18, true, ((mkRat (449323) 1000000))⟩,
    ⟨15, true, ((mkRat (98181) 500000))⟩,
    ⟨56, true, ((mkRat (130271) 1000000))⟩,
    ⟨16, true, ((mkRat (14729) 125000))⟩,
    ⟨234, true, ((mkRat (32663) 200000))⟩,
    ⟨379, true, ((mkRat (99667) 1000000))⟩,
    ⟨246, true, ((mkRat (39161) 200000))⟩,
    ⟨134, true, ((mkRat (4408) 15625))⟩,
    ⟨48, true, ((mkRat (177253) 500000))⟩,
    ⟨248, true, ((mkRat (26579) 100000))⟩,
    ⟨268, true, ((mkRat (152849) 500000))⟩,
    ⟨245, true, ((mkRat (39097) 250000))⟩,
    ⟨258, true, ((mkRat (2776) 15625))⟩,
    ⟨89, true, ((mkRat (256201) 1000000))⟩,
    ⟨139, true, ((mkRat (4727) 31250))⟩,
    ⟨479, true, ((mkRat (80141) 500000))⟩,
    ⟨12, true, ((mkRat (191181) 500000))⟩,
    ⟨12, false, ((mkRat (399869) 500000))⟩,
    ⟨14, true, ((mkRat (37979) 125000))⟩,
    ⟨24, true, ((mkRat (292) 625))⟩,
    ⟨28, true, ((mkRat (16977) 40000))⟩,
    ⟨36, true, ((mkRat (534569) 1000000))⟩,
    ⟨47, true, ((mkRat (243319) 500000))⟩,
    ⟨49, true, ((mkRat (43017) 100000))⟩,
    ⟨39, false, ((mkRat (566053) 1000000))⟩,
    ⟨124, true, ((mkRat (76361) 200000))⟩,
    ⟨128, true, ((mkRat (245849) 500000))⟩,
    ⟨347, true, ((mkRat (352949) 1000000))⟩,
    ⟨26, false, ((mkRat (169073) 250000))⟩,
    ⟨246, true, ((mkRat (198861) 1000000))⟩,
    ⟨268, true, ((mkRat (17793) 50000))⟩,
    ⟨346, true, ((mkRat (278317) 1000000))⟩,
    ⟨369, true, ((mkRat (158093) 1000000))⟩,
    ⟨468, true, ((mkRat (2933) 25000))⟩,
    ⟨359, true, ((mkRat (26431) 200000))⟩,
    ⟨489, true, ((mkRat (78373) 500000))⟩,
    ⟨469, true, ((mkRat (151641) 1000000))⟩,
    ⟨15, true, ((mkRat (12331) 62500))⟩,
    ⟨45, true, ((mkRat (109773) 500000))⟩,
    ⟨57, true, ((mkRat (1293) 10000))⟩,
    ⟨58, true, ((mkRat (156113) 1000000))⟩,
    ⟨345, false, ((mkRat (318219) 500000))⟩,
    ⟨456, true, ((mkRat (133081) 1000000))⟩,
    ⟨16, true, ((mkRat (118543) 1000000))⟩,
    ⟨346, false, ((mkRat (463061) 1000000))⟩,
    ⟨19, true, ((mkRat (484983) 1000000))⟩,
    ⟨12, true, ((mkRat (5989) 15625))⟩,
    ⟨14, true, ((mkRat (304543) 1000000))⟩,
    ⟨24, true, ((mkRat (234467) 500000))⟩,
    ⟨39, true, ((mkRat (63631) 200000))⟩,
    ⟨124, true, ((mkRat (384861) 1000000))⟩,
    ⟨128, true, ((mkRat (27093) 50000))⟩,
    ⟨348, true, ((mkRat (171373) 500000))⟩,
    ⟨15, true, ((mkRat (199579) 1000000))⟩,
    ⟨67, true, ((mkRat (167247) 500000))⟩,
    ⟨56, true, ((mkRat (132101) 1000000))⟩,
    ⟨16, true, ((mkRat (118827) 1000000))⟩,
    ⟨139, true, ((mkRat (162387) 1000000))⟩,
    ⟨234, true, ((mkRat (3283) 20000))⟩,
    ⟨379, true, ((mkRat (100213) 1000000))⟩,
    ⟨246, true, ((mkRat (199983) 1000000))⟩,
    ⟨134, true, ((mkRat (288789) 1000000))⟩,
    ⟨48, true, ((mkRat (362897) 1000000))⟩,
    ⟨248, true, ((mkRat (141557) 500000))⟩,
    ⟨78, true, ((mkRat (209109) 1000000))⟩,
    ⟨245, true, ((mkRat (19671) 125000))⟩,
    ⟨258, true, ((mkRat (180121) 1000000))⟩,
    ⟨89, true, ((mkRat (25823) 100000))⟩,
    ⟨479, true, ((mkRat (162367) 1000000))⟩,
    ⟨12, true, ((mkRat (385579) 1000000))⟩,
    ⟨12, false, ((mkRat (39717) 50000))⟩,
    ⟨14, true, ((mkRat (304827) 1000000))⟩,
    ⟨24, true, ((mkRat (234957) 500000))⟩,
    ⟨28, true, ((mkRat (214617) 500000))⟩,
    ⟨36, true, ((mkRat (67007) 125000))⟩,
    ⟨47, true, ((mkRat (500347) 1000000))⟩,
    ⟨49, true, ((mkRat (54133) 125000))⟩,
    ⟨39, false, ((mkRat (565507) 1000000))⟩,
    ⟨124, true, ((mkRat (385983) 1000000))⟩,
    ⟨347, true, ((mkRat (17779) 50000))⟩,
    ⟨26, false, ((mkRat (168757) 250000))⟩,
    ⟨246, true, ((mkRat (8019) 40000))⟩,
    ⟨268, true, ((mkRat (75589) 200000))⟩,
    ⟨346, true, ((mkRat (279881) 1000000))⟩,
    ⟨369, true, ((mkRat (16199) 100000))⟩,
    ⟨468, true, ((mkRat (1181) 10000))⟩,
    ⟨359, true, ((mkRat (33381) 250000))⟩,
    ⟨489, true, ((mkRat (159261) 1000000))⟩,
    ⟨469, true, ((mkRat (76439) 500000))⟩,
    ⟨15, true, ((mkRat (49943) 250000))⟩,
    ⟨45, true, ((mkRat (220233) 1000000))⟩,
    ⟨57, true, ((mkRat (5177) 40000))⟩,
    ⟨58, true, ((mkRat (78299) 500000))⟩,
    ⟨345, false, ((mkRat (127223) 200000))⟩,
    ⟨456, true, ((mkRat (6679) 50000))⟩,
    ⟨16, true, ((mkRat (11927) 100000))⟩,
    ⟨346, false, ((mkRat (462773) 1000000))⟩,
    ⟨19, true, ((mkRat (97437) 200000))⟩,
    ⟨12, true, ((mkRat (96443) 250000))⟩,
    ⟨14, true, ((mkRat (30527) 100000))⟩,
    ⟨24, true, ((mkRat (470601) 1000000))⟩,
    ⟨39, true, ((mkRat (79881) 250000))⟩,
    ⟨124, true, ((mkRat (15459) 40000))⟩,
    ⟨128, true, ((mkRat (112789) 200000))⟩,
    ⟨348, true, ((mkRat (345261) 1000000))⟩,
    ⟨17, true, ((mkRat (297217) 500000))⟩,
    ⟨15, true, ((mkRat (100067) 500000))⟩,
    ⟨67, true, ((mkRat (34281) 100000))⟩,
    ⟨56, true, ((mkRat (66731) 500000))⟩,
    ⟨16, true, ((mkRat (5969) 50000))⟩,
    ⟨234, true, ((mkRat (164309) 1000000))⟩,
    ⟨379, true, ((mkRat (100349) 1000000))⟩,
    ⟨246, true, ((mkRat (200751) 1000000))⟩,
    ⟨134, true, ((mkRat (145173) 500000))⟩,
    ⟨48, true, ((mkRat (364853) 1000000))⟩,
    ⟨248, true, ((mkRat (286077) 1000000))⟩,
    ⟨78, true, ((mkRat (211537) 1000000))⟩,
    ⟨245, true, ((mkRat (157561) 1000000))⟩,
    ⟨258, true, ((mkRat (180687) 1000000))⟩,
    ⟨89, true, ((mkRat (51821) 200000))⟩,
    ⟨139, true, ((mkRat (166123) 1000000))⟩,
    ⟨479, true, ((mkRat (81439) 500000))⟩,
    ⟨12, true, ((mkRat (193067) 500000))⟩,
    ⟨12, false, ((mkRat (198269) 250000))⟩,
    ⟨14, true, ((mkRat (15269) 50000))⟩,
    ⟨24, true, ((mkRat (235397) 500000))⟩,
    ⟨28, true, ((mkRat (86057) 200000))⟩,
    ⟨36, true, ((mkRat (67043) 125000))⟩,
    ⟨47, true, ((mkRat (251489) 500000))⟩,
    ⟨49, true, ((mkRat (43361) 100000))⟩,
    ⟨39, false, ((mkRat (565371) 1000000))⟩,
    ⟨124, true, ((mkRat (386751) 1000000))⟩,
    ⟨347, true, ((mkRat (356227) 1000000))⟩,
    ⟨26, false, ((mkRat (168683) 250000))⟩,
    ⟨246, true, ((mkRat (200861) 1000000))⟩,
    ⟨268, true, ((mkRat (384939) 1000000))⟩,
    ⟨346, true, ((mkRat (56049) 200000))⟩,
    ⟨369, true, ((mkRat (32637) 200000))⟩,
    ⟨468, true, ((mkRat (59141) 500000))⟩,
    ⟨359, true, ((mkRat (16737) 125000))⟩,
    ⟨489, true, ((mkRat (39969) 250000))⟩,
    ⟨469, true, ((mkRat (153251) 1000000))⟩,
    ⟨15, true, ((mkRat (100091) 500000))⟩,
    ⟨45, true, ((mkRat (27547) 125000))⟩,
    ⟨57, true, ((mkRat (8091) 62500))⟩,
    ⟨58, true, ((mkRat (156779) 1000000))⟩,
    ⟨345, false, ((mkRat (127207) 200000))⟩,
    ⟨456, true, ((mkRat (133711) 1000000))⟩,
    ⟨16, true, ((mkRat (59731) 500000))⟩,
    ⟨346, false, ((mkRat (4627) 10000))⟩,
    ⟨19, true, ((mkRat (244111) 500000))⟩,
    ⟨12, true, ((mkRat (193091) 500000))⟩,
    ⟨14, true, ((mkRat (152731) 500000))⟩,
    ⟨24, true, ((mkRat (470937) 1000000))⟩,
    ⟨39, true, ((mkRat (39987) 125000))⟩,
    ⟨124, true, ((mkRat (386861) 1000000))⟩,
    ⟨128, true, ((mkRat (570939) 1000000))⟩,
    ⟨348, true, ((mkRat (86469) 250000))⟩,
    ⟨17, true, ((mkRat (596549) 1000000))⟩,
    ⟨15, true, ((mkRat (200353) 1000000))⟩,
    ⟨67, true, ((mkRat (86103) 250000))⟩,
    ⟨56, true, ((mkRat (133729) 1000000))⟩,
    ⟨16, true, ((mkRat (29871) 250000))⟩,
    ⟨234, true, ((mkRat (41087) 250000))⟩,
    ⟨379, true, ((mkRat (50193) 500000))⟩,
    ⟨246, true, ((mkRat (5023) 25000))⟩,
    ⟨134, true, ((mkRat (58147) 200000))⟩,
    ⟨48, true, ((mkRat (182671) 500000))⟩,
    ⟨248, true, ((mkRat (143399) 500000))⟩,
    ⟨78, true, ((mkRat (212003) 1000000))⟩,
    ⟨245, true, ((mkRat (78803) 500000))⟩,
    ⟨258, true, ((mkRat (7233) 40000))⟩,
    ⟨89, true, ((mkRat (259297) 1000000))⟩,
    ⟨139, true, ((mkRat (83649) 500000))⟩,
    ⟨479, true, ((mkRat (32601) 200000))⟩,
    ⟨12, true, ((mkRat (386353) 1000000))⟩,
    ⟨12, false, ((mkRat (39639) 50000))⟩,
    ⟨14, true, ((mkRat (76371) 250000))⟩,
    ⟨24, true, ((mkRat (235491) 500000))⟩,
    ⟨28, true, ((mkRat (107651) 250000))⟩,
    ⟨36, true, ((mkRat (536417) 1000000))⟩,
    ⟨47, true, ((mkRat (4029) 8000))⟩,
    ⟨49, true, ((mkRat (216873) 500000))⟩,
    ⟨39, false, ((mkRat (282667) 500000))⟩,
    ⟨124, true, ((mkRat (9673) 25000))⟩,
    ⟨347, true, ((mkRat (356391) 1000000))⟩,
    ⟨26, false, ((mkRat (674663) 1000000))⟩,
    ⟨246, true, ((mkRat (40189) 200000))⟩,
    ⟨268, true, ((mkRat (77407) 200000))⟩,
    ⟨346, true, ((mkRat (280337) 1000000))⟩,
    ⟨369, true, ((mkRat (40887) 250000))⟩,
    ⟨468, true, ((mkRat (118327) 1000000))⟩,
    ⟨359, true, ((mkRat (134001) 1000000))⟩,
    ⟨489, true, ((mkRat (160029) 1000000))⟩,
    ⟨469, true, ((mkRat (7667) 50000))⟩,
    ⟨15, true, ((mkRat (100183) 500000))⟩,
    ⟨45, true, ((mkRat (220413) 1000000))⟩,
    ⟨57, true, ((mkRat (25893) 200000))⟩,
    ⟨58, true, ((mkRat (156821) 1000000))⟩,
    ⟨345, false, ((mkRat (636013) 1000000))⟩,
    ⟨456, true, ((mkRat (133743) 1000000))⟩,
    ⟨16, true, ((mkRat (119517) 1000000))⟩,
    ⟨346, false, ((mkRat (462681) 1000000))⟩,
    ⟨19, true, ((mkRat (488753) 1000000))⟩,
    ⟨12, true, ((mkRat (193183) 500000))⟩,
    ⟨14, true, ((mkRat (305517) 1000000))⟩,
    ⟨24, true, ((mkRat (471019) 1000000))⟩,
    ⟨39, true, ((mkRat (320001) 1000000))⟩,
    ⟨124, true, ((mkRat (77389) 200000))⟩,
    ⟨128, true, ((mkRat (114607) 200000))⟩,
    ⟨348, true, ((mkRat (346029) 1000000))⟩,
    ⟨17, true, ((mkRat (23883) 40000))⟩,
    ⟨15, true, ((mkRat (200453) 1000000))⟩,
    ⟨67, true, ((mkRat (43101) 125000))⟩,
    ⟨56, true, ((mkRat (133797) 1000000))⟩,
    ⟨16, true, ((mkRat (4781) 40000))⟩,
    ⟨234, true, ((mkRat (164359) 1000000))⟩,
    ⟨379, true, ((mkRat (25099) 250000))⟩,
    ⟨246, true, ((mkRat (200959) 1000000))⟩,
    ⟨134, true, ((mkRat (72709) 250000))⟩,
    ⟨48, true, ((mkRat (91367) 250000))⟩,
    ⟨248, true, ((mkRat (28697) 100000))⟩,
    ⟨78, true, ((mkRat (106059) 500000))⟩,
    ⟨245, true, ((mkRat (157617) 1000000))⟩,
    ⟨258, true, ((mkRat (180859) 1000000))⟩,
    ⟨89, true, ((mkRat (16209) 62500))⟩,
    ⟨139, true, ((mkRat (33529) 200000))⟩,
    ⟨479, true, ((mkRat (81519) 500000))⟩,
    ⟨12, true, ((mkRat (386453) 1000000))⟩,
    ⟨12, false, ((mkRat (792711) 1000000))⟩,
    ⟨14, true, ((mkRat (12221) 40000))⟩,
    ⟨24, true, ((mkRat (47103) 100000))⟩,
    ⟨28, true, ((mkRat (10767) 25000))⟩,
    ⟨36, true, ((mkRat (134109) 250000))⟩,
    ⟨47, true, ((mkRat (503789) 1000000))⟩,
    ⟨49, true, ((mkRat (433783) 1000000))⟩,
    ⟨39, false, ((mkRat (141331) 250000))⟩,
    ⟨124, true, ((mkRat (386959) 1000000))⟩,
    ⟨347, true, ((mkRat (178217) 500000))⟩,
    ⟨26, false, ((mkRat (674647) 1000000))⟩,
    ⟨246, true, ((mkRat (40193) 200000))⟩,
    ⟨268, true, ((mkRat (77527) 200000))⟩,
    ⟨346, true, ((mkRat (7009) 25000))⟩,
    ⟨369, true, ((mkRat (81827) 500000))⟩,
    ⟨468, true, ((mkRat (118339) 1000000))⟩,
    ⟨359, true, ((mkRat (134031) 1000000))⟩,
    ⟨489, true, ((mkRat (40017) 250000))⟩,
    ⟨469, true, ((mkRat (153363) 1000000))⟩,
    ⟨15, true, ((mkRat (200457) 1000000))⟩,
    ⟨45, true, ((mkRat (220423) 1000000))⟩,
    ⟨57, true, ((mkRat (129467) 1000000))⟩,
    ⟨58, true, ((mkRat (4901) 31250))⟩,
    ⟨345, false, ((mkRat (636007) 1000000))⟩,
    ⟨456, true, ((mkRat (16719) 125000))⟩,
    ⟨16, true, ((mkRat (59771) 500000))⟩,
    ⟨346, false, ((mkRat (115669) 250000))⟩,
    ⟨19, true, ((mkRat (244447) 500000))⟩,
    ⟨12, true, ((mkRat (386457) 1000000))⟩,
    ⟨14, true, ((mkRat (152771) 500000))⟩,
    ⟨24, true, ((mkRat (1472) 3125))⟩,
    ⟨39, true, ((mkRat (320031) 1000000))⟩,
    ⟨124, true, ((mkRat (77393) 200000))⟩,
    ⟨128, true, ((mkRat (114727) 200000))⟩,
    ⟨348, true, ((mkRat (86517) 250000))⟩,
    ⟨17, true, ((mkRat (18663) 31250))⟩,
    ⟨15, true, ((mkRat (1253) 6250))⟩,
    ⟨67, true, ((mkRat (86227) 250000))⟩,
    ⟨56, true, ((mkRat (133813) 1000000))⟩,
    ⟨16, true, ((mkRat (23909) 200000))⟩,
    ⟨234, true, ((mkRat (82181) 500000))⟩,
    ⟨379, true, ((mkRat (100399) 1000000))⟩,
    ⟨246, true, ((mkRat (200969) 1000000))⟩,
    ⟨134, true, ((mkRat (290867) 1000000))⟩,
    ⟨48, true, ((mkRat (91377) 250000))⟩,
    ⟨248, true, ((mkRat (71753) 250000))⟩,
    ⟨78, true, ((mkRat (212147) 1000000))⟩,
    ⟨245, true, ((mkRat (7881) 50000))⟩,
    ⟨258, true, ((mkRat (180869) 1000000))⟩,
    ⟨89, true, ((mkRat (64839) 250000))⟩,
    ⟨139, true, ((mkRat (2621) 15625))⟩,
    ⟨479, true, ((mkRat (163047) 1000000))⟩,
    ⟨12, true, ((mkRat (4831) 12500))⟩,
    ⟨12, false, ((mkRat (158539) 200000))⟩,
    ⟨14, true, ((mkRat (61109) 200000))⟩,
    ⟨24, true, ((mkRat (471043) 1000000))⟩,
    ⟨28, true, ((mkRat (430701) 1000000))⟩,
    ⟨36, true, ((mkRat (536441) 1000000))⟩,
    ⟨47, true, ((mkRat (62979) 125000))⟩,
    ⟨49, true, ((mkRat (433793) 1000000))⟩,
    ⟨39, false, ((mkRat (565321) 1000000))⟩,
    ⟨124, true, ((mkRat (386969) 1000000))⟩,
    ⟨347, true, ((mkRat (178223) 500000))⟩,
    ⟨26, false, ((mkRat (674643) 1000000))⟩,
    ⟨246, true, ((mkRat (20097) 100000))⟩,
    ⟨268, true, ((mkRat (387803) 1000000))⟩,
    ⟨346, true, ((mkRat (280367) 1000000))⟩,
    ⟨369, true, ((mkRat (40921) 250000))⟩,
    ⟨468, true, ((mkRat (118343) 1000000))⟩,
    ⟨359, true, ((mkRat (3351) 25000))⟩,
    ⟨489, true, ((mkRat (160079) 1000000))⟩,
    ⟨469, true, ((mkRat (153369) 1000000))⟩,
    ⟨15, true, ((mkRat (200481) 1000000))⟩,
    ⟨45, true, ((mkRat (110213) 500000))⟩,
    ⟨57, true, ((mkRat (32367) 250000))⟩,
    ⟨58, true, ((mkRat (78417) 500000))⟩,
    ⟨345, false, ((mkRat (127201) 200000))⟩,
    ⟨456, true, ((mkRat (66877) 500000))⟩,
    ⟨16, true, ((mkRat (2391) 20000))⟩,
    ⟨346, false, ((mkRat (231337) 500000))⟩,
    ⟨19, true, ((mkRat (61117) 125000))⟩,
    ⟨12, true, ((mkRat (386481) 1000000))⟩,
    ⟨14, true, ((mkRat (6111) 20000))⟩,
    ⟨24, true, ((mkRat (235523) 500000))⟩,
    ⟨39, true, ((mkRat (8001) 25000))⟩,
    ⟨124, true, ((mkRat (38697) 100000))⟩,
    ⟨128, true, ((mkRat (573803) 1000000))⟩,
    ⟨348, true, ((mkRat (346079) 1000000))⟩,
    ⟨17, true, ((mkRat (298627) 500000))⟩,
    ⟨15, true, ((mkRat (25061) 125000))⟩,
    ⟨67, true, ((mkRat (172467) 500000))⟩,
    ⟨56, true, ((mkRat (66909) 500000))⟩,
    ⟨16, true, ((mkRat (119551) 1000000))⟩,
    ⟨234, true, ((mkRat (164363) 1000000))⟩,
    ⟨379, true, ((mkRat (251) 2500))⟩,
    ⟨246, true, ((mkRat (200971) 1000000))⟩,
    ⟨134, true, ((mkRat (290877) 1000000))⟩,
    ⟨48, true, ((mkRat (4569) 12500))⟩,
    ⟨248, true, ((mkRat (17939) 62500))⟩,
    ⟨78, true, ((mkRat (42431) 200000))⟩,
    ⟨245, true, ((mkRat (157621) 1000000))⟩,
    ⟨258, true, ((mkRat (22609) 125000))⟩,
    ⟨89, true, ((mkRat (1621) 6250))⟩,
    ⟨139, true, ((mkRat (41943) 250000))⟩,
    ⟨479, true, ((mkRat (3261) 20000))⟩,
    ⟨12, true, ((mkRat (48311) 125000))⟩,
    ⟨12, false, ((mkRat (792691) 1000000))⟩,
    ⟨14, true, ((mkRat (305551) 1000000))⟩,
    ⟨24, true, ((mkRat (471047) 1000000))⟩,
    ⟨28, true, ((mkRat (215353) 500000))⟩,
    ⟨36, true, ((mkRat (536443) 1000000))⟩,
    ⟨47, true, ((mkRat (125961) 250000))⟩,
    ⟨49, true, ((mkRat (108449) 250000))⟩,
    ⟨39, false, ((mkRat (14133) 25000))⟩,
    ⟨124, true, ((mkRat (386971) 1000000))⟩,
    ⟨347, true, ((mkRat (7129) 20000))⟩,
    ⟨26, false, ((mkRat (337321) 500000))⟩,
    ⟨246, true, ((mkRat (50243) 250000))⟩,
    ⟨268, true, ((mkRat (7757) 20000))⟩,
    ⟨346, true, ((mkRat (28037) 100000))⟩,
    ⟨369, true, ((mkRat (163693) 1000000))⟩,
    ⟨468, true, ((mkRat (14793) 125000))⟩,
    ⟨345, true, ((mkRat (141303) 500000))⟩,
    ⟨359, true, ((mkRat (67021) 500000))⟩,
    ⟨357, true, ((mkRat (118103) 500000))⟩,
    ⟨489, true, ((mkRat (160083) 1000000))⟩,
    ⟨469, true, ((mkRat (38343) 250000))⟩,
    ⟨45, true, ((mkRat (220427) 1000000))⟩,
    ⟨456, true, ((mkRat (26751) 200000))⟩,
    ⟨16, true, ((mkRat (1868) 15625))⟩,
    ⟨19, true, ((mkRat (488949) 1000000))⟩,
    ⟨14, true, ((mkRat (19097) 62500))⟩,
    ⟨39, true, ((mkRat (160021) 500000))⟩,
    ⟨124, true, ((mkRat (96743) 250000))⟩,
    ⟨128, true, ((mkRat (11477) 20000))⟩,
    ⟨145, true, ((mkRat (63951) 200000))⟩,
    ⟨348, true, ((mkRat (346083) 1000000))⟩,
    ⟨15, true, ((mkRat (200491) 1000000))⟩,
    ⟨67, true, ((mkRat (172471) 500000))⟩,
    ⟨56, true, ((mkRat (6691) 50000))⟩,
    ⟨16, true, ((mkRat (119553) 1000000))⟩,
    ⟨134, true, ((mkRat (909) 3125))⟩,
    ⟨48, true, ((mkRat (365523) 1000000))⟩,
    ⟨147, true, ((mkRat (115231) 1000000))⟩,
    ⟨78, true, ((mkRat (212157) 1000000))⟩,
    ⟨257, true, ((mkRat (195119) 1000000))⟩,
    ⟨89, true, ((mkRat (259361) 1000000))⟩,
    ⟨139, true, ((mkRat (167779) 1000000))⟩,
    ⟨179, true, ((mkRat (182059) 1000000))⟩,
    ⟨14, true, ((mkRat (305553) 1000000))⟩,
    ⟨27, true, ((mkRat (417587) 1000000))⟩,
    ⟨369, true, ((mkRat (32739) 200000))⟩,
    ⟨679, true, ((mkRat (16869) 125000))⟩,
    ⟨359, true, ((mkRat (134043) 1000000))⟩,
    ⟨489, true, ((mkRat (40021) 250000))⟩,
    ⟨139, false, ((mkRat (22003) 50000))⟩,
    ⟨149, true, ((mkRat (42171) 250000))⟩,
    ⟨39, true, ((mkRat (320043) 1000000))⟩,
    ⟨348, true, ((mkRat (86521) 250000))⟩,
    ⟨48, true, ((mkRat (14621) 40000))⟩,
    ⟨479, true, ((mkRat (163051) 1000000))⟩,
    ⟨347, true, ((mkRat (356451) 1000000))⟩]
theorem bittt_node_rpmmpmpppmStage0Records_eq : bittt_node_rpmmpmpppmStage0Records = bittt_node_rpmmpmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpppmStage0Area0_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area1_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area2_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area3_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area4_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area5_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area6_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area7_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area8_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area9_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area10_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area11_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area12_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area13_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area14_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area15_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area16_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area17_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area18_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area19_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area20_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area21_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area22_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area23_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area24_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area25_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area26_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area27_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area28_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area29_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area30_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area31_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area32_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area33_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area34_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area35_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area36_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area37_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area38_checked :
    bittt_node_rpmmpmpppmStage0.area.checkSlice .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records (456,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Area_checked :
    bittt_node_rpmmpmpppmStage0.area.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 3)] bittt_node_rpmmpmpppmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppmStage0Area0_checked, bittt_node_rpmmpmpppmStage0Area1_checked, bittt_node_rpmmpmpppmStage0Area2_checked, bittt_node_rpmmpmpppmStage0Area3_checked, bittt_node_rpmmpmpppmStage0Area4_checked, bittt_node_rpmmpmpppmStage0Area5_checked, bittt_node_rpmmpmpppmStage0Area6_checked, bittt_node_rpmmpmpppmStage0Area7_checked, bittt_node_rpmmpmpppmStage0Area8_checked, bittt_node_rpmmpmpppmStage0Area9_checked, bittt_node_rpmmpmpppmStage0Area10_checked, bittt_node_rpmmpmpppmStage0Area11_checked, bittt_node_rpmmpmpppmStage0Area12_checked, bittt_node_rpmmpmpppmStage0Area13_checked, bittt_node_rpmmpmpppmStage0Area14_checked, bittt_node_rpmmpmpppmStage0Area15_checked, bittt_node_rpmmpmpppmStage0Area16_checked, bittt_node_rpmmpmpppmStage0Area17_checked, bittt_node_rpmmpmpppmStage0Area18_checked, bittt_node_rpmmpmpppmStage0Area19_checked, bittt_node_rpmmpmpppmStage0Area20_checked, bittt_node_rpmmpmpppmStage0Area21_checked, bittt_node_rpmmpmpppmStage0Area22_checked, bittt_node_rpmmpmpppmStage0Area23_checked, bittt_node_rpmmpmpppmStage0Area24_checked, bittt_node_rpmmpmpppmStage0Area25_checked, bittt_node_rpmmpmpppmStage0Area26_checked, bittt_node_rpmmpmpppmStage0Area27_checked, bittt_node_rpmmpmpppmStage0Area28_checked, bittt_node_rpmmpmpppmStage0Area29_checked, bittt_node_rpmmpmpppmStage0Area30_checked, bittt_node_rpmmpmpppmStage0Area31_checked, bittt_node_rpmmpmpppmStage0Area32_checked, bittt_node_rpmmpmpppmStage0Area33_checked, bittt_node_rpmmpmpppmStage0Area34_checked, bittt_node_rpmmpmpppmStage0Area35_checked, bittt_node_rpmmpmpppmStage0Area36_checked, bittt_node_rpmmpmpppmStage0Area37_checked, bittt_node_rpmmpmpppmStage0Area38_checked]

theorem bittt_node_rpmmpmpppmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmpppmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Factors_checked : bittt_node_rpmmpmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppmStage0Factors0_checked, bittt_node_rpmmpmpppmStage0Factors1_checked, bittt_node_rpmmpmpppmStage0Factors2_checked, bittt_node_rpmmpmpppmStage0Factors3_checked, bittt_node_rpmmpmpppmStage0Factors4_checked]

def bittt_node_rpmmpmpppmStage0CutData1 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpppmStage0CutBox1 : Box := [((mkRat (769561) 1000000), 1), ((mkRat (24833) 50000), (mkRat (229977) 250000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (776081) 1000000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0CutData1 = some bittt_node_rpmmpmpppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData2 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpppmStage0CutBox2 : Box := [((mkRat (769561) 1000000), 1), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (305553) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (84079) 100000)), ((mkRat (2158) 3125), (mkRat (437141) 500000)), ((mkRat (762187) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox1 bittt_node_rpmmpmpppmStage0CutData2 = some bittt_node_rpmmpmpppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData3 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpppmStage0CutBox3 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (305553) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox2 bittt_node_rpmmpmpppmStage0CutData3 = some bittt_node_rpmmpmpppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData4 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpppmStage0CutBox4 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (305553) 1000000), (mkRat (49631) 125000)), ((mkRat (229921) 1000000), (mkRat (339399) 500000)), ((mkRat (57699) 500000), (mkRat (22387) 62500)), ((mkRat (7693) 62500), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox3 bittt_node_rpmmpmpppmStage0CutData4 = some bittt_node_rpmmpmpppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData5 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpppmStage0CutBox5 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (305553) 1000000), (mkRat (49631) 125000)), ((mkRat (229921) 1000000), (mkRat (339399) 500000)), ((mkRat (57699) 500000), (mkRat (22387) 62500)), ((mkRat (68551) 500000), (mkRat (211589) 1000000)), ((mkRat (3931) 6250), (mkRat (705983) 1000000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (313233) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (179631) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox4 bittt_node_rpmmpmpppmStage0CutData5 = some bittt_node_rpmmpmpppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData6 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpppmStage0CutBox6 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (305553) 1000000), (mkRat (49631) 125000)), ((mkRat (51189) 200000), (mkRat (339399) 500000)), ((mkRat (29061) 250000), (mkRat (22387) 62500)), ((mkRat (68551) 500000), (mkRat (211589) 1000000)), ((mkRat (3931) 6250), (mkRat (705983) 1000000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (313233) 500000), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (344821) 500000))]
theorem bittt_node_rpmmpmpppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox5 bittt_node_rpmmpmpppmStage0CutData6 = some bittt_node_rpmmpmpppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData7 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpppmStage0CutBox7 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (113827) 125000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (325931) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (339399) 500000)), ((mkRat (29061) 250000), (mkRat (22387) 62500)), ((mkRat (68551) 500000), (mkRat (18731) 100000)), ((mkRat (3931) 6250), (mkRat (705983) 1000000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (313233) 500000), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox6 bittt_node_rpmmpmpppmStage0CutData7 = some bittt_node_rpmmpmpppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData8 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpppmStage0CutBox8 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (24833) 50000), (mkRat (871999) 1000000)), ((mkRat (101097) 1000000), (mkRat (180797) 1000000)), ((mkRat (325931) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (168571) 1000000), (mkRat (18731) 100000)), ((mkRat (132109) 200000), (mkRat (705983) 1000000)), ((mkRat (82509) 100000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (313233) 500000), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox7 bittt_node_rpmmpmpppmStage0CutData8 = some bittt_node_rpmmpmpppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData9 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpppmStage0CutBox9 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (514389) 1000000), (mkRat (871999) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (325931) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (168571) 1000000), (mkRat (18731) 100000)), ((mkRat (132109) 200000), (mkRat (705983) 1000000)), ((mkRat (424149) 500000), 1), ((mkRat (776081) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (437141) 500000)), ((mkRat (233471) 250000), 1), ((mkRat (8107) 12500), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox8 bittt_node_rpmmpmpppmStage0CutData9 = some bittt_node_rpmmpmpppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData10 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpppmStage0CutBox10 : Box := [((mkRat (769561) 1000000), (mkRat (871999) 1000000)), ((mkRat (514389) 1000000), (mkRat (871999) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (70081) 200000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (168571) 1000000), (mkRat (18731) 100000)), ((mkRat (132109) 200000), (mkRat (705983) 1000000)), ((mkRat (434157) 500000), 1), ((mkRat (784471) 1000000), (mkRat (418239) 500000)), ((mkRat (720881) 1000000), (mkRat (872573) 1000000)), ((mkRat (233471) 250000), 1), ((mkRat (8107) 12500), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox9 bittt_node_rpmmpmpppmStage0CutData10 = some bittt_node_rpmmpmpppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData11 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpppmStage0CutBox11 : Box := [((mkRat (769561) 1000000), (mkRat (847219) 1000000)), ((mkRat (514389) 1000000), (mkRat (871999) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (70081) 200000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (168571) 1000000), (mkRat (18731) 100000)), ((mkRat (132109) 200000), (mkRat (705983) 1000000)), ((mkRat (434157) 500000), 1), ((mkRat (784471) 1000000), (mkRat (821897) 1000000)), ((mkRat (781901) 1000000), (mkRat (872573) 1000000)), ((mkRat (481133) 500000), 1), ((mkRat (8107) 12500), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox10 bittt_node_rpmmpmpppmStage0CutData11 = some bittt_node_rpmmpmpppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData12 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpppmStage0CutBox12 : Box := [((mkRat (409471) 500000), (mkRat (825947) 1000000)), ((mkRat (514389) 1000000), (mkRat (804469) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (387619) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (168571) 1000000), (mkRat (18731) 100000)), ((mkRat (670129) 1000000), (mkRat (705983) 1000000)), ((mkRat (434157) 500000), 1), ((mkRat (784471) 1000000), (mkRat (821897) 1000000)), ((mkRat (781901) 1000000), (mkRat (872573) 1000000)), ((mkRat (481133) 500000), 1), ((mkRat (8107) 12500), (mkRat (85103) 100000)), ((mkRat (426511) 1000000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox11 bittt_node_rpmmpmpppmStage0CutData12 = some bittt_node_rpmmpmpppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData13 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpppmStage0CutBox13 : Box := [((mkRat (409471) 500000), (mkRat (825947) 1000000)), ((mkRat (514389) 1000000), (mkRat (804469) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (387619) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (29061) 250000), (mkRat (45401) 250000)), ((mkRat (178869) 1000000), (mkRat (18731) 100000)), ((mkRat (670129) 1000000), (mkRat (67383) 100000)), ((mkRat (893953) 1000000), 1), ((mkRat (784471) 1000000), (mkRat (821897) 1000000)), ((mkRat (781901) 1000000), (mkRat (872573) 1000000)), ((mkRat (481133) 500000), 1), ((mkRat (726463) 1000000), (mkRat (85103) 100000)), ((mkRat (118959) 250000), (mkRat (164389) 250000))]
theorem bittt_node_rpmmpmpppmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox12 bittt_node_rpmmpmpppmStage0CutData13 = some bittt_node_rpmmpmpppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmpppmStage0CutData14 : List Cut := (bittt_node_rpmmpmpppmStage0.coordinate.updates.drop 65).take 3
def bittt_node_rpmmpmpppmStage0CutBox14 : Box := [((mkRat (409471) 500000), (mkRat (825947) 1000000)), ((mkRat (514389) 1000000), (mkRat (804469) 1000000)), ((mkRat (106651) 1000000), (mkRat (83979) 500000)), ((mkRat (387619) 1000000), (mkRat (49631) 125000)), ((mkRat (134719) 500000), (mkRat (461997) 1000000)), ((mkRat (24347) 200000), (mkRat (45401) 250000)), ((mkRat (178869) 1000000), (mkRat (18731) 100000)), ((mkRat (670129) 1000000), (mkRat (67383) 100000)), ((mkRat (893953) 1000000), 1), ((mkRat (784471) 1000000), (mkRat (821897) 1000000)), ((mkRat (781901) 1000000), (mkRat (872573) 1000000)), ((mkRat (481133) 500000), 1), ((mkRat (726463) 1000000), (mkRat (843237) 1000000)), ((mkRat (118959) 250000), (mkRat (127039) 200000))]
theorem bittt_node_rpmmpmpppmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0CutBox13 bittt_node_rpmmpmpppmStage0CutData14 = some bittt_node_rpmmpmpppmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmmpmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0.coordinate.updates = some bittt_node_rpmmpmpppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmpppmStage0CutData1 ++ (bittt_node_rpmmpmpppmStage0CutData2 ++ (bittt_node_rpmmpmpppmStage0CutData3 ++ (bittt_node_rpmmpmpppmStage0CutData4 ++ (bittt_node_rpmmpmpppmStage0CutData5 ++ (bittt_node_rpmmpmpppmStage0CutData6 ++ (bittt_node_rpmmpmpppmStage0CutData7 ++ (bittt_node_rpmmpmpppmStage0CutData8 ++ (bittt_node_rpmmpmpppmStage0CutData9 ++ (bittt_node_rpmmpmpppmStage0CutData10 ++ (bittt_node_rpmmpmpppmStage0CutData11 ++ (bittt_node_rpmmpmpppmStage0CutData12 ++ (bittt_node_rpmmpmpppmStage0CutData13 ++ (bittt_node_rpmmpmpppmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpppmStage0CutBox14 = bittt_node_rpmmpmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0Input updates = some bittt_node_rpmmpmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmpppmStage0Cut13_checked (bittt_node_rpmmpmpppmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmmpmpppmStage0Coordinate_checked :
    bittt_node_rpmmpmpppmStage0.coordinate.check .bittt bittt_node_rpmmpmpppmStage0Input bittt_node_rpmmpmpppmStage0Facts6 bittt_node_rpmmpmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpppmStage0Factors_checked bittt_node_rpmmpmpppmStage0Cuts_checked

theorem bittt_node_rpmmpmpppmStage0_checked : bittt_node_rpmmpmpppmStage0.check .bittt bittt_node_rpmmpmpppmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpppmStage0Signs_checked bittt_node_rpmmpmpppmStage0Area_checked (bittt_node_rpmmpmpppmStage0Records_eq ▸ bittt_node_rpmmpmpppmStage0Coordinate_checked)

theorem bittt_node_rpmmpmpppmEnd_checked : bittt_node_rpmmpmpppmEnd.check .bittt [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmpppmStage0_checked
  decide +kernel

def bittt_node_rpmmpmpppm : Branch :=
  .coordinateEnd bittt_node_rpmmpmpppmEnd

theorem bittt_node_rpmmpmpppm_checked : bittt_node_rpmmpmpppm.check .bittt [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmmpmpppmEnd.check .bittt [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
