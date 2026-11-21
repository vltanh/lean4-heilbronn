module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (16618751) 625000000)),
    .box (0, 3, 6) true ((mkRat (784219911) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-9457220869) 20000000000)),
    .box (0, 4, 6) false ((mkRat (-48555959499) 200000000000)),
    .box (0, 4, 9) false ((mkRat (7910288307) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-23406186177) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-86475937) 40000000000)),
    .box (1, 6, 7) true ((mkRat (1301285707) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-3957378597) 62500000000)),
    .box (1, 6, 9) true ((mkRat (28073451163) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-4293209857) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-24875994473) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (5239257921) 200000000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (306779965037) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), true),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (77999) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (23695550207) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (17524179743) 20000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (5999701823) 50000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (183447) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990854711839) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (411792471617) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (477489323279) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (9280759249) 10000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (798741088563) 1000000000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (621828818297) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (393029) 500000))),
    (.cap (3, 4, 5) true .box, ((mkRat (334614373407) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (355443243701) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (710891009247) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (328026448089) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [42, 33, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (306371) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 24, 32], ⟨areaIndex (3, 7, 9), false, ((mkRat (524887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 6, 9, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (82083) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [7, 10, 6, 11, 43], ⟨areaIndex (0, 3, 5), true, ((mkRat (58851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [7, 14, 8, 13, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (135169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 52, 25, 5, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (138119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [22, 54, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (26007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [23, 7, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (288083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 29, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (135169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 18, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (147103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 53, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (4591) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [59, 24, 36, 5, 14, 56, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (171533) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 32, 7, 18, 2, 24, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (39071) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 56, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (93107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (94967) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 61, 60], ⟨areaIndex (0, 4, 7), true, ((mkRat (420817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 57, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (321169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 55, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (72507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 51, 54, 7, 65], ⟨areaIndex (3, 6, 7), true, ((mkRat (54953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 66, 11, 52, 5, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (159083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 67, 12, 54, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (434679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [63, 30, 10, 68, 5, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (68089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 33, 14, 61, 7, 65, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (94771) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [45, 30, 25, 21, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (140687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [46, 32, 71, 24, 38, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (419673) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 71, 24, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (2121) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 72], ⟨areaIndex (0, 4, 6), false, ((mkRat (47323) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 74, 60], ⟨areaIndex (0, 4, 7), true, ((mkRat (434213) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [24, 71, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (187771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 72, 68, 75], ⟨areaIndex (0, 3, 5), true, ((mkRat (6859) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 72, 76, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (371) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [7, 14, 8, 59, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (43587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 78, 25, 5, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (70413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [77, 81, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (118511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 62, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (202909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 76, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (21429) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 79, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (99273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 80, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (76927) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [86, 24, 36, 5, 14, 77, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (183883) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 77, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (97489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 81], ⟨areaIndex (0, 4, 6), false, ((mkRat (757029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 84, 87], ⟨areaIndex (0, 4, 7), true, ((mkRat (89663) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 83, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (388909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 82, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (304511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 79, 81, 7, 91], ⟨areaIndex (3, 6, 7), true, ((mkRat (120411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 92, 11, 78, 5, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (34723) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 92, 11, 78, 38, 91], ⟨areaIndex (3, 4, 5), false, ((mkRat (649147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 93, 12, 81, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (212087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [89, 85, 10, 94, 5, 81], ⟨areaIndex (0, 3, 5), true, ((mkRat (139937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [95, 85, 25, 21, 5, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (72789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [95, 85, 25, 21, 47, 48], ⟨areaIndex (4, 6, 8), false, ((mkRat (601189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 83, 24, 5, 90], ⟨areaIndex (0, 4, 9), true, ((mkRat (173277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 98], ⟨areaIndex (0, 4, 6), false, ((mkRat (752277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 100, 87], ⟨areaIndex (0, 4, 7), true, ((mkRat (5627) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 98, 94, 101], ⟨areaIndex (0, 3, 5), true, ((mkRat (70959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 98, 102, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (376397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 103, 25, 5, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (145861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [91, 105, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (122387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 88, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (104639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 102, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (173519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 104, 96], ⟨areaIndex (4, 5, 6), true, ((mkRat (20583) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 87, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (19443) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [110, 24, 36, 5, 14, 91, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (185853) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 91, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (196317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 105], ⟨areaIndex (0, 4, 6), false, ((mkRat (375997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 108, 111], ⟨areaIndex (0, 4, 7), true, ((mkRat (113093) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 107, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (197639) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 106, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (308387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 104, 105, 7, 115], ⟨areaIndex (3, 6, 7), true, ((mkRat (4933) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 116, 11, 103, 5, 114], ⟨areaIndex (0, 4, 5), true, ((mkRat (176893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 116, 11, 103, 38, 115], ⟨areaIndex (3, 4, 5), false, ((mkRat (40007) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 117, 12, 105, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (21063) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [113, 109, 10, 118, 5, 105], ⟨areaIndex (0, 3, 5), true, ((mkRat (8917) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [113, 109, 10, 118, 42, 99], ⟨areaIndex (4, 5, 8), false, ((mkRat (65349) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [119, 109, 25, 21, 5, 121], ⟨areaIndex (0, 3, 6), true, ((mkRat (14803) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [119, 109, 25, 21, 47, 122], ⟨areaIndex (4, 6, 8), false, ((mkRat (599269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 107, 24, 5, 114], ⟨areaIndex (0, 4, 9), true, ((mkRat (10863) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 123], ⟨areaIndex (0, 4, 6), false, ((mkRat (29993) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 125, 111], ⟨areaIndex (0, 4, 7), true, ((mkRat (452661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 123, 118, 126], ⟨areaIndex (0, 3, 5), true, ((mkRat (143597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 123, 127, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (378187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 128, 25, 5, 119], ⟨areaIndex (0, 3, 6), true, ((mkRat (37041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [115, 130, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (31061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 112, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (210251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 127, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (86923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 129, 120], ⟨areaIndex (4, 5, 6), true, ((mkRat (52011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 111, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (155893) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [135, 24, 36, 5, 14, 115, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (46683) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 115, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (49239) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 130], ⟨areaIndex (0, 4, 6), false, ((mkRat (749691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 133, 136], ⟨areaIndex (0, 4, 7), true, ((mkRat (226789) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 132, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (396251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 131, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (77561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 129, 130, 7, 140], ⟨areaIndex (3, 6, 7), true, ((mkRat (124389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 141, 11, 128, 5, 139], ⟨areaIndex (0, 4, 5), true, ((mkRat (89013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 141, 11, 128, 38, 140], ⟨areaIndex (3, 4, 5), false, ((mkRat (637117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 142, 12, 130, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (105049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [138, 134, 10, 143, 5, 130], ⟨areaIndex (0, 3, 5), true, ((mkRat (71939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [138, 134, 10, 143, 42, 124], ⟨areaIndex (4, 5, 8), false, ((mkRat (652289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [144, 134, 25, 21, 5, 146], ⟨areaIndex (0, 3, 6), true, ((mkRat (74451) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [144, 134, 25, 21, 47, 147], ⟨areaIndex (4, 6, 8), false, ((mkRat (598569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 132, 24, 5, 139], ⟨areaIndex (0, 4, 9), true, ((mkRat (86983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (748953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 150, 136], ⟨areaIndex (0, 4, 7), true, ((mkRat (226849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 148, 143, 151], ⟨areaIndex (0, 3, 5), true, ((mkRat (28839) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 148, 152, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (189427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 153, 25, 5, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (37237) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [140, 155, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (124703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 137, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (52679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 152, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (173981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 154, 145], ⟨areaIndex (4, 5, 6), true, ((mkRat (104433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 136, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (9753) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [160, 24, 36, 5, 14, 140, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (186879) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 140, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (197053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 155], ⟨areaIndex (0, 4, 6), false, ((mkRat (748907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 158, 161], ⟨areaIndex (0, 4, 7), true, ((mkRat (22693) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 157, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (99179) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 156, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (310703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 154, 155, 7, 165], ⟨areaIndex (3, 6, 7), true, ((mkRat (124773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 166, 11, 153, 5, 164], ⟨areaIndex (0, 4, 5), true, ((mkRat (35681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 166, 11, 153, 38, 165], ⟨areaIndex (3, 4, 5), false, ((mkRat (159007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 167, 12, 155, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (104953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [163, 159, 10, 168, 5, 155], ⟨areaIndex (0, 3, 5), true, ((mkRat (14429) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [163, 159, 10, 168, 42, 149], ⟨areaIndex (4, 5, 8), false, ((mkRat (162967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [169, 159, 25, 21, 5, 171], ⟨areaIndex (0, 3, 6), true, ((mkRat (149217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [169, 159, 25, 21, 47, 172], ⟨areaIndex (4, 6, 8), false, ((mkRat (119663) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 157, 24, 5, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (174003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 173], ⟨areaIndex (0, 4, 6), false, ((mkRat (374319) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 175, 161], ⟨areaIndex (0, 4, 7), true, ((mkRat (226941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 173, 168, 176], ⟨areaIndex (0, 3, 5), true, ((mkRat (72203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 173, 177, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (379061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 178, 25, 5, 169], ⟨areaIndex (0, 3, 6), true, ((mkRat (74617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [165, 180, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (124887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 162, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (105393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 177, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (34801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 179, 170], ⟨areaIndex (4, 5, 6), true, ((mkRat (52287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 161, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (6243) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [185, 24, 36, 5, 14, 165, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (2921) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 165, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (1971) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 180], ⟨areaIndex (0, 4, 6), false, ((mkRat (748621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 183, 186], ⟨areaIndex (0, 4, 7), true, ((mkRat (453949) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 182, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (198393) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 181, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (310887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 179, 180, 7, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (62449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 191, 11, 178, 5, 189], ⟨areaIndex (0, 4, 5), true, ((mkRat (178537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 191, 11, 178, 38, 190], ⟨areaIndex (3, 4, 5), false, ((mkRat (31783) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 192, 12, 180, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (419687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [188, 184, 10, 193, 5, 180], ⟨areaIndex (0, 3, 5), true, ((mkRat (3611) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [188, 184, 10, 193, 42, 174], ⟨areaIndex (4, 5, 8), false, ((mkRat (162929) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [194, 184, 25, 21, 5, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (5973) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [194, 184, 25, 21, 47, 197], ⟨areaIndex (4, 6, 8), false, ((mkRat (598227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 182, 24, 5, 189], ⟨areaIndex (0, 4, 9), true, ((mkRat (87007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 198], ⟨areaIndex (0, 4, 6), false, ((mkRat (74853) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 200, 186], ⟨areaIndex (0, 4, 7), true, ((mkRat (226979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 198, 193, 201], ⟨areaIndex (0, 3, 5), true, ((mkRat (144479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 198, 202, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (189567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 190, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (143747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 203, 25, 5, 194], ⟨areaIndex (0, 3, 6), true, ((mkRat (149331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [190, 206, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (124937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 187, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (10541) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 202, 32, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (34803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 204, 195], ⟨areaIndex (4, 5, 6), true, ((mkRat (104621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 186, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (78043) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [211, 24, 36, 5, 14, 190, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (93477) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 190, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (197107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 206], ⟨areaIndex (0, 4, 6), false, ((mkRat (187131) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 209, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (453969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 208, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (19841) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 207, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (310937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 204, 206, 7, 216], ⟨areaIndex (3, 6, 7), true, ((mkRat (62471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 217, 11, 203, 5, 215], ⟨areaIndex (0, 4, 5), true, ((mkRat (8929) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [39, 217, 11, 203, 8, 212], ⟨areaIndex (0, 5, 9), true, ((mkRat (111163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 217, 11, 203, 38, 216], ⟨areaIndex (3, 4, 5), false, ((mkRat (635531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 218, 12, 206, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (419643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [73, 26, 220, 203, 1, 58, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (20033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [214, 210, 10, 219, 5, 206], ⟨areaIndex (0, 3, 5), true, ((mkRat (14449) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [214, 210, 10, 219, 3, 205, 19], ⟨areaIndex (2, 3, 5), true, ((mkRat (19861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [214, 210, 10, 219, 42, 199], ⟨areaIndex (4, 5, 8), false, ((mkRat (130333) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [221, 210, 25, 21, 5, 224], ⟨areaIndex (0, 3, 6), true, ((mkRat (149363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [221, 210, 25, 21, 47, 226], ⟨areaIndex (4, 6, 8), false, ((mkRat (598197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 208, 24, 5, 215], ⟨areaIndex (0, 4, 9), true, ((mkRat (174017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 227], ⟨areaIndex (0, 4, 6), false, ((mkRat (187123) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 229, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (453971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 227, 219, 230], ⟨areaIndex (0, 3, 5), true, ((mkRat (18063) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 227, 231, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (379157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 11, 232, 212, 39], ⟨areaIndex (0, 5, 9), true, ((mkRat (111169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 232, 25, 5, 221], ⟨areaIndex (0, 3, 6), true, ((mkRat (29873) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [216, 235, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (24991) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 213, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (8433) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 233, 222], ⟨areaIndex (4, 5, 6), true, ((mkRat (104637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 212, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (19511) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [239, 24, 36, 5, 14, 216, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (186959) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 216, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (19711) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 235], ⟨areaIndex (0, 4, 6), false, ((mkRat (74849) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 229, 240], ⟨areaIndex (0, 4, 7), true, ((mkRat (56747) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [234, 10, 35], ⟨areaIndex (0, 6, 9), true, ((mkRat (297169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 237, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (15873) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 236, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (62191) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 233, 235, 7, 245], ⟨areaIndex (3, 6, 7), true, ((mkRat (31239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 246, 11, 232, 5, 243], ⟨areaIndex (0, 4, 5), true, ((mkRat (35719) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 246, 11, 232, 38, 245], ⟨areaIndex (3, 4, 5), false, ((mkRat (19859) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 247, 12, 235, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (419629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [73, 27, 244, 235, 239, 28, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (9999) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [242, 238, 10, 248, 5, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (36127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [242, 238, 10, 248, 42, 228], ⟨areaIndex (4, 5, 8), false, ((mkRat (651647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [249, 238, 25, 21, 5, 252], ⟨areaIndex (0, 3, 6), true, ((mkRat (2334) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [249, 238, 25, 21, 47, 253], ⟨areaIndex (4, 6, 8), false, ((mkRat (598187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [46, 32, 237, 24, 5, 243], ⟨areaIndex (0, 4, 9), true, ((mkRat (87009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 254], ⟨areaIndex (0, 4, 6), false, ((mkRat (748479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [32, 256, 240], ⟨areaIndex (0, 4, 7), true, ((mkRat (453977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 256, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (180009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 254, 248, 257], ⟨areaIndex (0, 3, 5), true, ((mkRat (144513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 254, 258, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (189583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [245, 254, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (781) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 241, 7, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (52707) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 261, 250], ⟨areaIndex (4, 5, 6), true, ((mkRat (104643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [28, 240, 7, 36, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (156089) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [15, 260, 223, 3, 16, 5, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (117901) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [245, 4, 258, 225, 7, 266, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (82661) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [265, 24, 36, 5, 14, 245, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (2337) 12500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 36, 245, 14, 7, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (197111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [267, 4, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (175661) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 256, 268], ⟨areaIndex (0, 4, 7), true, ((mkRat (226989) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 263, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (99207) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 269, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (383111) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 262, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (3887) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [38, 21, 261, 254, 7, 272], ⟨areaIndex (3, 6, 7), true, ((mkRat (124961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 274, 11, 260, 5, 271], ⟨areaIndex (0, 4, 5), true, ((mkRat (178601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 274, 11, 260, 38, 272], ⟨areaIndex (3, 4, 5), false, ((mkRat (635473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [39, 275, 12, 254, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (52453) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [257, 264, 10, 276, 5, 254], ⟨areaIndex (0, 3, 5), true, ((mkRat (72257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [257, 264, 10, 276, 42, 255], ⟨areaIndex (4, 5, 8), false, ((mkRat (16291) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [277, 264, 25, 21, 5, 279], ⟨areaIndex (0, 3, 6), true, ((mkRat (7469) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [277, 264, 25, 21, 47, 280], ⟨areaIndex (4, 6, 8), false, ((mkRat (598183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 281], ⟨areaIndex (0, 4, 6), false, ((mkRat (29939) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 10, 281, 276, 283], ⟨areaIndex (0, 3, 5), true, ((mkRat (36129) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 11, 284, 271, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (89301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 281, 271, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (11849) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 11, 284, 268, 39], ⟨areaIndex (0, 5, 9), true, ((mkRat (111173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [272, 281, 21, 7, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (62481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 25, 286, 278], ⟨areaIndex (4, 5, 6), true, ((mkRat (20929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [287, 10, 35], ⟨areaIndex (0, 6, 9), true, ((mkRat (297173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [25, 288, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (155481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 291, 11, 284, 38, 272], ⟨areaIndex (3, 4, 5), false, ((mkRat (158867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 8, false⟩, [73, 27, 290, 281, 40, 14], ⟨areaIndex (0, 6, 8), false, ((mkRat (10354) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [283, 289, 10, 285, 42, 282], ⟨areaIndex (4, 5, 8), false, ((mkRat (325819) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [292, 289, 25, 21, 47, 294], ⟨areaIndex (4, 6, 8), false, ((mkRat (299091) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 270 (0, 2, 7) true, [((mkRat (-175661) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 7 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 272 (3, 4, 7) false, [((mkRat (-349207) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 273 (3, 4, 8) false, [((mkRat (-1383111) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 291 (3, 5, 7) false, [((mkRat (-155481) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 288 (3, 6, 7) false, [((mkRat (-62481) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 263 (3, 7, 9) true, [((mkRat (-52707) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 269 (3, 8, 9) true, [((mkRat (-197111) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 25 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 8 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-279) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (2641) 5000), (mkRat (1581) 5000), (mkRat (3049) 10000)), ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 251, (mkRat (9999) 100000)⟩, ⟨.record 31, (mkRat (93) 1000)⟩, ⟨.record 286, (mkRat (11849) 31250)⟩, ⟨.record 293, (mkRat (10354) 15625)⟩, ⟨.record 259, (mkRat (180009) 500000)⟩, ⟨.record 295, (mkRat (299091) 500000)⟩⟩, true, ⟨.record 283, (mkRat (29939) 40000)⟩⟩, [((mkRat (132089049) 100000000), [3, 7]), ((mkRat (-29939) 40000), [3, 11]), ((mkRat (-132089049) 100000000), [6]), ((mkRat (132089049) 100000000), [6, 11]), ((mkRat (-132089049) 100000000), [7, 10]), ((mkRat (29939) 40000), [10])]⟩],
    [⟨0, 2, true, ((mkRat (101391) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (6226) 15625))⟩,
    ⟨2, 2, false, ((mkRat (30891) 100000))⟩,
    ⟨2, 9, true, ((mkRat (755603) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (101391) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (176163) 200000))⟩,
    ⟨5, 8, true, ((mkRat (82663) 125000))⟩,
    ⟨6, 10, true, ((mkRat (32983) 62500))⟩,
    ⟨7, 9, false, ((mkRat (440341) 500000))⟩,
    ⟨8, 0, false, ((mkRat (916939) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (149043) 250000))⟩,
    ⟨10, 4, false, ((mkRat (600969) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (839647) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (364731) 500000))⟩,
    ⟨13, 11, true, ((mkRat (217721) 250000))⟩,
    ⟨14, 12, true, ((mkRat (20423) 62500))⟩,
    ⟨15, 13, false, ((mkRat (437483) 500000))⟩,
    ⟨16, 12, false, ((mkRat (697989) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (42523) 250000))⟩,
    ⟨18, 7, true, ((mkRat (4693) 20000))⟩,
    ⟨19, 4, true, ((mkRat (116661) 500000))⟩,
    ⟨20, 13, true, ((mkRat (727131) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (246499) 500000))⟩,
    ⟨22, 0, true, ((mkRat (6226) 15625))⟩,
    ⟨22, 1, false, ((mkRat (916939) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (198421) 500000))⟩,
    ⟨24, 7, false, ((mkRat (113329) 200000))⟩,
    ⟨0, 2, true, ((mkRat (6339) 62500))⟩,
    ⟨1, 1, true, ((mkRat (9973) 25000))⟩,
    ⟨2, 2, false, ((mkRat (141147) 500000))⟩,
    ⟨2, 9, true, ((mkRat (47567) 62500))⟩,
    ⟨3, 3, true, ((mkRat (6339) 62500))⟩,
    ⟨4, 10, false, ((mkRat (55041) 62500))⟩,
    ⟨5, 8, true, ((mkRat (16559) 25000))⟩,
    ⟨6, 10, true, ((mkRat (527777) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (220163) 250000))⟩,
    ⟨8, 0, false, ((mkRat (228421) 250000))⟩,
    ⟨9, 1, true, ((mkRat (411761) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (289883) 500000))⟩,
    ⟨10, 4, false, ((mkRat (75117) 125000))⟩,
    ⟨11, 6, false, ((mkRat (419817) 500000))⟩,
    ⟨13, 11, true, ((mkRat (218851) 250000))⟩,
    ⟨14, 12, true, ((mkRat (65991) 200000))⟩,
    ⟨15, 13, false, ((mkRat (218077) 250000))⟩,
    ⟨16, 12, false, ((mkRat (348769) 500000))⟩,
    ⟨17, 5, true, ((mkRat (5499) 31250))⟩,
    ⟨18, 7, true, ((mkRat (119159) 500000))⟩,
    ⟨19, 4, true, ((mkRat (237953) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (145493) 200000))⟩,
    ⟨21, 6, true, ((mkRat (99211) 200000))⟩,
    ⟨22, 0, true, ((mkRat (411761) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (228421) 250000))⟩,
    ⟨23, 3, false, ((mkRat (396819) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (20357) 200000))⟩,
    ⟨2, 2, false, ((mkRat (281799) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (380709) 500000))⟩,
    ⟨3, 3, true, ((mkRat (20357) 200000))⟩,
    ⟨4, 10, false, ((mkRat (220149) 250000))⟩,
    ⟨5, 8, true, ((mkRat (662929) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (528309) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (220147) 250000))⟩,
    ⟨8, 0, false, ((mkRat (909963) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (421703) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (285597) 500000))⟩,
    ⟨10, 4, false, ((mkRat (600719) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (839547) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (109539) 125000))⟩,
    ⟨14, 12, true, ((mkRat (66603) 200000))⟩,
    ⟨15, 13, false, ((mkRat (174211) 200000))⟩,
    ⟨16, 12, false, ((mkRat (348689) 500000))⟩,
    ⟨17, 5, true, ((mkRat (2229) 12500))⟩,
    ⟨18, 7, true, ((mkRat (239939) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (47971) 200000))⟩,
    ⟨20, 13, true, ((mkRat (145579) 200000))⟩,
    ⟨21, 6, true, ((mkRat (99493) 200000))⟩,
    ⟨22, 0, true, ((mkRat (421703) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (909963) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (396577) 1000000))⟩],
    [((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]⟩⟩

def bittt_node_rmmppppmppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-9037986519) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-3355494947) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-265687288489) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-54549325167) 200000000000)),
    .box (0, 4, 9) false ((mkRat (2485075747) 200000000000)),
    .box (0, 6, 8) true ((mkRat (3152538567) 50000000000)),
    .box (0, 6, 9) true ((mkRat (6612694127) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-137356184961) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-1356001723) 50000000000)),
    .box (1, 5, 7) true ((mkRat (2720346347) 40000000000)),
    .box (1, 5, 8) true ((mkRat (22600934941) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (15405026219) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-962172899) 40000000000)),
    .box (1, 6, 8) true ((mkRat (-98516720753) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (19262299713) 500000000000)),
    .box (2, 7, 9) true ((mkRat (6716889763) 100000000000)),
    .box (3, 4, 5) true ((mkRat (787375269) 12500000000)),
    .box (3, 5, 8) false ((mkRat (-21959478617) 250000000000)),
    .box (3, 5, 9) false ((mkRat (12618986991) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-16377182267) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-487015121) 50000000000)),
    .box (5, 7, 9) true ((mkRat (44396434307) 500000000000)),
    .box (6, 7, 9) true ((mkRat (47334911953) 1000000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (134727011207) 200000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (421703) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (279559148087) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (888244997977) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (78427013181) 250000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39585592551) 40000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (162622354347) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189245213687) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (92249906887) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (19785014577) 25000000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (116046498461) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (778803) 1000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (63888328913) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (139906507329) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139907944473) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (7999167781) 12500000000)))], #[⟨.relation (.fan (3, 4, 7) 9), [40, 20, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (513533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 11, 5, 8, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (17033) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [6, 9, 5, 10, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (6307) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [6, 13, 7, 12, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (136419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 45, 21, 4, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (7383) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [18, 47, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (53423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 6, 23, 4, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (291931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 24, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (136419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 46, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (150387) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [51, 20, 31, 4, 13, 49, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (176891) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 27, 6, 16, 2, 20, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (166613) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 49, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (188941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (37449) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [27, 53, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (54563) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 50, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (322419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 48, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (146423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 44, 47, 6, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (28331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 58, 10, 45, 4, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (169309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 59, 11, 47, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (105197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [55, 25, 9, 60, 4, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (143671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [36, 28, 13, 53, 6, 57, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (38117) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [39, 25, 21, 17, 4, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (37553) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [40, 27, 63, 20, 32, 33], ⟨areaIndex (0, 3, 9), false, ((mkRat (834603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [40, 27, 63, 20, 4, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (176119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 64], ⟨areaIndex (0, 4, 6), false, ((mkRat (186607) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [27, 66, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (44601) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [20, 63, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (75317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 64, 60, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (144741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 11, 64, 68, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (193587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [6, 13, 7, 51, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (178509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 70, 21, 4, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (4699) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [69, 73, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (30609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 54, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (103393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [20, 68, 27, 4, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (177383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 71, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (849) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 72, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (158009) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [78, 20, 31, 4, 13, 69, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (94579) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 69, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (7899) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 73], ⟨areaIndex (0, 4, 6), false, ((mkRat (23321) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [27, 76, 79], ⟨areaIndex (0, 4, 7), true, ((mkRat (459541) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 75, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (196393) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 74, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (77109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 71, 73, 6, 83], ⟨areaIndex (3, 6, 7), true, ((mkRat (62449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 84, 10, 70, 4, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (36679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 84, 10, 70, 32, 83], ⟨areaIndex (3, 4, 5), false, ((mkRat (315183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 85, 11, 73, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (204607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [81, 77, 9, 86, 4, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (29529) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [87, 77, 21, 17, 4, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (38207) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [40, 27, 75, 20, 4, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (89591) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 90], ⟨areaIndex (0, 4, 6), false, ((mkRat (185953) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [27, 91, 79], ⟨areaIndex (0, 4, 7), true, ((mkRat (23067) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 90, 86, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (7437) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 11, 90, 93, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (391491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 94, 21, 4, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (152989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [83, 96, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (62969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 80, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (42609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 95, 88], ⟨areaIndex (4, 5, 6), true, ((mkRat (110107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 79, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (79969) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [100, 20, 31, 4, 13, 83, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (11973) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 83, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (199109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 96], ⟨areaIndex (0, 4, 6), false, ((mkRat (743651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [83, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (467919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 98, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (79809) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 97, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (155969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 95, 96, 6, 105], ⟨areaIndex (3, 6, 7), true, ((mkRat (63453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 106, 10, 94, 4, 104], ⟨areaIndex (0, 4, 5), true, ((mkRat (46797) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 106, 10, 94, 32, 105], ⟨areaIndex (3, 4, 5), false, ((mkRat (311211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 107, 11, 96, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (203603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [103, 99, 9, 108, 4, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (18699) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [109, 99, 21, 17, 4, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (155069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [109, 99, 21, 17, 41, 42], ⟨areaIndex (4, 6, 8), false, ((mkRat (586111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 112], ⟨areaIndex (0, 4, 6), false, ((mkRat (741571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 112, 108, 114], ⟨areaIndex (0, 3, 5), true, ((mkRat (18817) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 11, 112, 104, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (394017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 115, 21, 4, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (15521) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [105, 117, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (127801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 102, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (53561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 116, 110], ⟨areaIndex (4, 5, 6), true, ((mkRat (111227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 101, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (80187) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [121, 20, 31, 4, 13, 105, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (192459) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 105, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (9987) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 117], ⟨areaIndex (0, 4, 6), false, ((mkRat (74143) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [105, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (237089) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 119, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (100061) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 118, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (313801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 116, 117, 6, 126], ⟨areaIndex (3, 6, 7), true, ((mkRat (127989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 127, 10, 115, 4, 125], ⟨areaIndex (0, 4, 5), true, ((mkRat (9469) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 127, 10, 115, 32, 126], ⟨areaIndex (3, 4, 5), false, ((mkRat (619133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 128, 11, 117, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (406123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [124, 120, 9, 129, 4, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (7553) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [124, 120, 9, 129, 36, 113], ⟨areaIndex (4, 5, 8), false, ((mkRat (639697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [130, 120, 21, 17, 4, 132], ⟨areaIndex (0, 3, 6), true, ((mkRat (78057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [130, 120, 21, 17, 41, 133], ⟨areaIndex (4, 6, 8), false, ((mkRat (585473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (370263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 134, 129, 136], ⟨areaIndex (0, 3, 5), true, ((mkRat (6059) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 11, 134, 125, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (19791) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 137, 21, 4, 130], ⟨areaIndex (0, 3, 6), true, ((mkRat (9761) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [126, 139, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (6419) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 123, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (214707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 138, 131], ⟨areaIndex (4, 5, 6), true, ((mkRat (111937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 11, 140, 9, 131], ⟨areaIndex (5, 6, 7), true, ((mkRat (93287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 122, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (20067) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [144, 20, 31, 4, 13, 126, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (192639) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 126, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (9993) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 139], ⟨areaIndex (0, 4, 6), false, ((mkRat (46279) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [126, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (475377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 143], ⟨areaIndex (0, 6, 7), true, ((mkRat (279287) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 141, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (400707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 140, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (314667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 138, 139, 6, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (128453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 151, 10, 137, 4, 148], ⟨areaIndex (0, 4, 5), true, ((mkRat (190151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 151, 10, 137, 32, 150], ⟨areaIndex (3, 4, 5), false, ((mkRat (617441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 152, 149, 139, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (101343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [147, 142, 9, 153, 4, 139], ⟨areaIndex (0, 3, 5), true, ((mkRat (75833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [147, 142, 9, 153, 36, 135], ⟨areaIndex (4, 5, 8), false, ((mkRat (639121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [154, 142, 21, 17, 4, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (156633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [154, 142, 21, 17, 41, 157], ⟨areaIndex (4, 6, 8), false, ((mkRat (292537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 158], ⟨areaIndex (0, 4, 6), false, ((mkRat (740007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 158, 153, 160], ⟨areaIndex (0, 3, 5), true, ((mkRat (151877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 149, 158, 148, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (396667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 161, 21, 4, 154], ⟨areaIndex (0, 3, 6), true, ((mkRat (19583) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [150, 163, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (128651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 146, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (42959) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 162, 155], ⟨areaIndex (4, 5, 6), true, ((mkRat (56169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 149, 164, 9, 155], ⟨areaIndex (5, 6, 7), true, ((mkRat (23397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 145, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (20071) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [168, 20, 31, 4, 13, 150, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (38541) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 150, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (199907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 163], ⟨areaIndex (0, 4, 6), false, ((mkRat (92497) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [150, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (1487) 3125))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 167], ⟨areaIndex (0, 6, 7), true, ((mkRat (69897) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 165, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (80159) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 164, 167], ⟨areaIndex (3, 5, 7), true, ((mkRat (315239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 162, 163, 6, 174], ⟨areaIndex (3, 6, 7), true, ((mkRat (25733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 175, 10, 161, 4, 172], ⟨areaIndex (0, 4, 5), true, ((mkRat (190473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 175, 10, 161, 32, 174], ⟨areaIndex (3, 4, 5), false, ((mkRat (308369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 176, 173, 163, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (404859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [171, 166, 9, 177, 4, 163], ⟨areaIndex (0, 3, 5), true, ((mkRat (3799) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [171, 166, 9, 177, 36, 159], ⟨areaIndex (4, 5, 8), false, ((mkRat (638829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [178, 166, 21, 17, 4, 180], ⟨areaIndex (0, 3, 6), true, ((mkRat (19607) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [178, 166, 21, 17, 41, 181], ⟨areaIndex (4, 6, 8), false, ((mkRat (584899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (92473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 182, 177, 184], ⟨areaIndex (0, 3, 5), true, ((mkRat (152049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 173, 182, 172, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (79443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 10, 185, 169, 33], ⟨areaIndex (0, 5, 9), true, ((mkRat (115411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 185, 21, 4, 178], ⟨areaIndex (0, 3, 6), true, ((mkRat (156869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [174, 188, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (32187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 170, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (214829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 186, 179], ⟨areaIndex (4, 5, 6), true, ((mkRat (112607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 173, 189, 9, 179], ⟨areaIndex (5, 6, 7), true, ((mkRat (46899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 169, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (8029) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [193, 20, 31, 4, 13, 174, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (192719) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 174, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (49979) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 188], ⟨areaIndex (0, 4, 6), false, ((mkRat (739771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [174, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (59491) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 192], ⟨areaIndex (0, 6, 7), true, ((mkRat (139899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [187, 9, 30], ⟨areaIndex (0, 6, 9), true, ((mkRat (301411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 190, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (400829) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 189, 192], ⟨areaIndex (3, 5, 7), true, ((mkRat (157773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 186, 188, 6, 200], ⟨areaIndex (3, 6, 7), true, ((mkRat (128753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 201, 10, 185, 4, 197], ⟨areaIndex (0, 4, 5), true, ((mkRat (19059) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 201, 10, 185, 32, 200], ⟨areaIndex (3, 4, 5), false, ((mkRat (616437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 202, 198, 188, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (404561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [65, 22, 199, 188, 193, 23, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (10053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [196, 191, 9, 203, 4, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (1901) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [196, 191, 9, 203, 36, 183], ⟨areaIndex (4, 5, 8), false, ((mkRat (638709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [204, 191, 21, 17, 4, 207], ⟨areaIndex (0, 3, 6), true, ((mkRat (3139) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [204, 191, 21, 17, 41, 208], ⟨areaIndex (4, 6, 8), false, ((mkRat (23393) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 209], ⟨areaIndex (0, 4, 6), false, ((mkRat (73969) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 209, 203, 211], ⟨areaIndex (0, 3, 5), true, ((mkRat (152117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 198, 209, 197, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (397517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 212, 21, 4, 204], ⟨areaIndex (0, 3, 6), true, ((mkRat (39239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [200, 214, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (32197) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 195, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (53709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 213, 205], ⟨areaIndex (4, 5, 6), true, ((mkRat (112759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 198, 215, 9, 205], ⟨areaIndex (5, 6, 7), true, ((mkRat (3757) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 194, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (160583) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [219, 20, 31, 4, 13, 200, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (48181) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 200, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (199919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 214], ⟨areaIndex (0, 4, 6), false, ((mkRat (184921) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [200, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (237981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 218], ⟨areaIndex (0, 6, 7), true, ((mkRat (11197) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 216, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (100209) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 215, 218], ⟨areaIndex (3, 5, 7), true, ((mkRat (315713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 17, 213, 214, 6, 225], ⟨areaIndex (3, 6, 7), true, ((mkRat (128789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 226, 10, 212, 4, 223], ⟨areaIndex (0, 4, 5), true, ((mkRat (47659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 226, 10, 212, 32, 225], ⟨areaIndex (3, 4, 5), false, ((mkRat (1926) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 227, 224, 214, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (202199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [222, 217, 9, 228, 4, 214], ⟨areaIndex (0, 3, 5), true, ((mkRat (15213) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [222, 217, 9, 228, 36, 210], ⟨areaIndex (4, 5, 8), false, ((mkRat (638659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [229, 217, 21, 17, 4, 231], ⟨areaIndex (0, 3, 6), true, ((mkRat (39247) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [229, 217, 21, 17, 41, 232], ⟨areaIndex (4, 6, 8), false, ((mkRat (146199) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 233], ⟨areaIndex (0, 4, 6), false, ((mkRat (184913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 233, 228, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (9509) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 224, 233, 223, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (99421) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 236, 21, 4, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (15699) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [225, 238, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (128803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 221, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (107419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 237, 230], ⟨areaIndex (4, 5, 6), true, ((mkRat (112843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 224, 239, 9, 230], ⟨areaIndex (5, 6, 7), true, ((mkRat (18799) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 220, 6, 31, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (20073) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [243, 20, 31, 4, 13, 225, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (7709) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 31, 225, 13, 6, 28, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (2499) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 238], ⟨areaIndex (0, 4, 6), false, ((mkRat (14793) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [225, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (475969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 242], ⟨areaIndex (0, 6, 7), true, ((mkRat (55999) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 240, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (200419) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 245, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (1206) 3125))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 239, 242], ⟨areaIndex (3, 5, 7), true, ((mkRat (157899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 251, 10, 236, 4, 247], ⟨areaIndex (0, 4, 5), true, ((mkRat (190653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 251, 10, 236, 32, 249], ⟨areaIndex (3, 4, 5), false, ((mkRat (616273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [33, 239, 248, 238, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (202157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [246, 241, 9, 252, 4, 238], ⟨areaIndex (0, 3, 5), true, ((mkRat (152149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [246, 241, 9, 252, 36, 234], ⟨areaIndex (4, 5, 8), false, ((mkRat (7983) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [253, 241, 21, 17, 4, 255], ⟨areaIndex (0, 3, 6), true, ((mkRat (78501) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [253, 241, 21, 17, 41, 256], ⟨areaIndex (4, 6, 8), false, ((mkRat (36549) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [40, 27, 240, 20, 4, 247], ⟨areaIndex (0, 4, 9), true, ((mkRat (90683) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [32, 17, 257], ⟨areaIndex (0, 4, 6), false, ((mkRat (369819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 259, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (183683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 257, 252, 260], ⟨areaIndex (0, 3, 5), true, ((mkRat (30431) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 248, 257, 247, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (39777) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 10, 262, 244, 33], ⟨areaIndex (0, 5, 9), true, ((mkRat (1443) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 262, 21, 4, 253], ⟨areaIndex (0, 3, 6), true, ((mkRat (157003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [249, 265, 17, 6, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (128809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [23, 7, 245, 6, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (214839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [17, 9, 21, 263, 254], ⟨areaIndex (4, 5, 6), true, ((mkRat (56443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [21, 248, 266, 9, 254], ⟨areaIndex (5, 6, 7), true, ((mkRat (5877) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 32, 265], ⟨areaIndex (0, 4, 6), false, ((mkRat (739637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [249, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (475971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 269], ⟨areaIndex (0, 6, 7), true, ((mkRat (8751) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [264, 9, 30], ⟨areaIndex (0, 6, 9), true, ((mkRat (942) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 267, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (400839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 266, 269], ⟨areaIndex (3, 5, 7), true, ((mkRat (315841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [33, 275, 10, 262, 4, 271], ⟨areaIndex (0, 4, 5), true, ((mkRat (9533) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [33, 275, 10, 262, 32, 274], ⟨areaIndex (3, 4, 5), false, ((mkRat (308127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [33, 266, 272, 265, 4, 271], ⟨areaIndex (0, 4, 6), true, ((mkRat (99453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 8, false⟩, [65, 22, 273, 265, 34, 13], ⟨areaIndex (0, 6, 8), false, ((mkRat (161323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [270, 268, 9, 276, 36, 258], ⟨areaIndex (4, 5, 8), false, ((mkRat (79829) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [277, 268, 21, 17, 41, 280], ⟨areaIndex (4, 6, 8), false, ((mkRat (29239) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 6 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 274 (3, 4, 7) false, [((mkRat (-1400839) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 250 (3, 4, 8) false, [((mkRat (-4331) 3125), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 275 (3, 5, 7) false, [((mkRat (-315841) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 266 (3, 6, 7) false, [((mkRat (-128809) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 31 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 245 (3, 8, 9) true, [((mkRat (-2499) 12500), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 21 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 272 (0, 6, 7) true, [((mkRat (-8751) 31250), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (5291) 10000), (mkRat (317) 1000), (mkRat (3049) 10000)), ⟨.record 272, (mkRat (8751) 31250)⟩, ⟨.record 206, (mkRat (10053) 100000)⟩, ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 278, (mkRat (99453) 250000)⟩, ⟨.record 279, (mkRat (161323) 250000)⟩, ⟨.record 261, (mkRat (183683) 500000)⟩, ⟨.record 281, (mkRat (29239) 50000)⟩⟩, true, ⟨.record 270, (mkRat (739637) 1000000)⟩⟩, [((mkRat (1324801) 1000000), [3, 7]), ((mkRat (-739637) 1000000), [3, 11]), ((mkRat (-1324801) 1000000), [6]), ((mkRat (1324801) 1000000), [6, 11]), ((mkRat (-1324801) 1000000), [7, 10]), ((mkRat (739637) 1000000), [10])]⟩],
    [⟨0, 2, true, ((mkRat (102201) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (281461) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (95219) 125000))⟩,
    ⟨2, 3, true, ((mkRat (102201) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (880523) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (668081) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (133013) 250000))⟩,
    ⟨6, 9, false, ((mkRat (880513) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (227297) 250000))⟩,
    ⟨8, 1, true, ((mkRat (425621) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (70917) 125000))⟩,
    ⟨9, 4, false, ((mkRat (297099) 500000))⟩,
    ⟨10, 6, false, ((mkRat (834503) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (877431) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (83683) 250000))⟩,
    ⟨13, 13, false, ((mkRat (435149) 500000))⟩,
    ⟨14, 12, false, ((mkRat (694057) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (180407) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (60393) 250000))⟩,
    ⟨17, 4, true, ((mkRat (121251) 500000))⟩,
    ⟨18, 13, true, ((mkRat (728209) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (501323) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (425621) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (227297) 250000))⟩,
    ⟨21, 3, false, ((mkRat (396297) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (558301) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102289) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (139589) 500000))⟩,
    ⟨1, 9, true, ((mkRat (762337) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (102289) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (440249) 500000))⟩,
    ⟨4, 8, true, ((mkRat (10442) 15625))⟩,
    ⟨5, 10, true, ((mkRat (266091) 500000))⟩,
    ⟨6, 9, false, ((mkRat (176099) 200000))⟩,
    ⟨7, 0, false, ((mkRat (908249) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (26899) 62500))⟩,
    ⟨8, 5, false, ((mkRat (563709) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (594143) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (10431) 12500))⟩,
    ⟨11, 11, true, ((mkRat (878131) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (335587) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (869851) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (693979) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (11353) 62500))⟩,
    ⟨16, 7, true, ((mkRat (121201) 500000))⟩,
    ⟨17, 4, true, ((mkRat (243491) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (364163) 500000))⟩,
    ⟨19, 6, true, ((mkRat (25101) 50000))⟩,
    ⟨20, 0, true, ((mkRat (26899) 62500))⟩,
    ⟨20, 1, false, ((mkRat (908249) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (198119) 500000))⟩,
    ⟨0, 2, true, ((mkRat (51197) 500000))⟩,
    ⟨1, 2, false, ((mkRat (34883) 125000))⟩,
    ⟨1, 9, true, ((mkRat (190607) 250000))⟩,
    ⟨2, 3, true, ((mkRat (51197) 500000))⟩,
    ⟨3, 10, false, ((mkRat (880479) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (668463) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (532337) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (220119) 250000))⟩,
    ⟨7, 0, false, ((mkRat (907669) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (432507) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (561939) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (297039) 500000))⟩,
    ⟨10, 6, false, ((mkRat (417227) 500000))⟩,
    ⟨11, 11, true, ((mkRat (878397) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (336151) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (86961) 100000))⟩,
    ⟨14, 12, false, ((mkRat (693929) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (91091) 500000))⟩,
    ⟨16, 7, true, ((mkRat (242787) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (121969) 500000))⟩,
    ⟨18, 13, true, ((mkRat (728419) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (502371) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (432507) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (907669) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (49521) 125000))⟩],
    [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]⟩⟩

def bittt_node_rmmppppmppStage0Input : Box := [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]

def bittt_node_rmmppppmppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmppStage0SignData1 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmppStage0Facts1 : List SFact := bittt_node_rmmppppmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts0
theorem bittt_node_rmmppppmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts0 bittt_node_rmmppppmppStage0SignData1 = some bittt_node_rmmppppmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmppStage0SignData2 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmppStage0Facts2 : List SFact := bittt_node_rmmppppmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts1
theorem bittt_node_rmmppppmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts1 bittt_node_rmmppppmppStage0SignData2 = some bittt_node_rmmppppmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmppStage0SignData3 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmppStage0Facts3 : List SFact := bittt_node_rmmppppmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts2
theorem bittt_node_rmmppppmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts2 bittt_node_rmmppppmppStage0SignData3 = some bittt_node_rmmppppmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmppStage0SignData4 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmppStage0Facts4 : List SFact := bittt_node_rmmppppmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts3
theorem bittt_node_rmmppppmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts3 bittt_node_rmmppppmppStage0SignData4 = some bittt_node_rmmppppmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmppStage0SignData5 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 32).take 8
def bittt_node_rmmppppmppStage0Facts5 : List SFact := bittt_node_rmmppppmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts4
theorem bittt_node_rmmppppmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts4 bittt_node_rmmppppmppStage0SignData5 = some bittt_node_rmmppppmppStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppppmppStage0SignData6 : List SignStep := (bittt_node_rmmppppmppStage0.signs.drop 40).take 2
def bittt_node_rmmppppmppStage0Facts6 : List SFact := bittt_node_rmmppppmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage0Facts5
theorem bittt_node_rmmppppmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts5 bittt_node_rmmppppmppStage0SignData6 = some bittt_node_rmmppppmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts0 bittt_node_rmmppppmppStage0.signs = some bittt_node_rmmppppmppStage0Facts6 := by
  let chunks := bittt_node_rmmppppmppStage0SignData1 ++ (bittt_node_rmmppppmppStage0SignData2 ++ (bittt_node_rmmppppmppStage0SignData3 ++ (bittt_node_rmmppppmppStage0SignData4 ++ (bittt_node_rmmppppmppStage0SignData5 ++ (bittt_node_rmmppppmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts0 steps = some bittt_node_rmmppppmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmppStage0Signs4_checked (replaySigns_compose bittt_node_rmmppppmppStage0Signs5_checked (bittt_node_rmmppppmppStage0Signs6_checked))))))

theorem bittt_node_rmmppppmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmppStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Seeds_checked : bittt_node_rmmppppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage0Seeds0_checked, bittt_node_rmmppppmppStage0Seeds1_checked, bittt_node_rmmppppmppStage0Seeds2_checked, bittt_node_rmmppppmppStage0Seeds3_checked, bittt_node_rmmppppmppStage0Seeds4_checked, bittt_node_rmmppppmppStage0Seeds5_checked, bittt_node_rmmppppmppStage0Seeds6_checked]

def bittt_node_rmmppppmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (77999) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (23695550207) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (17524179743) 20000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (5999701823) 50000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (183447) 200000))⟩,
    ⟨34, false, ((mkRat (990854711839) 1000000000000))⟩,
    ⟨37, false, ((mkRat (411792471617) 500000000000))⟩,
    ⟨38, false, ((mkRat (477489323279) 500000000000))⟩,
    ⟨47, false, ((mkRat (9280759249) 10000000000))⟩,
    ⟨48, false, ((mkRat (798741088563) 1000000000000))⟩,
    ⟨67, false, ((mkRat (621828818297) 1000000000000))⟩,
    ⟨137, false, ((mkRat (393029) 500000))⟩,
    ⟨345, false, ((mkRat (334614373407) 500000000000))⟩,
    ⟨347, false, ((mkRat (355443243701) 500000000000))⟩,
    ⟨348, false, ((mkRat (710891009247) 1000000000000))⟩,
    ⟨458, false, ((mkRat (328026448089) 500000000000))⟩,
    ⟨49, false, ((mkRat (306371) 500000))⟩,
    ⟨379, false, ((mkRat (524887) 1000000))⟩,
    ⟨46, true, ((mkRat (82083) 250000))⟩,
    ⟨35, true, ((mkRat (58851) 500000))⟩,
    ⟨79, true, ((mkRat (135169) 1000000))⟩,
    ⟨36, true, ((mkRat (138119) 1000000))⟩,
    ⟨367, true, ((mkRat (26007) 250000))⟩,
    ⟨347, true, ((mkRat (288083) 1000000))⟩,
    ⟨379, true, ((mkRat (135169) 1000000))⟩,
    ⟨134, true, ((mkRat (147103) 1000000))⟩,
    ⟨78, true, ((mkRat (4591) 31250))⟩,
    ⟨79, true, ((mkRat (171533) 1000000))⟩,
    ⟨49, true, ((mkRat (39071) 250000))⟩,
    ⟨389, true, ((mkRat (93107) 500000))⟩,
    ⟨46, false, ((mkRat (94967) 125000))⟩,
    ⟨47, true, ((mkRat (420817) 1000000))⟩,
    ⟨347, true, ((mkRat (321169) 1000000))⟩,
    ⟨357, true, ((mkRat (72507) 250000))⟩,
    ⟨367, true, ((mkRat (54953) 500000))⟩,
    ⟨45, true, ((mkRat (159083) 1000000))⟩,
    ⟨36, false, ((mkRat (434679) 1000000))⟩,
    ⟨35, true, ((mkRat (68089) 500000))⟩,
    ⟨379, true, ((mkRat (94771) 500000))⟩,
    ⟨36, true, ((mkRat (140687) 1000000))⟩,
    ⟨39, false, ((mkRat (419673) 500000))⟩,
    ⟨49, true, ((mkRat (2121) 12500))⟩,
    ⟨46, false, ((mkRat (47323) 62500))⟩,
    ⟨47, true, ((mkRat (434213) 1000000))⟩,
    ⟨347, true, ((mkRat (187771) 500000))⟩,
    ⟨35, true, ((mkRat (6859) 50000))⟩,
    ⟨46, true, ((mkRat (371) 1000))⟩,
    ⟨79, true, ((mkRat (43587) 250000))⟩,
    ⟨36, true, ((mkRat (70413) 500000))⟩,
    ⟨367, true, ((mkRat (118511) 1000000))⟩,
    ⟨379, true, ((mkRat (202909) 1000000))⟩,
    ⟨49, true, ((mkRat (21429) 125000))⟩,
    ⟨456, true, ((mkRat (99273) 1000000))⟩,
    ⟨78, true, ((mkRat (76927) 500000))⟩,
    ⟨79, true, ((mkRat (183883) 1000000))⟩,
    ⟨389, true, ((mkRat (97489) 500000))⟩,
    ⟨46, false, ((mkRat (757029) 1000000))⟩,
    ⟨47, true, ((mkRat (89663) 200000))⟩,
    ⟨347, true, ((mkRat (388909) 1000000))⟩,
    ⟨357, true, ((mkRat (304511) 1000000))⟩,
    ⟨367, true, ((mkRat (120411) 1000000))⟩,
    ⟨45, true, ((mkRat (34723) 200000))⟩,
    ⟨345, false, ((mkRat (649147) 1000000))⟩,
    ⟨36, false, ((mkRat (212087) 500000))⟩,
    ⟨35, true, ((mkRat (139937) 1000000))⟩,
    ⟨36, true, ((mkRat (72789) 500000))⟩,
    ⟨468, false, ((mkRat (601189) 1000000))⟩,
    ⟨49, true, ((mkRat (173277) 1000000))⟩,
    ⟨46, false, ((mkRat (752277) 1000000))⟩,
    ⟨47, true, ((mkRat (5627) 12500))⟩,
    ⟨35, true, ((mkRat (70959) 500000))⟩,
    ⟨46, true, ((mkRat (376397) 1000000))⟩,
    ⟨36, true, ((mkRat (145861) 1000000))⟩,
    ⟨367, true, ((mkRat (122387) 1000000))⟩,
    ⟨379, true, ((mkRat (104639) 500000))⟩,
    ⟨49, true, ((mkRat (173519) 1000000))⟩,
    ⟨456, true, ((mkRat (20583) 200000))⟩,
    ⟨78, true, ((mkRat (19443) 125000))⟩,
    ⟨79, true, ((mkRat (185853) 1000000))⟩,
    ⟨389, true, ((mkRat (196317) 1000000))⟩,
    ⟨46, false, ((mkRat (375997) 500000))⟩,
    ⟨47, true, ((mkRat (113093) 250000))⟩,
    ⟨347, true, ((mkRat (197639) 500000))⟩,
    ⟨357, true, ((mkRat (308387) 1000000))⟩,
    ⟨367, true, ((mkRat (4933) 40000))⟩,
    ⟨45, true, ((mkRat (176893) 1000000))⟩,
    ⟨345, false, ((mkRat (40007) 62500))⟩,
    ⟨36, false, ((mkRat (21063) 50000))⟩,
    ⟨35, true, ((mkRat (8917) 62500))⟩,
    ⟨458, false, ((mkRat (65349) 100000))⟩,
    ⟨36, true, ((mkRat (14803) 100000))⟩,
    ⟨468, false, ((mkRat (599269) 1000000))⟩,
    ⟨49, true, ((mkRat (10863) 62500))⟩,
    ⟨46, false, ((mkRat (29993) 40000))⟩,
    ⟨47, true, ((mkRat (452661) 1000000))⟩,
    ⟨35, true, ((mkRat (143597) 1000000))⟩,
    ⟨46, true, ((mkRat (378187) 1000000))⟩,
    ⟨36, true, ((mkRat (37041) 250000))⟩,
    ⟨367, true, ((mkRat (31061) 250000))⟩,
    ⟨379, true, ((mkRat (210251) 1000000))⟩,
    ⟨49, true, ((mkRat (86923) 500000))⟩,
    ⟨456, true, ((mkRat (52011) 500000))⟩,
    ⟨78, true, ((mkRat (155893) 1000000))⟩,
    ⟨79, true, ((mkRat (46683) 250000))⟩,
    ⟨389, true, ((mkRat (49239) 250000))⟩,
    ⟨46, false, ((mkRat (749691) 1000000))⟩,
    ⟨47, true, ((mkRat (226789) 500000))⟩,
    ⟨347, true, ((mkRat (396251) 1000000))⟩,
    ⟨357, true, ((mkRat (77561) 250000))⟩,
    ⟨367, true, ((mkRat (124389) 1000000))⟩,
    ⟨45, true, ((mkRat (89013) 500000))⟩,
    ⟨345, false, ((mkRat (637117) 1000000))⟩,
    ⟨36, false, ((mkRat (105049) 250000))⟩,
    ⟨35, true, ((mkRat (71939) 500000))⟩,
    ⟨458, false, ((mkRat (652289) 1000000))⟩,
    ⟨36, true, ((mkRat (74451) 500000))⟩,
    ⟨468, false, ((mkRat (598569) 1000000))⟩,
    ⟨49, true, ((mkRat (86983) 500000))⟩,
    ⟨46, false, ((mkRat (748953) 1000000))⟩,
    ⟨47, true, ((mkRat (226849) 500000))⟩,
    ⟨35, true, ((mkRat (28839) 200000))⟩,
    ⟨46, true, ((mkRat (189427) 500000))⟩,
    ⟨36, true, ((mkRat (37237) 250000))⟩,
    ⟨367, true, ((mkRat (124703) 1000000))⟩,
    ⟨379, true, ((mkRat (52679) 250000))⟩,
    ⟨49, true, ((mkRat (173981) 1000000))⟩,
    ⟨456, true, ((mkRat (104433) 1000000))⟩,
    ⟨78, true, ((mkRat (9753) 62500))⟩,
    ⟨79, true, ((mkRat (186879) 1000000))⟩,
    ⟨389, true, ((mkRat (197053) 1000000))⟩,
    ⟨46, false, ((mkRat (748907) 1000000))⟩,
    ⟨47, true, ((mkRat (22693) 50000))⟩,
    ⟨347, true, ((mkRat (99179) 250000))⟩,
    ⟨357, true, ((mkRat (310703) 1000000))⟩,
    ⟨367, true, ((mkRat (124773) 1000000))⟩,
    ⟨45, true, ((mkRat (35681) 200000))⟩,
    ⟨345, false, ((mkRat (159007) 250000))⟩,
    ⟨36, false, ((mkRat (104953) 250000))⟩,
    ⟨35, true, ((mkRat (14429) 100000))⟩,
    ⟨458, false, ((mkRat (162967) 250000))⟩,
    ⟨36, true, ((mkRat (149217) 1000000))⟩,
    ⟨468, false, ((mkRat (119663) 200000))⟩,
    ⟨49, true, ((mkRat (174003) 1000000))⟩,
    ⟨46, false, ((mkRat (374319) 500000))⟩,
    ⟨47, true, ((mkRat (226941) 500000))⟩,
    ⟨35, true, ((mkRat (72203) 500000))⟩,
    ⟨46, true, ((mkRat (379061) 1000000))⟩,
    ⟨36, true, ((mkRat (74617) 500000))⟩,
    ⟨367, true, ((mkRat (124887) 1000000))⟩,
    ⟨379, true, ((mkRat (105393) 500000))⟩,
    ⟨49, true, ((mkRat (34801) 200000))⟩,
    ⟨456, true, ((mkRat (52287) 500000))⟩,
    ⟨78, true, ((mkRat (6243) 40000))⟩,
    ⟨79, true, ((mkRat (2921) 15625))⟩,
    ⟨389, true, ((mkRat (1971) 10000))⟩,
    ⟨46, false, ((mkRat (748621) 1000000))⟩,
    ⟨47, true, ((mkRat (453949) 1000000))⟩,
    ⟨347, true, ((mkRat (198393) 500000))⟩,
    ⟨357, true, ((mkRat (310887) 1000000))⟩,
    ⟨367, true, ((mkRat (62449) 500000))⟩,
    ⟨45, true, ((mkRat (178537) 1000000))⟩,
    ⟨345, false, ((mkRat (31783) 50000))⟩,
    ⟨36, false, ((mkRat (419687) 1000000))⟩,
    ⟨35, true, ((mkRat (3611) 25000))⟩,
    ⟨458, false, ((mkRat (162929) 250000))⟩,
    ⟨36, true, ((mkRat (5973) 40000))⟩,
    ⟨468, false, ((mkRat (598227) 1000000))⟩,
    ⟨49, true, ((mkRat (87007) 500000))⟩,
    ⟨46, false, ((mkRat (74853) 100000))⟩,
    ⟨47, true, ((mkRat (226979) 500000))⟩,
    ⟨35, true, ((mkRat (144479) 1000000))⟩,
    ⟨46, true, ((mkRat (189567) 500000))⟩,
    ⟨234, true, ((mkRat (143747) 1000000))⟩,
    ⟨36, true, ((mkRat (149331) 1000000))⟩,
    ⟨367, true, ((mkRat (124937) 1000000))⟩,
    ⟨379, true, ((mkRat (10541) 50000))⟩,
    ⟨49, true, ((mkRat (34803) 200000))⟩,
    ⟨456, true, ((mkRat (104621) 1000000))⟩,
    ⟨78, true, ((mkRat (78043) 500000))⟩,
    ⟨79, true, ((mkRat (93477) 500000))⟩,
    ⟨389, true, ((mkRat (197107) 1000000))⟩,
    ⟨46, false, ((mkRat (187131) 250000))⟩,
    ⟨47, true, ((mkRat (453969) 1000000))⟩,
    ⟨347, true, ((mkRat (19841) 50000))⟩,
    ⟨357, true, ((mkRat (310937) 1000000))⟩,
    ⟨367, true, ((mkRat (62471) 500000))⟩,
    ⟨45, true, ((mkRat (8929) 50000))⟩,
    ⟨59, true, ((mkRat (111163) 1000000))⟩,
    ⟨345, false, ((mkRat (635531) 1000000))⟩,
    ⟨36, false, ((mkRat (419643) 1000000))⟩,
    ⟨145, true, ((mkRat (20033) 200000))⟩,
    ⟨35, true, ((mkRat (14449) 100000))⟩,
    ⟨235, true, ((mkRat (19861) 200000))⟩,
    ⟨458, false, ((mkRat (130333) 200000))⟩,
    ⟨36, true, ((mkRat (149363) 1000000))⟩,
    ⟨468, false, ((mkRat (598197) 1000000))⟩,
    ⟨49, true, ((mkRat (174017) 1000000))⟩,
    ⟨46, false, ((mkRat (187123) 250000))⟩,
    ⟨47, true, ((mkRat (453971) 1000000))⟩,
    ⟨35, true, ((mkRat (18063) 125000))⟩,
    ⟨46, true, ((mkRat (379157) 1000000))⟩,
    ⟨59, true, ((mkRat (111169) 1000000))⟩,
    ⟨36, true, ((mkRat (29873) 200000))⟩,
    ⟨367, true, ((mkRat (24991) 200000))⟩,
    ⟨379, true, ((mkRat (8433) 40000))⟩,
    ⟨456, true, ((mkRat (104637) 1000000))⟩,
    ⟨78, true, ((mkRat (19511) 125000))⟩,
    ⟨79, true, ((mkRat (186959) 1000000))⟩,
    ⟨389, true, ((mkRat (19711) 100000))⟩,
    ⟨46, false, ((mkRat (74849) 100000))⟩,
    ⟨47, true, ((mkRat (56747) 125000))⟩,
    ⟨69, true, ((mkRat (297169) 1000000))⟩,
    ⟨347, true, ((mkRat (15873) 40000))⟩,
    ⟨357, true, ((mkRat (62191) 200000))⟩,
    ⟨367, true, ((mkRat (31239) 250000))⟩,
    ⟨45, true, ((mkRat (35719) 200000))⟩,
    ⟨345, false, ((mkRat (19859) 31250))⟩,
    ⟨36, false, ((mkRat (419629) 1000000))⟩,
    ⟨678, true, ((mkRat (9999) 100000))⟩,
    ⟨35, true, ((mkRat (36127) 250000))⟩,
    ⟨458, false, ((mkRat (651647) 1000000))⟩,
    ⟨36, true, ((mkRat (2334) 15625))⟩,
    ⟨468, false, ((mkRat (598187) 1000000))⟩,
    ⟨49, true, ((mkRat (87009) 500000))⟩,
    ⟨46, false, ((mkRat (748479) 1000000))⟩,
    ⟨47, true, ((mkRat (453977) 1000000))⟩,
    ⟨48, true, ((mkRat (180009) 500000))⟩,
    ⟨35, true, ((mkRat (144513) 1000000))⟩,
    ⟨46, true, ((mkRat (189583) 500000))⟩,
    ⟨367, true, ((mkRat (781) 6250))⟩,
    ⟨379, true, ((mkRat (52707) 250000))⟩,
    ⟨456, true, ((mkRat (104643) 1000000))⟩,
    ⟨78, true, ((mkRat (156089) 1000000))⟩,
    ⟨245, true, ((mkRat (117901) 1000000))⟩,
    ⟨257, true, ((mkRat (82661) 500000))⟩,
    ⟨79, true, ((mkRat (2337) 12500))⟩,
    ⟨389, true, ((mkRat (197111) 1000000))⟩,
    ⟨27, true, ((mkRat (175661) 500000))⟩,
    ⟨47, true, ((mkRat (226989) 500000))⟩,
    ⟨347, true, ((mkRat (99207) 250000))⟩,
    ⟨348, true, ((mkRat (383111) 1000000))⟩,
    ⟨357, true, ((mkRat (3887) 12500))⟩,
    ⟨367, true, ((mkRat (124961) 1000000))⟩,
    ⟨45, true, ((mkRat (178601) 1000000))⟩,
    ⟨345, false, ((mkRat (635473) 1000000))⟩,
    ⟨36, false, ((mkRat (52453) 125000))⟩,
    ⟨35, true, ((mkRat (72257) 500000))⟩,
    ⟨458, false, ((mkRat (16291) 25000))⟩,
    ⟨36, true, ((mkRat (7469) 50000))⟩,
    ⟨468, false, ((mkRat (598183) 1000000))⟩,
    ⟨46, false, ((mkRat (29939) 40000))⟩,
    ⟨35, true, ((mkRat (36129) 250000))⟩,
    ⟨45, true, ((mkRat (89301) 500000))⟩,
    ⟨46, true, ((mkRat (11849) 31250))⟩,
    ⟨59, true, ((mkRat (111173) 1000000))⟩,
    ⟨367, true, ((mkRat (62481) 500000))⟩,
    ⟨456, true, ((mkRat (20929) 200000))⟩,
    ⟨69, true, ((mkRat (297173) 1000000))⟩,
    ⟨357, true, ((mkRat (155481) 500000))⟩,
    ⟨345, false, ((mkRat (158867) 250000))⟩,
    ⟨68, false, ((mkRat (10354) 15625))⟩,
    ⟨458, false, ((mkRat (325819) 500000))⟩,
    ⟨468, false, ((mkRat (299091) 500000))⟩]
theorem bittt_node_rmmppppmppStage0Records_eq : bittt_node_rmmppppmppStage0Records = bittt_node_rmmppppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmppStage0Area0_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area1_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area2_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area3_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area4_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area5_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area6_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area7_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area8_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area9_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area10_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area11_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area12_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area13_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area14_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area15_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area16_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area17_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area18_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area19_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area20_checked :
    bittt_node_rmmppppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records (240,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Area_checked :
    bittt_node_rmmppppmppStage0.area.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 7)] bittt_node_rmmppppmppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage0Area0_checked, bittt_node_rmmppppmppStage0Area1_checked, bittt_node_rmmppppmppStage0Area2_checked, bittt_node_rmmppppmppStage0Area3_checked, bittt_node_rmmppppmppStage0Area4_checked, bittt_node_rmmppppmppStage0Area5_checked, bittt_node_rmmppppmppStage0Area6_checked, bittt_node_rmmppppmppStage0Area7_checked, bittt_node_rmmppppmppStage0Area8_checked, bittt_node_rmmppppmppStage0Area9_checked, bittt_node_rmmppppmppStage0Area10_checked, bittt_node_rmmppppmppStage0Area11_checked, bittt_node_rmmppppmppStage0Area12_checked, bittt_node_rmmppppmppStage0Area13_checked, bittt_node_rmmppppmppStage0Area14_checked, bittt_node_rmmppppmppStage0Area15_checked, bittt_node_rmmppppmppStage0Area16_checked, bittt_node_rmmppppmppStage0Area17_checked, bittt_node_rmmppppmppStage0Area18_checked, bittt_node_rmmppppmppStage0Area19_checked, bittt_node_rmmppppmppStage0Area20_checked]

theorem bittt_node_rmmppppmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmppStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Factors_checked : bittt_node_rmmppppmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage0Factors0_checked, bittt_node_rmmppppmppStage0Factors1_checked, bittt_node_rmmppppmppStage0Factors2_checked, bittt_node_rmmppppmppStage0Factors3_checked]

def bittt_node_rmmppppmppStage0CutData1 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmppStage0CutBox1 : Box := [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (6226) 15625), (mkRat (183447) 200000)), ((mkRat (101391) 1000000), (mkRat (30891) 100000)), ((mkRat (101391) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (755603) 1000000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0CutData1 = some bittt_node_rmmppppmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData2 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmppStage0CutBox2 : Box := [((mkRat (77999) 200000), (mkRat (916939) 1000000)), ((mkRat (6226) 15625), (mkRat (183447) 200000)), ((mkRat (101391) 1000000), (mkRat (30891) 100000)), ((mkRat (101391) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (82663) 125000), 1), ((mkRat (755603) 1000000), (mkRat (440341) 500000)), ((mkRat (32983) 62500), (mkRat (176163) 200000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox1 bittt_node_rmmppppmppStage0CutData2 = some bittt_node_rmmppppmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData3 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmppStage0CutBox3 : Box := [((mkRat (77999) 200000), (mkRat (916939) 1000000)), ((mkRat (6226) 15625), (mkRat (183447) 200000)), ((mkRat (101391) 1000000), (mkRat (30891) 100000)), ((mkRat (101391) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (600969) 1000000)), ((mkRat (82697) 500000), (mkRat (149043) 250000)), ((mkRat (236433) 500000), (mkRat (839647) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (82663) 125000), 1), ((mkRat (755603) 1000000), (mkRat (440341) 500000)), ((mkRat (32983) 62500), (mkRat (176163) 200000)), ((mkRat (217721) 250000), 1), ((mkRat (64041) 200000), (mkRat (364731) 500000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox2 bittt_node_rmmppppmppStage0CutData3 = some bittt_node_rmmppppmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData4 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmppStage0CutBox4 : Box := [((mkRat (77999) 200000), (mkRat (916939) 1000000)), ((mkRat (6226) 15625), (mkRat (183447) 200000)), ((mkRat (101391) 1000000), (mkRat (30891) 100000)), ((mkRat (101391) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (600969) 1000000)), ((mkRat (42523) 250000), (mkRat (149043) 250000)), ((mkRat (236433) 500000), (mkRat (839647) 1000000)), ((mkRat (4693) 20000), (mkRat (114847) 200000)), ((mkRat (82663) 125000), 1), ((mkRat (755603) 1000000), (mkRat (440341) 500000)), ((mkRat (32983) 62500), (mkRat (176163) 200000)), ((mkRat (217721) 250000), 1), ((mkRat (20423) 62500), (mkRat (697989) 1000000)), ((mkRat (724621) 1000000), (mkRat (437483) 500000))]
theorem bittt_node_rmmppppmppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox3 bittt_node_rmmppppmppStage0CutData4 = some bittt_node_rmmppppmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData5 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmppStage0CutBox5 : Box := [((mkRat (6226) 15625), (mkRat (916939) 1000000)), ((mkRat (6226) 15625), (mkRat (916939) 1000000)), ((mkRat (101391) 1000000), (mkRat (30891) 100000)), ((mkRat (101391) 1000000), (mkRat (400683) 1000000)), ((mkRat (116661) 500000), (mkRat (600969) 1000000)), ((mkRat (42523) 250000), (mkRat (149043) 250000)), ((mkRat (246499) 500000), (mkRat (839647) 1000000)), ((mkRat (4693) 20000), (mkRat (114847) 200000)), ((mkRat (82663) 125000), 1), ((mkRat (755603) 1000000), (mkRat (440341) 500000)), ((mkRat (32983) 62500), (mkRat (176163) 200000)), ((mkRat (217721) 250000), 1), ((mkRat (20423) 62500), (mkRat (697989) 1000000)), ((mkRat (727131) 1000000), (mkRat (437483) 500000))]
theorem bittt_node_rmmppppmppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox4 bittt_node_rmmppppmppStage0CutData5 = some bittt_node_rmmppppmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData6 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmppStage0CutBox6 : Box := [((mkRat (6226) 15625), (mkRat (916939) 1000000)), ((mkRat (9973) 25000), (mkRat (916939) 1000000)), ((mkRat (6339) 62500), (mkRat (141147) 500000)), ((mkRat (101391) 1000000), (mkRat (198421) 500000)), ((mkRat (116661) 500000), (mkRat (600969) 1000000)), ((mkRat (42523) 250000), (mkRat (149043) 250000)), ((mkRat (246499) 500000), (mkRat (839647) 1000000)), ((mkRat (4693) 20000), (mkRat (113329) 200000)), ((mkRat (82663) 125000), 1), ((mkRat (755603) 1000000), (mkRat (440341) 500000)), ((mkRat (32983) 62500), (mkRat (176163) 200000)), ((mkRat (217721) 250000), 1), ((mkRat (20423) 62500), (mkRat (697989) 1000000)), ((mkRat (727131) 1000000), (mkRat (437483) 500000))]
theorem bittt_node_rmmppppmppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox5 bittt_node_rmmppppmppStage0CutData6 = some bittt_node_rmmppppmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData7 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmppStage0CutBox7 : Box := [((mkRat (6226) 15625), (mkRat (916939) 1000000)), ((mkRat (9973) 25000), (mkRat (916939) 1000000)), ((mkRat (6339) 62500), (mkRat (141147) 500000)), ((mkRat (6339) 62500), (mkRat (198421) 500000)), ((mkRat (116661) 500000), (mkRat (600969) 1000000)), ((mkRat (42523) 250000), (mkRat (149043) 250000)), ((mkRat (246499) 500000), (mkRat (839647) 1000000)), ((mkRat (4693) 20000), (mkRat (113329) 200000)), ((mkRat (16559) 25000), 1), ((mkRat (47567) 62500), (mkRat (440341) 500000)), ((mkRat (527777) 1000000), (mkRat (55041) 62500)), ((mkRat (217721) 250000), 1), ((mkRat (20423) 62500), (mkRat (697989) 1000000)), ((mkRat (727131) 1000000), (mkRat (437483) 500000))]
theorem bittt_node_rmmppppmppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox6 bittt_node_rmmppppmppStage0CutData7 = some bittt_node_rmmppppmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData8 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmppStage0CutBox8 : Box := [((mkRat (6226) 15625), (mkRat (228421) 250000)), ((mkRat (411761) 1000000), (mkRat (916939) 1000000)), ((mkRat (6339) 62500), (mkRat (141147) 500000)), ((mkRat (6339) 62500), (mkRat (198421) 500000)), ((mkRat (116661) 500000), (mkRat (75117) 125000)), ((mkRat (42523) 250000), (mkRat (289883) 500000)), ((mkRat (246499) 500000), (mkRat (839647) 1000000)), ((mkRat (4693) 20000), (mkRat (113329) 200000)), ((mkRat (16559) 25000), 1), ((mkRat (47567) 62500), (mkRat (220163) 250000)), ((mkRat (527777) 1000000), (mkRat (55041) 62500)), ((mkRat (217721) 250000), 1), ((mkRat (20423) 62500), (mkRat (697989) 1000000)), ((mkRat (727131) 1000000), (mkRat (437483) 500000))]
theorem bittt_node_rmmppppmppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox7 bittt_node_rmmppppmppStage0CutData8 = some bittt_node_rmmppppmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData9 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmppStage0CutBox9 : Box := [((mkRat (6226) 15625), (mkRat (228421) 250000)), ((mkRat (411761) 1000000), (mkRat (916939) 1000000)), ((mkRat (6339) 62500), (mkRat (141147) 500000)), ((mkRat (6339) 62500), (mkRat (198421) 500000)), ((mkRat (116661) 500000), (mkRat (75117) 125000)), ((mkRat (42523) 250000), (mkRat (289883) 500000)), ((mkRat (246499) 500000), (mkRat (419817) 500000)), ((mkRat (4693) 20000), (mkRat (113329) 200000)), ((mkRat (16559) 25000), 1), ((mkRat (47567) 62500), (mkRat (220163) 250000)), ((mkRat (527777) 1000000), (mkRat (55041) 62500)), ((mkRat (218851) 250000), 1), ((mkRat (65991) 200000), (mkRat (348769) 500000)), ((mkRat (727131) 1000000), (mkRat (218077) 250000))]
theorem bittt_node_rmmppppmppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox8 bittt_node_rmmppppmppStage0CutData9 = some bittt_node_rmmppppmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData10 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmppStage0CutBox10 : Box := [((mkRat (6226) 15625), (mkRat (228421) 250000)), ((mkRat (411761) 1000000), (mkRat (916939) 1000000)), ((mkRat (6339) 62500), (mkRat (141147) 500000)), ((mkRat (6339) 62500), (mkRat (198421) 500000)), ((mkRat (237953) 1000000), (mkRat (75117) 125000)), ((mkRat (5499) 31250), (mkRat (289883) 500000)), ((mkRat (99211) 200000), (mkRat (419817) 500000)), ((mkRat (119159) 500000), (mkRat (113329) 200000)), ((mkRat (16559) 25000), 1), ((mkRat (47567) 62500), (mkRat (220163) 250000)), ((mkRat (527777) 1000000), (mkRat (55041) 62500)), ((mkRat (218851) 250000), 1), ((mkRat (65991) 200000), (mkRat (348769) 500000)), ((mkRat (145493) 200000), (mkRat (218077) 250000))]
theorem bittt_node_rmmppppmppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox9 bittt_node_rmmppppmppStage0CutData10 = some bittt_node_rmmppppmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData11 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmppStage0CutBox11 : Box := [((mkRat (411761) 1000000), (mkRat (228421) 250000)), ((mkRat (411761) 1000000), (mkRat (228421) 250000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (6339) 62500), (mkRat (396819) 1000000)), ((mkRat (237953) 1000000), (mkRat (75117) 125000)), ((mkRat (5499) 31250), (mkRat (289883) 500000)), ((mkRat (99211) 200000), (mkRat (419817) 500000)), ((mkRat (119159) 500000), (mkRat (113329) 200000)), ((mkRat (16559) 25000), 1), ((mkRat (47567) 62500), (mkRat (220163) 250000)), ((mkRat (527777) 1000000), (mkRat (55041) 62500)), ((mkRat (218851) 250000), 1), ((mkRat (65991) 200000), (mkRat (348769) 500000)), ((mkRat (145493) 200000), (mkRat (218077) 250000))]
theorem bittt_node_rmmppppmppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox10 bittt_node_rmmppppmppStage0CutData11 = some bittt_node_rmmppppmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData12 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmppStage0CutBox12 : Box := [((mkRat (411761) 1000000), (mkRat (228421) 250000)), ((mkRat (411761) 1000000), (mkRat (228421) 250000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396819) 1000000)), ((mkRat (237953) 1000000), (mkRat (75117) 125000)), ((mkRat (5499) 31250), (mkRat (289883) 500000)), ((mkRat (99211) 200000), (mkRat (419817) 500000)), ((mkRat (119159) 500000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220163) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (218851) 250000), 1), ((mkRat (65991) 200000), (mkRat (348769) 500000)), ((mkRat (145493) 200000), (mkRat (218077) 250000))]
theorem bittt_node_rmmppppmppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox11 bittt_node_rmmppppmppStage0CutData12 = some bittt_node_rmmppppmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData13 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmppStage0CutBox13 : Box := [((mkRat (411761) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (228421) 250000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396819) 1000000)), ((mkRat (237953) 1000000), (mkRat (600719) 1000000)), ((mkRat (5499) 31250), (mkRat (285597) 500000)), ((mkRat (99211) 200000), (mkRat (419817) 500000)), ((mkRat (119159) 500000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (218851) 250000), 1), ((mkRat (65991) 200000), (mkRat (348769) 500000)), ((mkRat (145493) 200000), (mkRat (218077) 250000))]
theorem bittt_node_rmmppppmppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox12 bittt_node_rmmppppmppStage0CutData13 = some bittt_node_rmmppppmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData14 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmppStage0CutBox14 : Box := [((mkRat (411761) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (228421) 250000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396819) 1000000)), ((mkRat (237953) 1000000), (mkRat (600719) 1000000)), ((mkRat (5499) 31250), (mkRat (285597) 500000)), ((mkRat (99211) 200000), (mkRat (839547) 1000000)), ((mkRat (119159) 500000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145493) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox13 bittt_node_rmmppppmppStage0CutData14 = some bittt_node_rmmppppmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData15 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmppStage0CutBox15 : Box := [((mkRat (411761) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (228421) 250000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396819) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox14 bittt_node_rmmppppmppStage0CutData15 = some bittt_node_rmmppppmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmppStage0CutData16 : List Cut := (bittt_node_rmmppppmppStage0.coordinate.updates.drop 75).take 3
def bittt_node_rmmppppmppStage0CutBox16 : Box := [((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0CutBox15 bittt_node_rmmppppmppStage0CutData16 = some bittt_node_rmmppppmppStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppppmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0.coordinate.updates = some bittt_node_rmmppppmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmppStage0CutData1 ++ (bittt_node_rmmppppmppStage0CutData2 ++ (bittt_node_rmmppppmppStage0CutData3 ++ (bittt_node_rmmppppmppStage0CutData4 ++ (bittt_node_rmmppppmppStage0CutData5 ++ (bittt_node_rmmppppmppStage0CutData6 ++ (bittt_node_rmmppppmppStage0CutData7 ++ (bittt_node_rmmppppmppStage0CutData8 ++ (bittt_node_rmmppppmppStage0CutData9 ++ (bittt_node_rmmppppmppStage0CutData10 ++ (bittt_node_rmmppppmppStage0CutData11 ++ (bittt_node_rmmppppmppStage0CutData12 ++ (bittt_node_rmmppppmppStage0CutData13 ++ (bittt_node_rmmppppmppStage0CutData14 ++ (bittt_node_rmmppppmppStage0CutData15 ++ (bittt_node_rmmppppmppStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmppStage0CutBox16 = bittt_node_rmmppppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0Input updates = some bittt_node_rmmppppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmppStage0Cut15_checked (bittt_node_rmmppppmppStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppppmppStage0Coordinate_checked :
    bittt_node_rmmppppmppStage0.coordinate.check .bittt bittt_node_rmmppppmppStage0Input bittt_node_rmmppppmppStage0Facts6 bittt_node_rmmppppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmppStage0Factors_checked bittt_node_rmmppppmppStage0Cuts_checked

theorem bittt_node_rmmppppmppStage0_checked : bittt_node_rmmppppmppStage0.check .bittt bittt_node_rmmppppmppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmppStage0Signs_checked bittt_node_rmmppppmppStage0Area_checked (bittt_node_rmmppppmppStage0Records_eq ▸ bittt_node_rmmppppmppStage0Coordinate_checked)

def bittt_node_rmmppppmppStage1Input : Box := [((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (20357) 200000), (mkRat (281799) 1000000)), ((mkRat (20357) 200000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (380709) 500000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (220149) 250000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]

def bittt_node_rmmppppmppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmppStage1SignData1 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmppStage1Facts1 : List SFact := bittt_node_rmmppppmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts0
theorem bittt_node_rmmppppmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts0 bittt_node_rmmppppmppStage1SignData1 = some bittt_node_rmmppppmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmppStage1SignData2 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmppStage1Facts2 : List SFact := bittt_node_rmmppppmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts1
theorem bittt_node_rmmppppmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts1 bittt_node_rmmppppmppStage1SignData2 = some bittt_node_rmmppppmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmppStage1SignData3 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmppStage1Facts3 : List SFact := bittt_node_rmmppppmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts2
theorem bittt_node_rmmppppmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts2 bittt_node_rmmppppmppStage1SignData3 = some bittt_node_rmmppppmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmppStage1SignData4 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmppStage1Facts4 : List SFact := bittt_node_rmmppppmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts3
theorem bittt_node_rmmppppmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts3 bittt_node_rmmppppmppStage1SignData4 = some bittt_node_rmmppppmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmppStage1SignData5 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 32).take 8
def bittt_node_rmmppppmppStage1Facts5 : List SFact := bittt_node_rmmppppmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts4
theorem bittt_node_rmmppppmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts4 bittt_node_rmmppppmppStage1SignData5 = some bittt_node_rmmppppmppStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppppmppStage1SignData6 : List SignStep := (bittt_node_rmmppppmppStage1.signs.drop 40).take 2
def bittt_node_rmmppppmppStage1Facts6 : List SFact := bittt_node_rmmppppmppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppStage1Facts5
theorem bittt_node_rmmppppmppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts5 bittt_node_rmmppppmppStage1SignData6 = some bittt_node_rmmppppmppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts0 bittt_node_rmmppppmppStage1.signs = some bittt_node_rmmppppmppStage1Facts6 := by
  let chunks := bittt_node_rmmppppmppStage1SignData1 ++ (bittt_node_rmmppppmppStage1SignData2 ++ (bittt_node_rmmppppmppStage1SignData3 ++ (bittt_node_rmmppppmppStage1SignData4 ++ (bittt_node_rmmppppmppStage1SignData5 ++ (bittt_node_rmmppppmppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts0 steps = some bittt_node_rmmppppmppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmppStage1Signs4_checked (replaySigns_compose bittt_node_rmmppppmppStage1Signs5_checked (bittt_node_rmmppppmppStage1Signs6_checked))))))

theorem bittt_node_rmmppppmppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmppStage1.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Seeds_checked : bittt_node_rmmppppmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage1Seeds0_checked, bittt_node_rmmppppmppStage1Seeds1_checked, bittt_node_rmmppppmppStage1Seeds2_checked, bittt_node_rmmppppmppStage1Seeds3_checked, bittt_node_rmmppppmppStage1Seeds4_checked, bittt_node_rmmppppmppStage1Seeds5_checked]

def bittt_node_rmmppppmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (421703) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (279559148087) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (888244997977) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (78427013181) 250000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (39585592551) 40000000000))⟩,
    ⟨37, false, ((mkRat (162622354347) 200000000000))⟩,
    ⟨38, false, ((mkRat (189245213687) 200000000000))⟩,
    ⟨47, false, ((mkRat (92249906887) 100000000000))⟩,
    ⟨48, false, ((mkRat (19785014577) 25000000000))⟩,
    ⟨67, false, ((mkRat (116046498461) 200000000000))⟩,
    ⟨137, false, ((mkRat (778803) 1000000))⟩,
    ⟨345, false, ((mkRat (63888328913) 100000000000))⟩,
    ⟨347, false, ((mkRat (139906507329) 200000000000))⟩,
    ⟨348, false, ((mkRat (139907944473) 200000000000))⟩,
    ⟨458, false, ((mkRat (7999167781) 12500000000))⟩,
    ⟨379, false, ((mkRat (513533) 1000000))⟩,
    ⟨46, true, ((mkRat (17033) 50000))⟩,
    ⟨35, true, ((mkRat (6307) 50000))⟩,
    ⟨79, true, ((mkRat (136419) 1000000))⟩,
    ⟨36, true, ((mkRat (7383) 50000))⟩,
    ⟨367, true, ((mkRat (53423) 500000))⟩,
    ⟨347, true, ((mkRat (291931) 1000000))⟩,
    ⟨379, true, ((mkRat (136419) 1000000))⟩,
    ⟨78, true, ((mkRat (150387) 1000000))⟩,
    ⟨79, true, ((mkRat (176891) 1000000))⟩,
    ⟨49, true, ((mkRat (166613) 1000000))⟩,
    ⟨389, true, ((mkRat (188941) 1000000))⟩,
    ⟨46, false, ((mkRat (37449) 50000))⟩,
    ⟨47, true, ((mkRat (54563) 125000))⟩,
    ⟨347, true, ((mkRat (322419) 1000000))⟩,
    ⟨357, true, ((mkRat (146423) 500000))⟩,
    ⟨367, true, ((mkRat (28331) 250000))⟩,
    ⟨45, true, ((mkRat (169309) 1000000))⟩,
    ⟨36, false, ((mkRat (105197) 250000))⟩,
    ⟨35, true, ((mkRat (143671) 1000000))⟩,
    ⟨379, true, ((mkRat (38117) 200000))⟩,
    ⟨36, true, ((mkRat (37553) 250000))⟩,
    ⟨39, false, ((mkRat (834603) 1000000))⟩,
    ⟨49, true, ((mkRat (176119) 1000000))⟩,
    ⟨46, false, ((mkRat (186607) 250000))⟩,
    ⟨47, true, ((mkRat (44601) 100000))⟩,
    ⟨347, true, ((mkRat (75317) 200000))⟩,
    ⟨35, true, ((mkRat (144741) 1000000))⟩,
    ⟨46, true, ((mkRat (193587) 500000))⟩,
    ⟨79, true, ((mkRat (178509) 1000000))⟩,
    ⟨36, true, ((mkRat (4699) 31250))⟩,
    ⟨367, true, ((mkRat (30609) 250000))⟩,
    ⟨379, true, ((mkRat (103393) 500000))⟩,
    ⟨49, true, ((mkRat (177383) 1000000))⟩,
    ⟨456, true, ((mkRat (849) 8000))⟩,
    ⟨78, true, ((mkRat (158009) 1000000))⟩,
    ⟨79, true, ((mkRat (94579) 500000))⟩,
    ⟨389, true, ((mkRat (7899) 40000))⟩,
    ⟨46, false, ((mkRat (23321) 31250))⟩,
    ⟨47, true, ((mkRat (459541) 1000000))⟩,
    ⟨347, true, ((mkRat (196393) 500000))⟩,
    ⟨357, true, ((mkRat (77109) 250000))⟩,
    ⟨367, true, ((mkRat (62449) 500000))⟩,
    ⟨45, true, ((mkRat (36679) 200000))⟩,
    ⟨345, false, ((mkRat (315183) 500000))⟩,
    ⟨36, false, ((mkRat (204607) 500000))⟩,
    ⟨35, true, ((mkRat (29529) 200000))⟩,
    ⟨36, true, ((mkRat (38207) 250000))⟩,
    ⟨49, true, ((mkRat (89591) 500000))⟩,
    ⟨46, false, ((mkRat (185953) 250000))⟩,
    ⟨47, true, ((mkRat (23067) 50000))⟩,
    ⟨35, true, ((mkRat (7437) 50000))⟩,
    ⟨46, true, ((mkRat (391491) 1000000))⟩,
    ⟨36, true, ((mkRat (152989) 1000000))⟩,
    ⟨367, true, ((mkRat (62969) 500000))⟩,
    ⟨379, true, ((mkRat (42609) 200000))⟩,
    ⟨456, true, ((mkRat (110107) 1000000))⟩,
    ⟨78, true, ((mkRat (79969) 500000))⟩,
    ⟨79, true, ((mkRat (11973) 62500))⟩,
    ⟨389, true, ((mkRat (199109) 1000000))⟩,
    ⟨46, false, ((mkRat (743651) 1000000))⟩,
    ⟨47, true, ((mkRat (467919) 1000000))⟩,
    ⟨347, true, ((mkRat (79809) 200000))⟩,
    ⟨357, true, ((mkRat (155969) 500000))⟩,
    ⟨367, true, ((mkRat (63453) 500000))⟩,
    ⟨45, true, ((mkRat (46797) 250000))⟩,
    ⟨345, false, ((mkRat (311211) 500000))⟩,
    ⟨36, false, ((mkRat (203603) 500000))⟩,
    ⟨35, true, ((mkRat (18699) 125000))⟩,
    ⟨36, true, ((mkRat (155069) 1000000))⟩,
    ⟨468, false, ((mkRat (586111) 1000000))⟩,
    ⟨46, false, ((mkRat (741571) 1000000))⟩,
    ⟨35, true, ((mkRat (18817) 125000))⟩,
    ⟨46, true, ((mkRat (394017) 1000000))⟩,
    ⟨36, true, ((mkRat (15521) 100000))⟩,
    ⟨367, true, ((mkRat (127801) 1000000))⟩,
    ⟨379, true, ((mkRat (53561) 250000))⟩,
    ⟨456, true, ((mkRat (111227) 1000000))⟩,
    ⟨78, true, ((mkRat (80187) 500000))⟩,
    ⟨79, true, ((mkRat (192459) 1000000))⟩,
    ⟨389, true, ((mkRat (9987) 50000))⟩,
    ⟨46, false, ((mkRat (74143) 100000))⟩,
    ⟨47, true, ((mkRat (237089) 500000))⟩,
    ⟨347, true, ((mkRat (100061) 250000))⟩,
    ⟨357, true, ((mkRat (313801) 1000000))⟩,
    ⟨367, true, ((mkRat (127989) 1000000))⟩,
    ⟨45, true, ((mkRat (9469) 50000))⟩,
    ⟨345, false, ((mkRat (619133) 1000000))⟩,
    ⟨36, false, ((mkRat (406123) 1000000))⟩,
    ⟨35, true, ((mkRat (7553) 50000))⟩,
    ⟨458, false, ((mkRat (639697) 1000000))⟩,
    ⟨36, true, ((mkRat (78057) 500000))⟩,
    ⟨468, false, ((mkRat (585473) 1000000))⟩,
    ⟨46, false, ((mkRat (370263) 500000))⟩,
    ⟨35, true, ((mkRat (6059) 40000))⟩,
    ⟨46, true, ((mkRat (19791) 50000))⟩,
    ⟨36, true, ((mkRat (9761) 62500))⟩,
    ⟨367, true, ((mkRat (6419) 50000))⟩,
    ⟨379, true, ((mkRat (214707) 1000000))⟩,
    ⟨456, true, ((mkRat (111937) 1000000))⟩,
    ⟨567, true, ((mkRat (93287) 1000000))⟩,
    ⟨78, true, ((mkRat (20067) 125000))⟩,
    ⟨79, true, ((mkRat (192639) 1000000))⟩,
    ⟨389, true, ((mkRat (9993) 50000))⟩,
    ⟨46, false, ((mkRat (46279) 62500))⟩,
    ⟨47, true, ((mkRat (475377) 1000000))⟩,
    ⟨67, true, ((mkRat (279287) 1000000))⟩,
    ⟨347, true, ((mkRat (400707) 1000000))⟩,
    ⟨357, true, ((mkRat (314667) 1000000))⟩,
    ⟨367, true, ((mkRat (128453) 1000000))⟩,
    ⟨45, true, ((mkRat (190151) 1000000))⟩,
    ⟨345, false, ((mkRat (617441) 1000000))⟩,
    ⟨36, false, ((mkRat (101343) 250000))⟩,
    ⟨35, true, ((mkRat (75833) 500000))⟩,
    ⟨458, false, ((mkRat (639121) 1000000))⟩,
    ⟨36, true, ((mkRat (156633) 1000000))⟩,
    ⟨468, false, ((mkRat (292537) 500000))⟩,
    ⟨46, false, ((mkRat (740007) 1000000))⟩,
    ⟨35, true, ((mkRat (151877) 1000000))⟩,
    ⟨46, true, ((mkRat (396667) 1000000))⟩,
    ⟨36, true, ((mkRat (19583) 125000))⟩,
    ⟨367, true, ((mkRat (128651) 1000000))⟩,
    ⟨379, true, ((mkRat (42959) 200000))⟩,
    ⟨456, true, ((mkRat (56169) 500000))⟩,
    ⟨567, true, ((mkRat (23397) 250000))⟩,
    ⟨78, true, ((mkRat (20071) 125000))⟩,
    ⟨79, true, ((mkRat (38541) 200000))⟩,
    ⟨389, true, ((mkRat (199907) 1000000))⟩,
    ⟨46, false, ((mkRat (92497) 125000))⟩,
    ⟨47, true, ((mkRat (1487) 3125))⟩,
    ⟨67, true, ((mkRat (69897) 250000))⟩,
    ⟨347, true, ((mkRat (80159) 200000))⟩,
    ⟨357, true, ((mkRat (315239) 1000000))⟩,
    ⟨367, true, ((mkRat (25733) 200000))⟩,
    ⟨45, true, ((mkRat (190473) 1000000))⟩,
    ⟨345, false, ((mkRat (308369) 500000))⟩,
    ⟨36, false, ((mkRat (404859) 1000000))⟩,
    ⟨35, true, ((mkRat (3799) 25000))⟩,
    ⟨458, false, ((mkRat (638829) 1000000))⟩,
    ⟨36, true, ((mkRat (19607) 125000))⟩,
    ⟨468, false, ((mkRat (584899) 1000000))⟩,
    ⟨46, false, ((mkRat (92473) 125000))⟩,
    ⟨35, true, ((mkRat (152049) 1000000))⟩,
    ⟨46, true, ((mkRat (79443) 200000))⟩,
    ⟨59, true, ((mkRat (115411) 1000000))⟩,
    ⟨36, true, ((mkRat (156869) 1000000))⟩,
    ⟨367, true, ((mkRat (32187) 250000))⟩,
    ⟨379, true, ((mkRat (214829) 1000000))⟩,
    ⟨456, true, ((mkRat (112607) 1000000))⟩,
    ⟨567, true, ((mkRat (46899) 500000))⟩,
    ⟨78, true, ((mkRat (8029) 50000))⟩,
    ⟨79, true, ((mkRat (192719) 1000000))⟩,
    ⟨389, true, ((mkRat (49979) 250000))⟩,
    ⟨46, false, ((mkRat (739771) 1000000))⟩,
    ⟨47, true, ((mkRat (59491) 125000))⟩,
    ⟨67, true, ((mkRat (139899) 500000))⟩,
    ⟨69, true, ((mkRat (301411) 1000000))⟩,
    ⟨347, true, ((mkRat (400829) 1000000))⟩,
    ⟨357, true, ((mkRat (157773) 500000))⟩,
    ⟨367, true, ((mkRat (128753) 1000000))⟩,
    ⟨45, true, ((mkRat (19059) 100000))⟩,
    ⟨345, false, ((mkRat (616437) 1000000))⟩,
    ⟨36, false, ((mkRat (404561) 1000000))⟩,
    ⟨678, true, ((mkRat (10053) 100000))⟩,
    ⟨35, true, ((mkRat (1901) 12500))⟩,
    ⟨458, false, ((mkRat (638709) 1000000))⟩,
    ⟨36, true, ((mkRat (3139) 20000))⟩,
    ⟨468, false, ((mkRat (23393) 40000))⟩,
    ⟨46, false, ((mkRat (73969) 100000))⟩,
    ⟨35, true, ((mkRat (152117) 1000000))⟩,
    ⟨46, true, ((mkRat (397517) 1000000))⟩,
    ⟨36, true, ((mkRat (39239) 250000))⟩,
    ⟨367, true, ((mkRat (32197) 250000))⟩,
    ⟨379, true, ((mkRat (53709) 250000))⟩,
    ⟨456, true, ((mkRat (112759) 1000000))⟩,
    ⟨567, true, ((mkRat (3757) 40000))⟩,
    ⟨78, true, ((mkRat (160583) 1000000))⟩,
    ⟨79, true, ((mkRat (48181) 250000))⟩,
    ⟨389, true, ((mkRat (199919) 1000000))⟩,
    ⟨46, false, ((mkRat (184921) 250000))⟩,
    ⟨47, true, ((mkRat (237981) 500000))⟩,
    ⟨67, true, ((mkRat (11197) 40000))⟩,
    ⟨347, true, ((mkRat (100209) 250000))⟩,
    ⟨357, true, ((mkRat (315713) 1000000))⟩,
    ⟨367, true, ((mkRat (128789) 1000000))⟩,
    ⟨45, true, ((mkRat (47659) 250000))⟩,
    ⟨345, false, ((mkRat (1926) 3125))⟩,
    ⟨36, false, ((mkRat (202199) 500000))⟩,
    ⟨35, true, ((mkRat (15213) 100000))⟩,
    ⟨458, false, ((mkRat (638659) 1000000))⟩,
    ⟨36, true, ((mkRat (39247) 250000))⟩,
    ⟨468, false, ((mkRat (146199) 250000))⟩,
    ⟨46, false, ((mkRat (184913) 250000))⟩,
    ⟨35, true, ((mkRat (9509) 62500))⟩,
    ⟨46, true, ((mkRat (99421) 250000))⟩,
    ⟨36, true, ((mkRat (15699) 100000))⟩,
    ⟨367, true, ((mkRat (128803) 1000000))⟩,
    ⟨379, true, ((mkRat (107419) 500000))⟩,
    ⟨456, true, ((mkRat (112843) 1000000))⟩,
    ⟨567, true, ((mkRat (18799) 200000))⟩,
    ⟨78, true, ((mkRat (20073) 125000))⟩,
    ⟨79, true, ((mkRat (7709) 40000))⟩,
    ⟨389, true, ((mkRat (2499) 12500))⟩,
    ⟨46, false, ((mkRat (14793) 20000))⟩,
    ⟨47, true, ((mkRat (475969) 1000000))⟩,
    ⟨67, true, ((mkRat (55999) 200000))⟩,
    ⟨347, true, ((mkRat (200419) 500000))⟩,
    ⟨348, true, ((mkRat (1206) 3125))⟩,
    ⟨357, true, ((mkRat (157899) 500000))⟩,
    ⟨45, true, ((mkRat (190653) 1000000))⟩,
    ⟨345, false, ((mkRat (616273) 1000000))⟩,
    ⟨36, false, ((mkRat (202157) 500000))⟩,
    ⟨35, true, ((mkRat (152149) 1000000))⟩,
    ⟨458, false, ((mkRat (7983) 12500))⟩,
    ⟨36, true, ((mkRat (78501) 500000))⟩,
    ⟨468, false, ((mkRat (36549) 62500))⟩,
    ⟨49, true, ((mkRat (90683) 500000))⟩,
    ⟨46, false, ((mkRat (369819) 500000))⟩,
    ⟨48, true, ((mkRat (183683) 500000))⟩,
    ⟨35, true, ((mkRat (30431) 200000))⟩,
    ⟨46, true, ((mkRat (39777) 100000))⟩,
    ⟨59, true, ((mkRat (1443) 12500))⟩,
    ⟨36, true, ((mkRat (157003) 1000000))⟩,
    ⟨367, true, ((mkRat (128809) 1000000))⟩,
    ⟨379, true, ((mkRat (214839) 1000000))⟩,
    ⟨456, true, ((mkRat (56443) 500000))⟩,
    ⟨567, true, ((mkRat (5877) 62500))⟩,
    ⟨46, false, ((mkRat (739637) 1000000))⟩,
    ⟨47, true, ((mkRat (475971) 1000000))⟩,
    ⟨67, true, ((mkRat (8751) 31250))⟩,
    ⟨69, true, ((mkRat (942) 3125))⟩,
    ⟨347, true, ((mkRat (400839) 1000000))⟩,
    ⟨357, true, ((mkRat (315841) 1000000))⟩,
    ⟨45, true, ((mkRat (9533) 50000))⟩,
    ⟨345, false, ((mkRat (308127) 500000))⟩,
    ⟨46, true, ((mkRat (99453) 250000))⟩,
    ⟨68, false, ((mkRat (161323) 250000))⟩,
    ⟨458, false, ((mkRat (79829) 125000))⟩,
    ⟨468, false, ((mkRat (29239) 50000))⟩]
theorem bittt_node_rmmppppmppStage1Records_eq : bittt_node_rmmppppmppStage1Records = bittt_node_rmmppppmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmppStage1Area0_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area1_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area2_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area3_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area4_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area5_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area6_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area7_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area8_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area9_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area10_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area11_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area12_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area13_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area14_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area15_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area16_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area17_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area18_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area19_checked :
    bittt_node_rmmppppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records (228,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Area_checked :
    bittt_node_rmmppppmppStage1.area.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 11)] bittt_node_rmmppppmppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage1Area0_checked, bittt_node_rmmppppmppStage1Area1_checked, bittt_node_rmmppppmppStage1Area2_checked, bittt_node_rmmppppmppStage1Area3_checked, bittt_node_rmmppppmppStage1Area4_checked, bittt_node_rmmppppmppStage1Area5_checked, bittt_node_rmmppppmppStage1Area6_checked, bittt_node_rmmppppmppStage1Area7_checked, bittt_node_rmmppppmppStage1Area8_checked, bittt_node_rmmppppmppStage1Area9_checked, bittt_node_rmmppppmppStage1Area10_checked, bittt_node_rmmppppmppStage1Area11_checked, bittt_node_rmmppppmppStage1Area12_checked, bittt_node_rmmppppmppStage1Area13_checked, bittt_node_rmmppppmppStage1Area14_checked, bittt_node_rmmppppmppStage1Area15_checked, bittt_node_rmmppppmppStage1Area16_checked, bittt_node_rmmppppmppStage1Area17_checked, bittt_node_rmmppppmppStage1Area18_checked, bittt_node_rmmppppmppStage1Area19_checked]

theorem bittt_node_rmmppppmppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmppStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Factors_checked : bittt_node_rmmppppmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppStage1Factors0_checked, bittt_node_rmmppppmppStage1Factors1_checked, bittt_node_rmmppppmppStage1Factors2_checked]

def bittt_node_rmmppppmppStage1CutData1 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmppStage1CutBox1 : Box := [((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (421703) 1000000), (mkRat (909963) 1000000)), ((mkRat (102201) 1000000), (mkRat (281461) 1000000)), ((mkRat (102201) 1000000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (662929) 1000000), 1), ((mkRat (95219) 125000), (mkRat (220147) 250000)), ((mkRat (528309) 1000000), (mkRat (880523) 1000000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1CutData1 = some bittt_node_rmmppppmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData2 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmppStage1CutBox2 : Box := [((mkRat (421703) 1000000), (mkRat (227297) 250000)), ((mkRat (425621) 1000000), (mkRat (909963) 1000000)), ((mkRat (102201) 1000000), (mkRat (281461) 1000000)), ((mkRat (102201) 1000000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (600719) 1000000)), ((mkRat (2229) 12500), (mkRat (285597) 500000)), ((mkRat (99493) 200000), (mkRat (839547) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (668081) 1000000), 1), ((mkRat (95219) 125000), (mkRat (880513) 1000000)), ((mkRat (133013) 250000), (mkRat (880523) 1000000)), ((mkRat (109539) 125000), 1), ((mkRat (66603) 200000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox1 bittt_node_rmmppppmppStage1CutData2 = some bittt_node_rmmppppmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData3 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmppStage1CutBox3 : Box := [((mkRat (421703) 1000000), (mkRat (227297) 250000)), ((mkRat (425621) 1000000), (mkRat (909963) 1000000)), ((mkRat (102201) 1000000), (mkRat (281461) 1000000)), ((mkRat (102201) 1000000), (mkRat (396577) 1000000)), ((mkRat (47971) 200000), (mkRat (297099) 500000)), ((mkRat (2229) 12500), (mkRat (70917) 125000)), ((mkRat (99493) 200000), (mkRat (834503) 1000000)), ((mkRat (239939) 1000000), (mkRat (113329) 200000)), ((mkRat (668081) 1000000), 1), ((mkRat (95219) 125000), (mkRat (880513) 1000000)), ((mkRat (133013) 250000), (mkRat (880523) 1000000)), ((mkRat (877431) 1000000), 1), ((mkRat (83683) 250000), (mkRat (348689) 500000)), ((mkRat (145579) 200000), (mkRat (174211) 200000))]
theorem bittt_node_rmmppppmppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox2 bittt_node_rmmppppmppStage1CutData3 = some bittt_node_rmmppppmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData4 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmppStage1CutBox4 : Box := [((mkRat (421703) 1000000), (mkRat (227297) 250000)), ((mkRat (425621) 1000000), (mkRat (909963) 1000000)), ((mkRat (102201) 1000000), (mkRat (281461) 1000000)), ((mkRat (102201) 1000000), (mkRat (396577) 1000000)), ((mkRat (121251) 500000), (mkRat (297099) 500000)), ((mkRat (180407) 1000000), (mkRat (70917) 125000)), ((mkRat (99493) 200000), (mkRat (834503) 1000000)), ((mkRat (60393) 250000), (mkRat (113329) 200000)), ((mkRat (668081) 1000000), 1), ((mkRat (95219) 125000), (mkRat (880513) 1000000)), ((mkRat (133013) 250000), (mkRat (880523) 1000000)), ((mkRat (877431) 1000000), 1), ((mkRat (83683) 250000), (mkRat (694057) 1000000)), ((mkRat (145579) 200000), (mkRat (435149) 500000))]
theorem bittt_node_rmmppppmppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox3 bittt_node_rmmppppmppStage1CutData4 = some bittt_node_rmmppppmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData5 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmppStage1CutBox5 : Box := [((mkRat (425621) 1000000), (mkRat (227297) 250000)), ((mkRat (425621) 1000000), (mkRat (227297) 250000)), ((mkRat (102201) 1000000), (mkRat (281461) 1000000)), ((mkRat (102201) 1000000), (mkRat (396297) 1000000)), ((mkRat (121251) 500000), (mkRat (297099) 500000)), ((mkRat (180407) 1000000), (mkRat (70917) 125000)), ((mkRat (501323) 1000000), (mkRat (834503) 1000000)), ((mkRat (60393) 250000), (mkRat (113329) 200000)), ((mkRat (668081) 1000000), 1), ((mkRat (95219) 125000), (mkRat (880513) 1000000)), ((mkRat (133013) 250000), (mkRat (880523) 1000000)), ((mkRat (877431) 1000000), 1), ((mkRat (83683) 250000), (mkRat (694057) 1000000)), ((mkRat (728209) 1000000), (mkRat (435149) 500000))]
theorem bittt_node_rmmppppmppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox4 bittt_node_rmmppppmppStage1CutData5 = some bittt_node_rmmppppmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData6 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmppStage1CutBox6 : Box := [((mkRat (425621) 1000000), (mkRat (227297) 250000)), ((mkRat (425621) 1000000), (mkRat (227297) 250000)), ((mkRat (102289) 1000000), (mkRat (139589) 500000)), ((mkRat (102289) 1000000), (mkRat (396297) 1000000)), ((mkRat (121251) 500000), (mkRat (297099) 500000)), ((mkRat (180407) 1000000), (mkRat (70917) 125000)), ((mkRat (501323) 1000000), (mkRat (834503) 1000000)), ((mkRat (60393) 250000), (mkRat (558301) 1000000)), ((mkRat (668081) 1000000), 1), ((mkRat (762337) 1000000), (mkRat (880513) 1000000)), ((mkRat (133013) 250000), (mkRat (880523) 1000000)), ((mkRat (877431) 1000000), 1), ((mkRat (83683) 250000), (mkRat (694057) 1000000)), ((mkRat (728209) 1000000), (mkRat (435149) 500000))]
theorem bittt_node_rmmppppmppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox5 bittt_node_rmmppppmppStage1CutData6 = some bittt_node_rmmppppmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData7 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmppStage1CutBox7 : Box := [((mkRat (425621) 1000000), (mkRat (908249) 1000000)), ((mkRat (425621) 1000000), (mkRat (227297) 250000)), ((mkRat (102289) 1000000), (mkRat (139589) 500000)), ((mkRat (102289) 1000000), (mkRat (396297) 1000000)), ((mkRat (121251) 500000), (mkRat (297099) 500000)), ((mkRat (180407) 1000000), (mkRat (70917) 125000)), ((mkRat (501323) 1000000), (mkRat (834503) 1000000)), ((mkRat (60393) 250000), (mkRat (558301) 1000000)), ((mkRat (10442) 15625), 1), ((mkRat (762337) 1000000), (mkRat (176099) 200000)), ((mkRat (266091) 500000), (mkRat (440249) 500000)), ((mkRat (877431) 1000000), 1), ((mkRat (83683) 250000), (mkRat (694057) 1000000)), ((mkRat (728209) 1000000), (mkRat (435149) 500000))]
theorem bittt_node_rmmppppmppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox6 bittt_node_rmmppppmppStage1CutData7 = some bittt_node_rmmppppmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData8 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmppStage1CutBox8 : Box := [((mkRat (425621) 1000000), (mkRat (908249) 1000000)), ((mkRat (26899) 62500), (mkRat (227297) 250000)), ((mkRat (102289) 1000000), (mkRat (139589) 500000)), ((mkRat (102289) 1000000), (mkRat (396297) 1000000)), ((mkRat (121251) 500000), (mkRat (594143) 1000000)), ((mkRat (180407) 1000000), (mkRat (563709) 1000000)), ((mkRat (501323) 1000000), (mkRat (10431) 12500)), ((mkRat (60393) 250000), (mkRat (558301) 1000000)), ((mkRat (10442) 15625), 1), ((mkRat (762337) 1000000), (mkRat (176099) 200000)), ((mkRat (266091) 500000), (mkRat (440249) 500000)), ((mkRat (878131) 1000000), 1), ((mkRat (83683) 250000), (mkRat (694057) 1000000)), ((mkRat (728209) 1000000), (mkRat (435149) 500000))]
theorem bittt_node_rmmppppmppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox7 bittt_node_rmmppppmppStage1CutData8 = some bittt_node_rmmppppmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData9 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmppStage1CutBox9 : Box := [((mkRat (425621) 1000000), (mkRat (908249) 1000000)), ((mkRat (26899) 62500), (mkRat (227297) 250000)), ((mkRat (102289) 1000000), (mkRat (139589) 500000)), ((mkRat (102289) 1000000), (mkRat (396297) 1000000)), ((mkRat (121251) 500000), (mkRat (594143) 1000000)), ((mkRat (11353) 62500), (mkRat (563709) 1000000)), ((mkRat (501323) 1000000), (mkRat (10431) 12500)), ((mkRat (121201) 500000), (mkRat (558301) 1000000)), ((mkRat (10442) 15625), 1), ((mkRat (762337) 1000000), (mkRat (176099) 200000)), ((mkRat (266091) 500000), (mkRat (440249) 500000)), ((mkRat (878131) 1000000), 1), ((mkRat (335587) 1000000), (mkRat (693979) 1000000)), ((mkRat (728209) 1000000), (mkRat (869851) 1000000))]
theorem bittt_node_rmmppppmppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox8 bittt_node_rmmppppmppStage1CutData9 = some bittt_node_rmmppppmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData10 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmppStage1CutBox10 : Box := [((mkRat (26899) 62500), (mkRat (908249) 1000000)), ((mkRat (26899) 62500), (mkRat (908249) 1000000)), ((mkRat (102289) 1000000), (mkRat (139589) 500000)), ((mkRat (102289) 1000000), (mkRat (396297) 1000000)), ((mkRat (243491) 1000000), (mkRat (594143) 1000000)), ((mkRat (11353) 62500), (mkRat (563709) 1000000)), ((mkRat (25101) 50000), (mkRat (10431) 12500)), ((mkRat (121201) 500000), (mkRat (558301) 1000000)), ((mkRat (10442) 15625), 1), ((mkRat (762337) 1000000), (mkRat (176099) 200000)), ((mkRat (266091) 500000), (mkRat (440249) 500000)), ((mkRat (878131) 1000000), 1), ((mkRat (335587) 1000000), (mkRat (693979) 1000000)), ((mkRat (364163) 500000), (mkRat (869851) 1000000))]
theorem bittt_node_rmmppppmppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox9 bittt_node_rmmppppmppStage1CutData10 = some bittt_node_rmmppppmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData11 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmppStage1CutBox11 : Box := [((mkRat (26899) 62500), (mkRat (908249) 1000000)), ((mkRat (26899) 62500), (mkRat (908249) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (198119) 500000)), ((mkRat (243491) 1000000), (mkRat (594143) 1000000)), ((mkRat (11353) 62500), (mkRat (563709) 1000000)), ((mkRat (25101) 50000), (mkRat (10431) 12500)), ((mkRat (121201) 500000), (mkRat (558301) 1000000)), ((mkRat (10442) 15625), 1), ((mkRat (190607) 250000), (mkRat (176099) 200000)), ((mkRat (266091) 500000), (mkRat (440249) 500000)), ((mkRat (878131) 1000000), 1), ((mkRat (335587) 1000000), (mkRat (693979) 1000000)), ((mkRat (364163) 500000), (mkRat (869851) 1000000))]
theorem bittt_node_rmmppppmppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox10 bittt_node_rmmppppmppStage1CutData11 = some bittt_node_rmmppppmppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData12 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmppStage1CutBox12 : Box := [((mkRat (26899) 62500), (mkRat (907669) 1000000)), ((mkRat (26899) 62500), (mkRat (908249) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (198119) 500000)), ((mkRat (243491) 1000000), (mkRat (594143) 1000000)), ((mkRat (11353) 62500), (mkRat (563709) 1000000)), ((mkRat (25101) 50000), (mkRat (10431) 12500)), ((mkRat (121201) 500000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878131) 1000000), 1), ((mkRat (335587) 1000000), (mkRat (693979) 1000000)), ((mkRat (364163) 500000), (mkRat (869851) 1000000))]
theorem bittt_node_rmmppppmppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox11 bittt_node_rmmppppmppStage1CutData12 = some bittt_node_rmmppppmppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData13 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmppStage1CutBox13 : Box := [((mkRat (26899) 62500), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (908249) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (198119) 500000)), ((mkRat (243491) 1000000), (mkRat (297039) 500000)), ((mkRat (11353) 62500), (mkRat (561939) 1000000)), ((mkRat (25101) 50000), (mkRat (417227) 500000)), ((mkRat (121201) 500000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (335587) 1000000), (mkRat (693979) 1000000)), ((mkRat (364163) 500000), (mkRat (869851) 1000000))]
theorem bittt_node_rmmppppmppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox12 bittt_node_rmmppppmppStage1CutData13 = some bittt_node_rmmppppmppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData14 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmppStage1CutBox14 : Box := [((mkRat (26899) 62500), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (908249) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (198119) 500000)), ((mkRat (243491) 1000000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (25101) 50000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (364163) 500000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox13 bittt_node_rmmppppmppStage1CutData14 = some bittt_node_rmmppppmppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData15 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmppStage1CutBox15 : Box := [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (198119) 500000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox14 bittt_node_rmmppppmppStage1CutData15 = some bittt_node_rmmppppmppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmppStage1CutData16 : List Cut := (bittt_node_rmmppppmppStage1.coordinate.updates.drop 75).take 1
def bittt_node_rmmppppmppStage1CutBox16 : Box := [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1CutBox15 bittt_node_rmmppppmppStage1CutData16 = some bittt_node_rmmppppmppStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppppmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1.coordinate.updates = some bittt_node_rmmppppmppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmppStage1CutData1 ++ (bittt_node_rmmppppmppStage1CutData2 ++ (bittt_node_rmmppppmppStage1CutData3 ++ (bittt_node_rmmppppmppStage1CutData4 ++ (bittt_node_rmmppppmppStage1CutData5 ++ (bittt_node_rmmppppmppStage1CutData6 ++ (bittt_node_rmmppppmppStage1CutData7 ++ (bittt_node_rmmppppmppStage1CutData8 ++ (bittt_node_rmmppppmppStage1CutData9 ++ (bittt_node_rmmppppmppStage1CutData10 ++ (bittt_node_rmmppppmppStage1CutData11 ++ (bittt_node_rmmppppmppStage1CutData12 ++ (bittt_node_rmmppppmppStage1CutData13 ++ (bittt_node_rmmppppmppStage1CutData14 ++ (bittt_node_rmmppppmppStage1CutData15 ++ (bittt_node_rmmppppmppStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmppStage1CutBox16 = bittt_node_rmmppppmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1Input updates = some bittt_node_rmmppppmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmppStage1Cut15_checked (bittt_node_rmmppppmppStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppppmppStage1Coordinate_checked :
    bittt_node_rmmppppmppStage1.coordinate.check .bittt bittt_node_rmmppppmppStage1Input bittt_node_rmmppppmppStage1Facts6 bittt_node_rmmppppmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmppStage1Factors_checked bittt_node_rmmppppmppStage1Cuts_checked

theorem bittt_node_rmmppppmppStage1_checked : bittt_node_rmmppppmppStage1.check .bittt bittt_node_rmmppppmppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmppStage1Signs_checked bittt_node_rmmppppmppStage1Area_checked (bittt_node_rmmppppmppStage1Records_eq ▸ bittt_node_rmmppppmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
