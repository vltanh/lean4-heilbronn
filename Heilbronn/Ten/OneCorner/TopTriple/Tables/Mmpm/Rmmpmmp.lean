module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2837792557) 12500000000)),
    .box (0, 3, 8) true ((mkRat (-9524221751) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-5750090997) 10000000000)),
    .box (0, 4, 6) false ((mkRat (-81803122773) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-306040340113) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-7457985131) 31250000000)),
    .box (0, 7, 8) false ((mkRat (-93860415123) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-1916050969) 50000000000)),
    .box (0, 8, 9) true ((mkRat (-97667160031) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-115488876847) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-108679708171) 500000000000)),
    .box (1, 3, 8) true ((mkRat (315785157) 20000000000)),
    .box (1, 3, 9) true ((mkRat (-883762153) 10000000000)),
    .box (1, 6, 7) true ((mkRat (-61150437791) 250000000000)),
    .box (1, 6, 8) true ((mkRat (4035436529) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-27035136907) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-276043186793) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (30043084329) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-420244177) 3125000000)),
    .box (2, 4, 9) false ((mkRat (-158264207) 6250000000)),
    .box (2, 6, 7) false ((mkRat (-478162849) 7812500000)),
    .box (2, 6, 8) false ((mkRat (-55662864191) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (1602935689) 20000000000)),
    .box (2, 7, 9) true ((mkRat (-2463173423) 15625000000)),
    .box (2, 8, 9) true ((mkRat (-1504731481) 250000000000)),
    .box (3, 6, 8) false ((mkRat (428691941) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-5723183991) 125000000000)),
    .box (4, 6, 8) true ((mkRat (-8371278491) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-5312314573) 500000000000)),
    .box (6, 7, 8) false ((mkRat (-1098792167) 62500000000)),
    .box (6, 7, 9) true ((mkRat (39459046411) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (-2498058989) 100000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (79099) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (58070768147) 100000000000))),
    (.floor (0, 1, 9) false, ((mkRat (16940079137) 50000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23747488639) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (655111) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (5750090997) 10000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (7457985131) 31250000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (0, 7, 8) false, ((mkRat (93860415123) 1000000000000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 7) true, ((mkRat (50306628801) 500000000000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (91393) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10068675417) 50000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (91393) 100000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4811463121) 25000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (423209) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (234467519807) 500000000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (22769067409) 31250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494409873391) 500000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (63970611987) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (45157875159) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (473360875737) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (406877697027) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455099740411) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (106927169767) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (219496863) 625000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (49339059863) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (179543199111) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890129) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (99849520621) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (137310515163) 500000000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (59689949247) 100000000000))),
    (.cap (2, 3, 6) true .box, ((mkRat (87362908491) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (4211872389) 7812500000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449121) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (399775626609) 500000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (61191814861) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (254431802973) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (68029705233) 125000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [21, 3, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (710801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [32, 21, 3], ⟨areaIndex (0, 7, 9), false, ((mkRat (482129) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [44, 24, 16], ⟨areaIndex (1, 4, 6), false, ((mkRat (33039) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [8, 11, 9, 10, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (2811) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [14, 19, 15, 18, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (111257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [25, 0, 62, 6, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (702573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 62, 7, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (50947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [22, 62, 25, 14, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (242677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 26, 27, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (17979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (270101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [65, 61, 24, 5, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (3119) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [66, 67, 29, 5, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (148687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [65, 19, 25, 15, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (120343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [65, 20, 69, 15, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (22297) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [24, 17, 68, 16, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (140151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [19, 13, 21, 8, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (9901) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [25, 13, 73, 6, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (283991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [25, 21, 74, 19, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (102179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [74, 29, 28, 75, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (117381) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [24, 0, 16, 5, 60, 33, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (92619) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [44, 38, 60, 33, 24, 0, 5], ⟨areaIndex (1, 2, 6), false, ((mkRat (145237) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [63, 11, 21, 77, 64, 10, 56], ⟨areaIndex (0, 1, 6), true, ((mkRat (116677) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [25, 11, 75, 77, 69, 10, 56], ⟨areaIndex (0, 4, 6), true, ((mkRat (571) 2500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [70, 13, 69, 58, 20, 6, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (128413) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [15, 11, 24, 3, 16, 67, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (28333) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [10, 81, 13, 17, 11, 63, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (126017) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 79, 8, 17, 6, 82, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (60827) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [69, 79, 67, 17, 7, 82, 37], ⟨areaIndex (1, 6, 9), true, ((mkRat (31599) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 9), [77, 71, 11, 65, 7, 24, 34], ⟨areaIndex (3, 6, 9), true, ((mkRat (83959) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 24, 5, 16, 31, 51, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (254903) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [25, 16, 19, 72, 63, 24, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (397997) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 9), [69, 16, 20, 72, 81, 24, 46], ⟨areaIndex (2, 6, 9), true, ((mkRat (141321) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 76, 8, 28, 6, 29, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (2371) 8000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [70, 76, 19, 28, 63, 29, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (1998) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [78, 87, 79], ⟨areaIndex (0, 1, 2), true, ((mkRat (17151) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [24, 87, 80], ⟨areaIndex (0, 2, 4), true, ((mkRat (576303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 5, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (370371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 5, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (7337) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [66, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (62037) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [69, 5, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (284831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [86, 77, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (315697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 11, 83], ⟨areaIndex (0, 7, 9), true, ((mkRat (312017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [72, 16, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (326151) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 16, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (74833) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 7)), [101, 45, 48], ⟨areaIndex (2, 4, 7), false, ((mkRat (887149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [88, 16, 84], ⟨areaIndex (1, 2, 7), true, ((mkRat (198783) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 70, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (367493) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 85, 83], ⟨areaIndex (1, 6, 7), true, ((mkRat (345413) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 91, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (338253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 17, 77, 79, 5, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (97113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 17, 77, 79, 97, 20, 69], ⟨areaIndex (4, 6, 9), true, ((mkRat (63369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 21, 99, 3, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (508913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 21, 99, 3, 1, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (237543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 1, 2, true⟩, [32, 21, 99, 3, 92, 45], ⟨areaIndex (1, 2, 9), false, ((mkRat (20583) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 1, 3, true⟩, [32, 21, 99, 3, 0, 47], ⟨areaIndex (1, 3, 9), false, ((mkRat (41517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [32, 21, 99, 3, 4, 100, 22], ⟨areaIndex (2, 3, 9), true, ((mkRat (8771) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [32, 21, 99, 3, 93, 101, 102], ⟨areaIndex (2, 4, 9), false, ((mkRat (66633) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 21, 99, 3, 5, 70, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (33299) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [32, 21, 99, 3, 95, 104], ⟨areaIndex (3, 7, 9), true, ((mkRat (65117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [32, 21, 99, 3, 94, 19], ⟨areaIndex (4, 7, 9), true, ((mkRat (107127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [32, 21, 99, 3, 12, 106], ⟨areaIndex (7, 8, 9), true, ((mkRat (125031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [34, 24, 80, 87, 98, 113, 69], ⟨areaIndex (3, 6, 9), true, ((mkRat (104469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [36, 89, 11, 87, 1, 101, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (14917) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 107, 80, 77, 90, 28, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (132947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, false⟩, [42, 117, 99, 97, 31, 48], ⟨areaIndex (1, 4, 9), false, ((mkRat (131819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 8, false⟩, [44, 24, 120, 16, 2, 35, 96], ⟨areaIndex (0, 6, 8), true, ((mkRat (2437) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 2, true⟩, [44, 24, 120, 16, 44], ⟨areaIndex (1, 2, 6), false, ((mkRat (138859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [44, 24, 120, 16, 45, 19], ⟨areaIndex (1, 6, 7), false, ((mkRat (87907) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [44, 24, 120, 16, 100, 65], ⟨areaIndex (2, 3, 6), true, ((mkRat (150631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [44, 24, 120, 16, 104, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (53217) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, false⟩, [44, 24, 120, 16, 48, 102], ⟨areaIndex (4, 6, 7), false, ((mkRat (23509) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [45, 88, 105, 16, 45], ⟨areaIndex (2, 6, 7), false, ((mkRat (548369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [125, 83, 21, 85, 100, 126, 22], ⟨areaIndex (2, 3, 9), true, ((mkRat (175859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [54, 117, 116, 69, 100, 101, 103], ⟨areaIndex (1, 2, 9), true, ((mkRat (3161) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 117, 116, 69, 17, 120, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (150663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 117, 116, 69, 126, 24, 88], ⟨areaIndex (2, 6, 9), true, ((mkRat (157439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [56, 118, 28, 27, 100, 103, 131], ⟨areaIndex (1, 2, 8), true, ((mkRat (424467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [56, 118, 28, 27, 17, 105, 132], ⟨areaIndex (1, 6, 8), true, ((mkRat (149669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [56, 118, 28, 27, 112, 21], ⟨areaIndex (1, 8, 9), false, ((mkRat (246421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [56, 118, 28, 27, 126, 88, 133], ⟨areaIndex (2, 6, 8), true, ((mkRat (197083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [56, 118, 28, 27, 25, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (154009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [57, 118, 29, 117, 101, 103, 134], ⟨areaIndex (1, 2, 9), true, ((mkRat (204343) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [57, 118, 29, 117, 120, 105, 135], ⟨areaIndex (1, 6, 9), true, ((mkRat (163939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [57, 118, 29, 117, 24, 88, 137], ⟨areaIndex (2, 6, 9), true, ((mkRat (33121) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [57, 118, 29, 117, 25, 138], ⟨areaIndex (3, 4, 9), true, ((mkRat (74453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [21, 3, 99], ⟨areaIndex (0, 1, 7), true, ((mkRat (371909) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [141, 87, 11], ⟨areaIndex (0, 2, 9), true, ((mkRat (128377) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [119, 77, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (336207) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [123, 11, 121], ⟨areaIndex (0, 8, 9), true, ((mkRat (323427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [126, 16, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (336631) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 16, 120], ⟨areaIndex (1, 2, 4), true, ((mkRat (38167) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [88, 16, 105], ⟨areaIndex (1, 2, 7), true, ((mkRat (83641) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [45, 139, 21], ⟨areaIndex (2, 7, 9), false, ((mkRat (60637) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [141, 16, 140], ⟨areaIndex (1, 2, 9), true, ((mkRat (26409) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 140, 83], ⟨areaIndex (1, 6, 7), true, ((mkRat (95739) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [125, 21, 140], ⟨areaIndex (6, 7, 9), false, ((mkRat (45649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [147, 19, 148, 104, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (5183) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 7⟩), [148, 152, 16, 19, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (127261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [25, 0, 154, 95, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (373721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [138, 95, 27, 5, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (62953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [142, 157, 28, 5, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (154637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [22, 154, 25, 147, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (1167) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [158, 97, 29, 5, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (154761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [159, 19, 25, 148, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (332839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [159, 19, 25, 148, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (134721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 9⟩), [88, 11, 141, 10, 153], ⟨areaIndex (0, 2, 6), true, ((mkRat (143527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [88, 17, 127, 16, 125], ⟨areaIndex (2, 3, 6), true, ((mkRat (174291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [156, 99, 21, 95, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (329837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 7⟩), [151, 99, 21, 144, 150], ⟨areaIndex (0, 1, 9), true, ((mkRat (37023) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [160, 166, 20, 145, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (36079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [20, 99, 21, 167, 109], ⟨areaIndex (4, 7, 9), true, ((mkRat (27441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [29, 166, 20, 146, 110], ⟨areaIndex (1, 8, 9), true, ((mkRat (67893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 8⟩), [130, 169, 28, 151, 112], ⟨areaIndex (2, 8, 9), true, ((mkRat (19021) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [170, 20, 29, 151, 136], ⟨areaIndex (2, 4, 9), true, ((mkRat (216897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [170, 20, 29, 151, 114], ⟨areaIndex (1, 8, 9), true, ((mkRat (6417) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [165, 29, 28, 168, 115], ⟨areaIndex (7, 8, 9), true, ((mkRat (38367) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 7 9), [149, 11, 21, 163, 151, 10, 150], ⟨areaIndex (0, 1, 6), true, ((mkRat (37049) 125000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 9), [162, 11, 160, 174, 20, 77, 112], ⟨areaIndex (0, 4, 6), true, ((mkRat (253829) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [37, 125, 94, 17, 95, 155, 25], ⟨areaIndex (0, 1, 6), false, ((mkRat (392451) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 7), [25, 16, 161, 17, 22, 155, 125], ⟨areaIndex (2, 3, 4), true, ((mkRat (316821) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 6), [177, 152, 24, 156, 164, 19, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (209823) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [158, 21, 29, 156, 28, 19, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (77519) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [25, 16, 19, 164, 156, 24, 129], ⟨areaIndex (1, 3, 4), true, ((mkRat (137009) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 179, 99, 178, 11, 25, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (146061) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [148, 127, 161, 17, 19, 164, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (210897) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 168, 95, 20, 143, 179, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (303749) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [148, 181, 24, 21, 16, 168, 150], ⟨areaIndex (1, 4, 6), true, ((mkRat (16351) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [148, 181, 24, 21, 16, 168, 60], ⟨areaIndex (2, 7, 9), true, ((mkRat (9603) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 173, 94, 28, 95, 29, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (176913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [124, 163, 174], ⟨areaIndex (0, 1, 2), true, ((mkRat (444587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [21, 166, 99], ⟨areaIndex (0, 1, 7), true, ((mkRat (775247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [24, 163, 175], ⟨areaIndex (0, 2, 4), true, ((mkRat (633883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 11, 181], ⟨areaIndex (0, 7, 9), true, ((mkRat (332061) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [164, 16, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (360291) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 16, 184], ⟨areaIndex (1, 2, 4), true, ((mkRat (39601) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 44, 184], ⟨areaIndex (1, 2, 6), false, ((mkRat (127387) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 7)), [192, 45, 48], ⟨areaIndex (2, 4, 7), false, ((mkRat (869673) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [192, 111, 122], ⟨areaIndex (2, 4, 9), false, ((mkRat (164793) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [185, 151, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (56229) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 180, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (384159) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [179, 180, 122], ⟨areaIndex (1, 3, 9), true, ((mkRat (297237) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 140, 181], ⟨areaIndex (1, 6, 7), true, ((mkRat (403) 1000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 125, 181], ⟨areaIndex (1, 6, 9), false, ((mkRat (100237) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 172, 173], ⟨areaIndex (1, 7, 8), true, ((mkRat (406893) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [177, 194, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (35287) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [171, 185, 168], ⟨areaIndex (2, 4, 7), true, ((mkRat (710781) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [168, 108, 181], ⟨areaIndex (4, 6, 7), true, ((mkRat (382563) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [128, 108, 181], ⟨areaIndex (4, 7, 9), false, ((mkRat (197381) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [177, 195], ⟨areaIndex (2, 3, 9), true, ((mkRat (53687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 17, 77, 174, 183, 20, 179], ⟨areaIndex (4, 6, 9), true, ((mkRat (33641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 21, 190, 166, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (488869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [32, 21, 190, 166, 95, 197], ⟨areaIndex (3, 7, 9), true, ((mkRat (70763) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [32, 21, 190, 166, 12, 201], ⟨areaIndex (7, 8, 9), true, ((mkRat (39347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [34, 24, 175, 163, 145, 206, 179], ⟨areaIndex (3, 6, 9), true, ((mkRat (22979) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 182, 175, 77, 186, 28, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (148629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [44, 24, 184, 16, 191, 177], ⟨areaIndex (2, 3, 6), true, ((mkRat (89653) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [44, 24, 184, 16, 196, 203], ⟨areaIndex (2, 6, 7), true, ((mkRat (213231) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 4, true⟩, [45, 214, 199, 16, 192, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (34537) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 1, true⟩, [45, 185, 21, 151, 187, 188], ⟨areaIndex (0, 1, 9), true, ((mkRat (46733) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [45, 185, 21, 151, 47, 52], ⟨areaIndex (3, 7, 9), false, ((mkRat (475891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 1, 2, true⟩, [125, 181, 21, 140, 193, 45], ⟨areaIndex (1, 2, 9), false, ((mkRat (47703) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 1, 3, true⟩, [125, 181, 21, 140, 17, 47], ⟨areaIndex (1, 3, 9), false, ((mkRat (77263) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [125, 181, 21, 140, 191, 213, 202], ⟨areaIndex (2, 3, 9), true, ((mkRat (55511) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 7, true⟩, [125, 181, 21, 140, 19, 204], ⟨areaIndex (4, 7, 9), true, ((mkRat (2237) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [54, 221, 209, 179, 191, 192, 196], ⟨areaIndex (1, 2, 9), true, ((mkRat (43591) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 221, 209, 179, 17, 215, 199], ⟨areaIndex (1, 6, 9), true, ((mkRat (173089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 221, 209, 179, 213, 24, 214], ⟨areaIndex (2, 6, 9), true, ((mkRat (169733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [217, 210, 28, 27, 191, 196, 222], ⟨areaIndex (1, 2, 8), true, ((mkRat (240237) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [217, 210, 28, 27, 197, 198], ⟨areaIndex (1, 3, 8), true, ((mkRat (208233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [217, 210, 28, 27, 17, 199, 223], ⟨areaIndex (1, 6, 8), true, ((mkRat (10577) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [217, 210, 28, 27, 219, 21], ⟨areaIndex (1, 8, 9), false, ((mkRat (3393) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [217, 210, 28, 27, 177, 203, 171], ⟨areaIndex (2, 4, 8), true, ((mkRat (17323) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [217, 210, 28, 27, 213, 214, 224], ⟨areaIndex (2, 6, 8), true, ((mkRat (223069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [217, 210, 28, 27, 25, 179], ⟨areaIndex (3, 4, 8), true, ((mkRat (165921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [217, 210, 28, 27, 54, 205], ⟨areaIndex (4, 7, 8), false, ((mkRat (525623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [232, 210, 29, 221, 192, 196, 225], ⟨areaIndex (1, 2, 9), true, ((mkRat (454761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [232, 210, 29, 221, 180, 197, 226], ⟨areaIndex (1, 3, 9), true, ((mkRat (81757) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [232, 210, 29, 221, 215, 199, 227], ⟨areaIndex (1, 6, 9), true, ((mkRat (191623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [232, 210, 29, 221, 24, 214, 230], ⟨areaIndex (2, 6, 9), true, ((mkRat (89839) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [232, 210, 29, 221, 25, 231], ⟨areaIndex (3, 4, 9), true, ((mkRat (79049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [21, 216, 190], ⟨areaIndex (0, 1, 7), true, ((mkRat (31957) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [211, 77, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (346633) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [213, 16, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (182653) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 16, 215], ⟨areaIndex (1, 2, 4), true, ((mkRat (81037) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [45, 233, 21], ⟨areaIndex (2, 7, 9), false, ((mkRat (439021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [230, 16, 227], ⟨areaIndex (1, 2, 8), true, ((mkRat (485301) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [236, 16, 235], ⟨areaIndex (1, 2, 9), true, ((mkRat (464301) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [218, 16, 235], ⟨areaIndex (2, 6, 9), false, ((mkRat (192407) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [218, 236, 235], ⟨areaIndex (1, 2, 6), false, ((mkRat (105729) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [209, 234, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (773843) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [47, 234, 21], ⟨areaIndex (3, 7, 9), false, ((mkRat (470101) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 235, 181], ⟨areaIndex (1, 6, 7), true, ((mkRat (107671) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [125, 235, 181], ⟨areaIndex (1, 7, 9), false, ((mkRat (101851) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [125, 21, 235], ⟨areaIndex (6, 7, 9), false, ((mkRat (4841) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [189, 0, 33, 31, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (467869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 7, 9⟩), [244, 238, 21, 252, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (84001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 9⟩), [20, 238, 250, 31, 208], ⟨areaIndex (1, 4, 7), true, ((mkRat (110029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [240, 254, 241, 247, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (73733) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [244, 17, 16, 234, 200], ⟨areaIndex (1, 2, 3), true, ((mkRat (367097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 6, 7, 9⟩), [244, 249, 246, 250, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (47933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 9⟩), [171, 16, 24, 244, 245], ⟨areaIndex (1, 2, 4), true, ((mkRat (329257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 9⟩), [245, 44, 24, 244, 16], ⟨areaIndex (2, 4, 9), false, ((mkRat (65571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [237, 0, 255, 239, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (166623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [202, 255, 25, 256, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (332979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 237, 27, 248], ⟨areaIndex (3, 4, 8), true, ((mkRat (16857) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [262, 183, 29, 5, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (163129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [261, 20, 263, 258, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (29477) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [261, 20, 263, 258, 259], ⟨areaIndex (1, 3, 4), true, ((mkRat (6457) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [259, 46, 261, 20, 258], ⟨areaIndex (3, 4, 9), false, ((mkRat (38399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [229, 20, 29, 258, 259], ⟨areaIndex (1, 4, 8), true, ((mkRat (119797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [259, 49, 29, 258, 20], ⟨areaIndex (2, 4, 8), false, ((mkRat (222623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [259, 49, 29, 258, 229], ⟨areaIndex (1, 4, 9), false, ((mkRat (119517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [262, 20, 29, 265, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (83209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 9⟩), [261, 207, 24, 270, 259], ⟨areaIndex (3, 4, 6), true, ((mkRat (229841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 8, 9⟩), [268, 266, 261, 29, 264], ⟨areaIndex (3, 4, 8), false, ((mkRat (231189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 8, 9⟩), [262, 207, 271, 29, 266], ⟨areaIndex (4, 6, 8), true, ((mkRat (114739) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [176, 251, 257, 10, 249], ⟨areaIndex (0, 6, 9), false, ((mkRat (99759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [24, 227, 273, 16, 60], ⟨areaIndex (2, 6, 8), true, ((mkRat (112231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [24, 257, 207, 16, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (36739) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [245, 60, 24, 257, 16], ⟨areaIndex (4, 6, 9), false, ((mkRat (150039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 4⟩), [23, 267, 262, 243, 268], ⟨areaIndex (1, 3, 8), true, ((mkRat (233779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [268, 228, 29, 243, 267], ⟨areaIndex (2, 8, 9), false, ((mkRat (215169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [28, 267, 29, 278, 272], ⟨areaIndex (1, 8, 9), true, ((mkRat (95211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 9⟩), [29, 227, 267, 212, 228], ⟨areaIndex (4, 6, 8), true, ((mkRat (118233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [23, 212, 275, 28, 279], ⟨areaIndex (3, 6, 8), true, ((mkRat (20157) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 9⟩), [28, 281, 282, 29, 272], ⟨areaIndex (6, 8, 9), true, ((mkRat (15999) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [276, 253, 244, 11, 200], ⟨areaIndex (0, 2, 9), true, ((mkRat (600241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 7⟩), [244, 190, 21, 284, 242], ⟨areaIndex (0, 1, 9), true, ((mkRat (478333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 7⟩), [242, 208, 244, 190, 21], ⟨areaIndex (0, 2, 9), false, ((mkRat (324987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [279, 208, 228, 286, 244], ⟨areaIndex (0, 8, 9), false, ((mkRat (265273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 6⟩), [211, 285, 260, 11, 200], ⟨areaIndex (0, 3, 9), true, ((mkRat (351437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [28, 285, 280, 288, 219], ⟨areaIndex (0, 8, 9), true, ((mkRat (115403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 6⟩), [277, 208, 269, 274, 257], ⟨areaIndex (0, 4, 9), false, ((mkRat (111187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [29, 285, 20, 289, 290], ⟨areaIndex (1, 8, 9), true, ((mkRat (196549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [29, 285, 20, 289, 228], ⟨areaIndex (0, 4, 9), true, ((mkRat (402551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 6, 8⟩), [291, 11, 285, 283, 200], ⟨areaIndex (0, 8, 9), true, ((mkRat (118229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [220, 293, 28, 284, 41], ⟨areaIndex (2, 8, 9), true, ((mkRat (197639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [264, 11, 276, 292, 277], ⟨areaIndex (0, 2, 9), true, ((mkRat (639017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [277, 286, 276, 292, 11], ⟨areaIndex (2, 4, 9), false, ((mkRat (253493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [294, 292, 29, 295, 287], ⟨areaIndex (2, 4, 9), true, ((mkRat (65493) 250000))⟩⟩]⟩, .interval 297 296⟩

def mmpm_node_rmmpmmpEndInput : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))]

def mmpm_node_rmmpmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))

def mmpm_node_rmmpmmpEndSignData1 : List SignStep := (mmpm_node_rmmpmmpEnd.signs.drop 0).take 8
def mmpm_node_rmmpmmpEndFacts1 : List SFact := mmpm_node_rmmpmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmpEndFacts0
theorem mmpm_node_rmmpmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts0 mmpm_node_rmmpmmpEndSignData1 = some mmpm_node_rmmpmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpmmpEndSignData2 : List SignStep := (mmpm_node_rmmpmmpEnd.signs.drop 8).take 8
def mmpm_node_rmmpmmpEndFacts2 : List SFact := mmpm_node_rmmpmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmpEndFacts1
theorem mmpm_node_rmmpmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts1 mmpm_node_rmmpmmpEndSignData2 = some mmpm_node_rmmpmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpmmpEndSignData3 : List SignStep := (mmpm_node_rmmpmmpEnd.signs.drop 16).take 8
def mmpm_node_rmmpmmpEndFacts3 : List SFact := mmpm_node_rmmpmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmpEndFacts2
theorem mmpm_node_rmmpmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts2 mmpm_node_rmmpmmpEndSignData3 = some mmpm_node_rmmpmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpmmpEndSignData4 : List SignStep := (mmpm_node_rmmpmmpEnd.signs.drop 24).take 8
def mmpm_node_rmmpmmpEndFacts4 : List SFact := mmpm_node_rmmpmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmpEndFacts3
theorem mmpm_node_rmmpmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts3 mmpm_node_rmmpmmpEndSignData4 = some mmpm_node_rmmpmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts0 mmpm_node_rmmpmmpEnd.signs = some mmpm_node_rmmpmmpEndFacts4 := by
  let chunks := mmpm_node_rmmpmmpEndSignData1 ++ (mmpm_node_rmmpmmpEndSignData2 ++ (mmpm_node_rmmpmmpEndSignData3 ++ (mmpm_node_rmmpmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts0 steps = some mmpm_node_rmmpmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmmpEndSigns1_checked (replaySigns_compose mmpm_node_rmmpmmpEndSigns2_checked (replaySigns_compose mmpm_node_rmmpmmpEndSigns3_checked (mmpm_node_rmmpmmpEndSigns4_checked))))

theorem mmpm_node_rmmpmmpEndSeeds0_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds1_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds2_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds3_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds4_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds5_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds6_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds7_checked :
    (listSlice mmpm_node_rmmpmmpEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndSeeds_checked : mmpm_node_rmmpmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmpEndSeeds0_checked, mmpm_node_rmmpmmpEndSeeds1_checked, mmpm_node_rmmpmmpEndSeeds2_checked, mmpm_node_rmmpmmpEndSeeds3_checked, mmpm_node_rmmpmmpEndSeeds4_checked, mmpm_node_rmmpmmpEndSeeds5_checked, mmpm_node_rmmpmmpEndSeeds6_checked, mmpm_node_rmmpmmpEndSeeds7_checked]

def mmpm_node_rmmpmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (79099) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (58070768147) 100000000000))⟩,
    ⟨19, true, ((mkRat (16940079137) 50000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23747488639) 25000000000))⟩,
    ⟨37, true, ((mkRat (655111) 1000000))⟩,
    ⟨39, true, ((mkRat (5750090997) 10000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (7457985131) 31250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93860415123) 1000000000000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (50306628801) 500000000000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (91393) 100000))⟩,
    ⟨14, false, ((mkRat (10068675417) 50000000000))⟩,
    ⟨17, false, ((mkRat (91393) 100000))⟩,
    ⟨23, false, ((mkRat (4811463121) 25000000000))⟩,
    ⟨24, false, ((mkRat (423209) 500000))⟩,
    ⟨28, false, ((mkRat (234467519807) 500000000000))⟩,
    ⟨29, false, ((mkRat (22769067409) 31250000000))⟩,
    ⟨34, false, ((mkRat (494409873391) 500000000000))⟩,
    ⟨36, false, ((mkRat (63970611987) 125000000000))⟩,
    ⟨37, false, ((mkRat (45157875159) 50000000000))⟩,
    ⟨38, false, ((mkRat (473360875737) 1000000000000))⟩,
    ⟨39, false, ((mkRat (406877697027) 500000000000))⟩,
    ⟨47, false, ((mkRat (455099740411) 500000000000))⟩,
    ⟨48, false, ((mkRat (106927169767) 125000000000))⟩,
    ⟨124, false, ((mkRat (219496863) 625000000))⟩,
    ⟨127, false, ((mkRat (49339059863) 50000000000))⟩,
    ⟨134, false, ((mkRat (179543199111) 500000000000))⟩,
    ⟨137, false, ((mkRat (890129) 1000000))⟩,
    ⟨147, false, ((mkRat (99849520621) 500000000000))⟩,
    ⟨148, false, ((mkRat (137310515163) 500000000000))⟩,
    ⟨178, false, ((mkRat (59689949247) 100000000000))⟩,
    ⟨236, false, ((mkRat (87362908491) 250000000000))⟩,
    ⟨237, false, ((mkRat (4211872389) 7812500000))⟩,
    ⟨247, false, ((mkRat (449121) 500000))⟩,
    ⟨347, false, ((mkRat (399775626609) 500000000000))⟩,
    ⟨349, false, ((mkRat (61191814861) 200000000000))⟩,
    ⟨379, false, ((mkRat (254431802973) 500000000000))⟩,
    ⟨478, false, ((mkRat (68029705233) 125000000000))⟩,
    ⟨17, true, ((mkRat (710801) 1000000))⟩,
    ⟨79, false, ((mkRat (482129) 1000000))⟩,
    ⟨146, false, ((mkRat (33039) 200000))⟩,
    ⟨46, true, ((mkRat (2811) 15625))⟩,
    ⟨134, true, ((mkRat (111257) 500000))⟩,
    ⟨137, true, ((mkRat (702573) 1000000))⟩,
    ⟨139, true, ((mkRat (50947) 250000))⟩,
    ⟨234, true, ((mkRat (242677) 1000000))⟩,
    ⟨348, true, ((mkRat (17979) 125000))⟩,
    ⟨49, true, ((mkRat (270101) 1000000))⟩,
    ⟨346, true, ((mkRat (3119) 20000))⟩,
    ⟨349, true, ((mkRat (148687) 1000000))⟩,
    ⟨134, true, ((mkRat (120343) 500000))⟩,
    ⟨249, true, ((mkRat (22297) 125000))⟩,
    ⟨236, true, ((mkRat (140151) 1000000))⟩,
    ⟨479, true, ((mkRat (9901) 100000))⟩,
    ⟨379, true, ((mkRat (283991) 1000000))⟩,
    ⟨479, true, ((mkRat (102179) 1000000))⟩,
    ⟨789, true, ((mkRat (117381) 1000000))⟩,
    ⟨36, true, ((mkRat (92619) 250000))⟩,
    ⟨126, false, ((mkRat (145237) 1000000))⟩,
    ⟨16, true, ((mkRat (116677) 500000))⟩,
    ⟨46, true, ((mkRat (571) 2500))⟩,
    ⟨139, true, ((mkRat (128413) 500000))⟩,
    ⟨146, true, ((mkRat (28333) 250000))⟩,
    ⟨679, true, ((mkRat (126017) 1000000))⟩,
    ⟨167, true, ((mkRat (60827) 200000))⟩,
    ⟨169, true, ((mkRat (31599) 250000))⟩,
    ⟨369, true, ((mkRat (83959) 500000))⟩,
    ⟨26, true, ((mkRat (254903) 1000000))⟩,
    ⟨267, true, ((mkRat (397997) 1000000))⟩,
    ⟨269, true, ((mkRat (141321) 1000000))⟩,
    ⟨89, true, ((mkRat (2371) 8000))⟩,
    ⟨189, true, ((mkRat (1998) 15625))⟩,
    ⟨12, true, ((mkRat (17151) 50000))⟩,
    ⟨24, true, ((mkRat (576303) 1000000))⟩,
    ⟨47, true, ((mkRat (370371) 500000))⟩,
    ⟨37, true, ((mkRat (7337) 10000))⟩,
    ⟨48, true, ((mkRat (62037) 100000))⟩,
    ⟨49, true, ((mkRat (284831) 1000000))⟩,
    ⟨39, true, ((mkRat (315697) 500000))⟩,
    ⟨79, true, ((mkRat (312017) 1000000))⟩,
    ⟨123, true, ((mkRat (326151) 1000000))⟩,
    ⟨124, true, ((mkRat (74833) 250000))⟩,
    ⟨247, false, ((mkRat (887149) 1000000))⟩,
    ⟨127, true, ((mkRat (198783) 250000))⟩,
    ⟨137, true, ((mkRat (367493) 500000))⟩,
    ⟨167, true, ((mkRat (345413) 1000000))⟩,
    ⟨178, true, ((mkRat (338253) 1000000))⟩,
    ⟨346, true, ((mkRat (97113) 500000))⟩,
    ⟨469, true, ((mkRat (63369) 500000))⟩,
    ⟨19, false, ((mkRat (508913) 1000000))⟩,
    ⟨49, false, ((mkRat (237543) 500000))⟩,
    ⟨129, false, ((mkRat (20583) 40000))⟩,
    ⟨139, false, ((mkRat (41517) 100000))⟩,
    ⟨239, true, ((mkRat (8771) 50000))⟩,
    ⟨249, false, ((mkRat (66633) 200000))⟩,
    ⟨349, false, ((mkRat (33299) 125000))⟩,
    ⟨379, true, ((mkRat (65117) 200000))⟩,
    ⟨479, true, ((mkRat (107127) 1000000))⟩,
    ⟨789, true, ((mkRat (125031) 1000000))⟩,
    ⟨369, true, ((mkRat (104469) 500000))⟩,
    ⟨146, true, ((mkRat (14917) 125000))⟩,
    ⟨689, true, ((mkRat (132947) 1000000))⟩,
    ⟨149, false, ((mkRat (131819) 1000000))⟩,
    ⟨68, true, ((mkRat (2437) 25000))⟩,
    ⟨126, false, ((mkRat (138859) 1000000))⟩,
    ⟨167, false, ((mkRat (87907) 200000))⟩,
    ⟨236, true, ((mkRat (150631) 1000000))⟩,
    ⟨367, true, ((mkRat (53217) 125000))⟩,
    ⟨467, false, ((mkRat (23509) 50000))⟩,
    ⟨267, false, ((mkRat (548369) 1000000))⟩,
    ⟨239, true, ((mkRat (175859) 1000000))⟩,
    ⟨129, true, ((mkRat (3161) 8000))⟩,
    ⟨169, true, ((mkRat (150663) 1000000))⟩,
    ⟨269, true, ((mkRat (157439) 1000000))⟩,
    ⟨128, true, ((mkRat (424467) 1000000))⟩,
    ⟨168, true, ((mkRat (149669) 1000000))⟩,
    ⟨189, false, ((mkRat (246421) 1000000))⟩,
    ⟨268, true, ((mkRat (197083) 1000000))⟩,
    ⟨348, true, ((mkRat (154009) 1000000))⟩,
    ⟨129, true, ((mkRat (204343) 500000))⟩,
    ⟨169, true, ((mkRat (163939) 1000000))⟩,
    ⟨269, true, ((mkRat (33121) 200000))⟩,
    ⟨349, true, ((mkRat (74453) 500000))⟩,
    ⟨17, true, ((mkRat (371909) 500000))⟩,
    ⟨29, true, ((mkRat (128377) 250000))⟩,
    ⟨39, true, ((mkRat (336207) 500000))⟩,
    ⟨89, true, ((mkRat (323427) 1000000))⟩,
    ⟨123, true, ((mkRat (336631) 1000000))⟩,
    ⟨124, true, ((mkRat (38167) 125000))⟩,
    ⟨127, true, ((mkRat (83641) 100000))⟩,
    ⟨279, false, ((mkRat (60637) 125000))⟩,
    ⟨129, true, ((mkRat (26409) 62500))⟩,
    ⟨167, true, ((mkRat (95739) 250000))⟩,
    ⟨679, false, ((mkRat (45649) 250000))⟩,
    ⟨134, true, ((mkRat (5183) 20000))⟩,
    ⟨146, true, ((mkRat (127261) 1000000))⟩,
    ⟨137, true, ((mkRat (373721) 500000))⟩,
    ⟨38, true, ((mkRat (62953) 250000))⟩,
    ⟨348, true, ((mkRat (154637) 1000000))⟩,
    ⟨234, true, ((mkRat (1167) 4000))⟩,
    ⟨349, true, ((mkRat (154761) 1000000))⟩,
    ⟨247, true, ((mkRat (332839) 500000))⟩,
    ⟨134, true, ((mkRat (134721) 500000))⟩,
    ⟨26, true, ((mkRat (143527) 500000))⟩,
    ⟨236, true, ((mkRat (174291) 1000000))⟩,
    ⟨379, true, ((mkRat (329837) 1000000))⟩,
    ⟨19, true, ((mkRat (37023) 100000))⟩,
    ⟨49, true, ((mkRat (36079) 125000))⟩,
    ⟨479, true, ((mkRat (27441) 250000))⟩,
    ⟨189, true, ((mkRat (67893) 500000))⟩,
    ⟨289, true, ((mkRat (19021) 125000))⟩,
    ⟨249, true, ((mkRat (216897) 1000000))⟩,
    ⟨189, true, ((mkRat (6417) 40000))⟩,
    ⟨789, true, ((mkRat (38367) 250000))⟩,
    ⟨16, true, ((mkRat (37049) 125000))⟩,
    ⟨46, true, ((mkRat (253829) 1000000))⟩,
    ⟨16, false, ((mkRat (392451) 1000000))⟩,
    ⟨234, true, ((mkRat (316821) 1000000))⟩,
    ⟨346, true, ((mkRat (209823) 1000000))⟩,
    ⟨349, true, ((mkRat (77519) 500000))⟩,
    ⟨134, true, ((mkRat (137009) 500000))⟩,
    ⟨679, true, ((mkRat (146061) 1000000))⟩,
    ⟨346, true, ((mkRat (210897) 1000000))⟩,
    ⟨49, true, ((mkRat (303749) 1000000))⟩,
    ⟨146, true, ((mkRat (16351) 125000))⟩,
    ⟨279, true, ((mkRat (9603) 25000))⟩,
    ⟨89, true, ((mkRat (176913) 500000))⟩,
    ⟨12, true, ((mkRat (444587) 1000000))⟩,
    ⟨17, true, ((mkRat (775247) 1000000))⟩,
    ⟨24, true, ((mkRat (633883) 1000000))⟩,
    ⟨79, true, ((mkRat (332061) 1000000))⟩,
    ⟨123, true, ((mkRat (360291) 1000000))⟩,
    ⟨124, true, ((mkRat (39601) 125000))⟩,
    ⟨126, false, ((mkRat (127387) 1000000))⟩,
    ⟨247, false, ((mkRat (869673) 1000000))⟩,
    ⟨249, false, ((mkRat (164793) 500000))⟩,
    ⟨127, true, ((mkRat (56229) 62500))⟩,
    ⟨137, true, ((mkRat (384159) 500000))⟩,
    ⟨139, true, ((mkRat (297237) 1000000))⟩,
    ⟨167, true, ((mkRat (403) 1000))⟩,
    ⟨169, false, ((mkRat (100237) 500000))⟩,
    ⟨178, true, ((mkRat (406893) 1000000))⟩,
    ⟨237, true, ((mkRat (35287) 250000))⟩,
    ⟨247, true, ((mkRat (710781) 1000000))⟩,
    ⟨467, true, ((mkRat (382563) 1000000))⟩,
    ⟨479, false, ((mkRat (197381) 1000000))⟩,
    ⟨239, true, ((mkRat (53687) 250000))⟩,
    ⟨469, true, ((mkRat (33641) 250000))⟩,
    ⟨19, false, ((mkRat (488869) 1000000))⟩,
    ⟨379, true, ((mkRat (70763) 200000))⟩,
    ⟨789, true, ((mkRat (39347) 250000))⟩,
    ⟨369, true, ((mkRat (22979) 100000))⟩,
    ⟨689, true, ((mkRat (148629) 1000000))⟩,
    ⟨236, true, ((mkRat (89653) 500000))⟩,
    ⟨267, true, ((mkRat (213231) 500000))⟩,
    ⟨146, true, ((mkRat (34537) 250000))⟩,
    ⟨19, true, ((mkRat (46733) 125000))⟩,
    ⟨379, false, ((mkRat (475891) 1000000))⟩,
    ⟨129, false, ((mkRat (47703) 100000))⟩,
    ⟨139, false, ((mkRat (77263) 200000))⟩,
    ⟨239, true, ((mkRat (55511) 250000))⟩,
    ⟨479, true, ((mkRat (2237) 20000))⟩,
    ⟨129, true, ((mkRat (43591) 100000))⟩,
    ⟨169, true, ((mkRat (173089) 1000000))⟩,
    ⟨269, true, ((mkRat (169733) 1000000))⟩,
    ⟨128, true, ((mkRat (240237) 500000))⟩,
    ⟨138, true, ((mkRat (208233) 1000000))⟩,
    ⟨168, true, ((mkRat (10577) 62500))⟩,
    ⟨189, false, ((mkRat (3393) 15625))⟩,
    ⟨248, true, ((mkRat (17323) 50000))⟩,
    ⟨268, true, ((mkRat (223069) 1000000))⟩,
    ⟨348, true, ((mkRat (165921) 1000000))⟩,
    ⟨478, false, ((mkRat (525623) 1000000))⟩,
    ⟨129, true, ((mkRat (454761) 1000000))⟩,
    ⟨139, true, ((mkRat (81757) 250000))⟩,
    ⟨169, true, ((mkRat (191623) 1000000))⟩,
    ⟨269, true, ((mkRat (89839) 500000))⟩,
    ⟨349, true, ((mkRat (79049) 500000))⟩,
    ⟨17, true, ((mkRat (31957) 40000))⟩,
    ⟨39, true, ((mkRat (346633) 500000))⟩,
    ⟨123, true, ((mkRat (182653) 500000))⟩,
    ⟨124, true, ((mkRat (81037) 250000))⟩,
    ⟨279, false, ((mkRat (439021) 1000000))⟩,
    ⟨128, true, ((mkRat (485301) 1000000))⟩,
    ⟨129, true, ((mkRat (464301) 1000000))⟩,
    ⟨269, false, ((mkRat (192407) 1000000))⟩,
    ⟨126, false, ((mkRat (105729) 1000000))⟩,
    ⟨137, true, ((mkRat (773843) 1000000))⟩,
    ⟨379, false, ((mkRat (470101) 1000000))⟩,
    ⟨167, true, ((mkRat (107671) 250000))⟩,
    ⟨179, false, ((mkRat (101851) 1000000))⟩,
    ⟨679, false, ((mkRat (4841) 31250))⟩,
    ⟨12, true, ((mkRat (467869) 1000000))⟩,
    ⟨19, true, ((mkRat (84001) 200000))⟩,
    ⟨147, true, ((mkRat (110029) 1000000))⟩,
    ⟨134, true, ((mkRat (73733) 250000))⟩,
    ⟨123, true, ((mkRat (367097) 1000000))⟩,
    ⟨169, true, ((mkRat (47933) 250000))⟩,
    ⟨124, true, ((mkRat (329257) 1000000))⟩,
    ⟨249, false, ((mkRat (65571) 250000))⟩,
    ⟨139, true, ((mkRat (166623) 500000))⟩,
    ⟨234, true, ((mkRat (332979) 1000000))⟩,
    ⟨348, true, ((mkRat (16857) 100000))⟩,
    ⟨349, true, ((mkRat (163129) 1000000))⟩,
    ⟨249, true, ((mkRat (29477) 125000))⟩,
    ⟨134, true, ((mkRat (6457) 20000))⟩,
    ⟨349, false, ((mkRat (38399) 200000))⟩,
    ⟨148, true, ((mkRat (119797) 500000))⟩,
    ⟨248, false, ((mkRat (222623) 500000))⟩,
    ⟨149, false, ((mkRat (119517) 1000000))⟩,
    ⟨349, true, ((mkRat (83209) 500000))⟩,
    ⟨346, true, ((mkRat (229841) 1000000))⟩,
    ⟨348, false, ((mkRat (231189) 1000000))⟩,
    ⟨468, true, ((mkRat (114739) 500000))⟩,
    ⟨69, false, ((mkRat (99759) 1000000))⟩,
    ⟨268, true, ((mkRat (112231) 500000))⟩,
    ⟨269, true, ((mkRat (36739) 200000))⟩,
    ⟨469, false, ((mkRat (150039) 1000000))⟩,
    ⟨138, true, ((mkRat (233779) 1000000))⟩,
    ⟨289, false, ((mkRat (215169) 1000000))⟩,
    ⟨189, true, ((mkRat (95211) 500000))⟩,
    ⟨468, true, ((mkRat (118233) 500000))⟩,
    ⟨368, true, ((mkRat (20157) 125000))⟩,
    ⟨689, true, ((mkRat (15999) 100000))⟩,
    ⟨29, true, ((mkRat (600241) 1000000))⟩,
    ⟨19, true, ((mkRat (478333) 1000000))⟩,
    ⟨29, false, ((mkRat (324987) 500000))⟩,
    ⟨89, false, ((mkRat (265273) 500000))⟩,
    ⟨39, true, ((mkRat (351437) 500000))⟩,
    ⟨89, true, ((mkRat (115403) 250000))⟩,
    ⟨49, false, ((mkRat (111187) 250000))⟩,
    ⟨189, true, ((mkRat (196549) 1000000))⟩,
    ⟨49, true, ((mkRat (402551) 1000000))⟩,
    ⟨89, true, ((mkRat (118229) 250000))⟩,
    ⟨289, true, ((mkRat (197639) 1000000))⟩,
    ⟨29, true, ((mkRat (639017) 1000000))⟩,
    ⟨249, false, ((mkRat (253493) 1000000))⟩,
    ⟨249, true, ((mkRat (65493) 250000))⟩]
theorem mmpm_node_rmmpmmpEndRecords_eq : mmpm_node_rmmpmmpEndRecords = mmpm_node_rmmpmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmmpEndArea0_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea1_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea2_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea3_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea4_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea5_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea6_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea7_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea8_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea9_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea10_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea11_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea12_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea13_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea14_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea15_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea16_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea17_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea18_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea19_checked :
    mmpm_node_rmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 mmpm_node_rmmpmmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmpEndArea_checked :
    mmpm_node_rmmpmmpEnd.area.check .mmpm mmpm_node_rmmpmmpEndInput mmpm_node_rmmpmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12)] mmpm_node_rmmpmmpEndRecords_eq (by decide +kernel) mmpm_node_rmmpmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmpEndArea0_checked, mmpm_node_rmmpmmpEndArea1_checked, mmpm_node_rmmpmmpEndArea2_checked, mmpm_node_rmmpmmpEndArea3_checked, mmpm_node_rmmpmmpEndArea4_checked, mmpm_node_rmmpmmpEndArea5_checked, mmpm_node_rmmpmmpEndArea6_checked, mmpm_node_rmmpmmpEndArea7_checked, mmpm_node_rmmpmmpEndArea8_checked, mmpm_node_rmmpmmpEndArea9_checked, mmpm_node_rmmpmmpEndArea10_checked, mmpm_node_rmmpmmpEndArea11_checked, mmpm_node_rmmpmmpEndArea12_checked, mmpm_node_rmmpmmpEndArea13_checked, mmpm_node_rmmpmmpEndArea14_checked, mmpm_node_rmmpmmpEndArea15_checked, mmpm_node_rmmpmmpEndArea16_checked, mmpm_node_rmmpmmpEndArea17_checked, mmpm_node_rmmpmmpEndArea18_checked, mmpm_node_rmmpmmpEndArea19_checked]

theorem mmpm_node_rmmpmmpEnd_checked : mmpm_node_rmmpmmpEnd.check .mmpm mmpm_node_rmmpmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpmmpEndSigns_checked mmpm_node_rmmpmmpEndArea_checked
  rw [← mmpm_node_rmmpmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpmmp : Branch :=
  .area mmpm_node_rmmpmmpEnd

theorem mmpm_node_rmmpmmp_checked : mmpm_node_rmmpmmp.check .mmpm [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true := by
  change mmpm_node_rmmpmmpEnd.check .mmpm mmpm_node_rmmpmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true
  rw [mmpm_node_rmmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
