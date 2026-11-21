module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpmmmEnd : AreaLeaf :=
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
    ⟨[(.floor (0, 1, 2) false, ((mkRat (8087319057) 25000000000))),
    (.floor (0, 1, 3) false, ((mkRat (79099) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (2800341897) 12500000000))),
    (.floor (0, 1, 9) false, ((mkRat (16940079137) 50000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (102243) 250000))),
    (.floor (0, 2, 6) true, ((mkRat (35063112177) 250000000000))),
    (.floor (0, 2, 7) true, ((mkRat (90228527313) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23747488639) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (655111) 1000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (306040340113) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (0, 7, 8) false, ((mkRat (93860415123) 1000000000000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (6409995449) 50000000000))),
    (.floor (1, 3, 4) true, ((mkRat (1559319549) 10000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (91393) 100000))),
    (.cap (0, 1, 7) false .box, ((mkRat (91393) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (81844350753) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494409873391) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (45157875159) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (406877697027) 500000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (237445606619) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455099740411) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (106927169767) 125000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (256933007919) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (3165751367) 5000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (49339059863) 50000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (335625810963) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (179543199111) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890129) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (99849520621) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (4211872389) 7812500000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449121) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (13794303957) 31250000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (399775626609) 500000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (61191814861) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (254431802973) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (68029705233) 125000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (131035992081) 500000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [24, 4, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (710801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 7, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (81563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [10, 3, 1, 13, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (120537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 59, 27, 6, 52], ⟨areaIndex (0, 2, 6), true, ((mkRat (1549) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 60, 19, 9, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (137791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [28, 31, 29, 30, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (17979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 23, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (37749) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 23, 9, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (270101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [33, 2, 23, 12, 43], ⟨areaIndex (1, 4, 8), true, ((mkRat (63803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 9, 62, 6, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (304687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [63, 65, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (148687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [22, 16, 24, 11, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (9901) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [28, 16, 69, 10, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (283991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [28, 24, 70, 22, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (102179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [70, 33, 31, 71, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (117381) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [17, 13, 25, 58, 21, 8, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (122601) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [64, 13, 21, 10, 19, 11, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (156489) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [64, 16, 68, 58, 23, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (48181) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 8 9), [66, 16, 33, 58, 23, 15, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (121331) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [67, 13, 74, 8, 25, 10, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (160119) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [74, 16, 32, 10, 68, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (8131) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [6, 19, 25, 1, 61, 64, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (6951) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [13, 75, 16, 19, 14, 20, 34], ⟨areaIndex (6, 7, 9), true, ((mkRat (30881) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 9), [25, 75, 27, 64, 26, 19, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (104089) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 81, 64, 14, 2, 78, 37], ⟨areaIndex (1, 6, 9), true, ((mkRat (113251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 61, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (3409) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 9, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (370371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 9, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (7337) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 9, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (284831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 9, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (7309) 12500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 80], ⟨areaIndex (0, 7, 9), true, ((mkRat (77381) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 82, 80], ⟨areaIndex (1, 6, 7), true, ((mkRat (13191) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 76, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (5183) 15625))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [77, 25, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (51201) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [25, 27, 81], ⟨areaIndex (2, 4, 9), true, ((mkRat (290089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [35, 89, 13, 3, 1, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (130169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 88, 4, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (255703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [35, 24, 88, 4, 2, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (238911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [35, 24, 88, 4, 6, 17, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (208797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 88, 4, 9, 64, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (286821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [35, 24, 88, 4, 84, 22], ⟨areaIndex (4, 7, 9), true, ((mkRat (106873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [35, 24, 88, 4, 15, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (121893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [37, 74, 79, 93, 87, 68], ⟨areaIndex (3, 6, 9), true, ((mkRat (131683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [39, 100, 14, 93, 2, 64, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (51971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 98, 88, 86, 85, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (322151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 77, 19, 73, 23, 92, 68], ⟨areaIndex (4, 6, 9), true, ((mkRat (33183) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [96, 103, 27, 25, 6, 83], ⟨areaIndex (0, 2, 6), true, ((mkRat (166999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [53, 98, 102, 68, 19, 101, 89], ⟨areaIndex (1, 6, 9), true, ((mkRat (442) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [55, 99, 31, 30, 19, 89, 105], ⟨areaIndex (1, 6, 8), true, ((mkRat (1161) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [55, 99, 31, 30, 28, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (154009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [56, 99, 33, 98, 101, 89, 106], ⟨areaIndex (1, 6, 9), true, ((mkRat (150619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [56, 99, 33, 98, 28, 107], ⟨areaIndex (3, 4, 9), true, ((mkRat (74417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 4, 88], ⟨areaIndex (0, 1, 7), true, ((mkRat (29653) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 104, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (352999) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 108, 80], ⟨areaIndex (1, 6, 7), true, ((mkRat (367143) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 103], ⟨areaIndex (2, 4, 9), true, ((mkRat (79683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 84, 6, 85, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (373123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 111, 27, 6, 96], ⟨areaIndex (0, 2, 6), true, ((mkRat (84847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [107, 85, 30, 9, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (62953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [109, 116, 31, 9, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (30923) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [113, 2, 23, 6, 95], ⟨areaIndex (1, 2, 4), true, ((mkRat (28327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [109, 2, 23, 9, 95], ⟨areaIndex (1, 3, 4), true, ((mkRat (213849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [113, 84, 98, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (19469) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [117, 120, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (6383) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 88, 24, 120, 94], ⟨areaIndex (4, 7, 9), true, ((mkRat (56467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [113, 88, 122, 111, 95], ⟨areaIndex (2, 7, 9), true, ((mkRat (2899) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [102, 33, 31, 122, 97], ⟨areaIndex (7, 8, 9), true, ((mkRat (141073) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [118, 13, 25, 110, 101, 114, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (66413) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [119, 13, 101, 85, 19, 84, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (180581) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [119, 88, 121, 110, 23, 85, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (34707) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [91, 13, 126, 114, 25, 85, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (47711) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [126, 88, 103, 85, 121, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (92353) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [112, 6, 13, 118, 110, 25, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (129289) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [110, 113, 24, 6, 88, 118, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (1771) 5000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [117, 27, 33, 128, 31, 25, 97], ⟨areaIndex (2, 6, 8), true, ((mkRat (142167) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 121, 88, 126, 14, 28, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (68403) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 2 7), [0, 122, 114, 23, 110, 113, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (311637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 131, 88], ⟨areaIndex (0, 1, 7), true, ((mkRat (189181) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 115, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (177847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 133], ⟨areaIndex (0, 7, 9), true, ((mkRat (161403) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [27, 125, 108], ⟨areaIndex (1, 2, 9), true, ((mkRat (75289) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [123, 138, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (151869) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [28, 119, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (708149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 108, 133], ⟨areaIndex (1, 6, 7), true, ((mkRat (15217) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [128, 25, 126], ⟨areaIndex (2, 3, 4), true, ((mkRat (18577) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [35, 141, 13, 130, 1, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (11523) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 137, 131, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (124531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [35, 24, 137, 131, 2, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (463243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [35, 24, 137, 131, 6, 118, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (397931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [35, 24, 137, 131, 114, 139], ⟨areaIndex (2, 7, 9), true, ((mkRat (306173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 137, 131, 9, 119, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (263591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [39, 129, 14, 143, 2, 119, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (106811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 122, 137, 134, 85, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (84291) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [46, 132, 106, 125, 23, 113, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (141803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [51, 122, 147, 113, 0, 2, 135], ⟨areaIndex (0, 1, 9), true, ((mkRat (71499) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [51, 122, 147, 113, 6, 84], ⟨areaIndex (0, 4, 9), true, ((mkRat (314263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 122, 147, 113, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (60387) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [146, 151, 27, 25, 6, 136], ⟨areaIndex (0, 2, 6), true, ((mkRat (178709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [53, 122, 150, 121, 19, 149, 141], ⟨areaIndex (1, 6, 9), true, ((mkRat (39047) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [154, 124, 31, 30, 140, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (7591) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [154, 124, 31, 30, 19, 141, 156], ⟨areaIndex (1, 6, 8), true, ((mkRat (32099) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [154, 124, 31, 30, 28, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (1027) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [154, 124, 31, 30, 53, 57], ⟨areaIndex (4, 7, 8), false, ((mkRat (271081) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [160, 124, 33, 122, 119, 140, 157], ⟨areaIndex (1, 3, 9), true, ((mkRat (142479) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [160, 124, 33, 122, 149, 141, 158], ⟨areaIndex (1, 6, 9), true, ((mkRat (2577) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 152, 137], ⟨areaIndex (0, 1, 7), true, ((mkRat (773301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 155, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (364709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [122, 153, 137], ⟨areaIndex (0, 4, 7), true, ((mkRat (750003) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [150, 161, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (357561) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 162, 133], ⟨areaIndex (1, 6, 7), true, ((mkRat (197367) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 151], ⟨areaIndex (2, 4, 9), true, ((mkRat (327803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 165, 6, 85, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (186997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 164, 27, 6, 146], ⟨areaIndex (0, 2, 6), true, ((mkRat (11301) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [168, 2, 23, 6, 145], ⟨areaIndex (1, 2, 4), true, ((mkRat (147913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [121, 2, 23, 9, 145], ⟨areaIndex (1, 3, 4), true, ((mkRat (13921) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [168, 165, 122, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (81281) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [159, 173, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (82863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [166, 13, 167, 85, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (19483) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 137, 24, 173, 144], ⟨areaIndex (4, 7, 9), true, ((mkRat (15121) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [168, 137, 176, 164, 145], ⟨areaIndex (2, 7, 9), true, ((mkRat (323663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [150, 33, 31, 176, 148], ⟨areaIndex (7, 8, 9), true, ((mkRat (161637) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [171, 13, 25, 163, 149, 169, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (138013) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [172, 13, 149, 85, 19, 165, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (184731) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [142, 13, 180, 169, 25, 85, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (198323) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [180, 137, 151, 85, 174, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (98377) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [163, 168, 24, 6, 137, 171, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (188853) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [175, 6, 13, 142, 85, 25, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (301461) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [159, 27, 33, 181, 31, 25, 148], ⟨areaIndex (2, 6, 8), true, ((mkRat (160759) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 174, 137, 180, 14, 28, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (28233) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 2 7), [0, 176, 169, 23, 163, 168, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (331789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 183, 137], ⟨areaIndex (0, 1, 7), true, ((mkRat (99189) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 170, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (11463) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [174, 9, 145], ⟨areaIndex (0, 3, 9), true, ((mkRat (326191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [176, 187, 137], ⟨areaIndex (0, 4, 7), true, ((mkRat (775563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 186], ⟨areaIndex (0, 7, 9), true, ((mkRat (65433) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [27, 179, 162], ⟨areaIndex (1, 2, 9), true, ((mkRat (395941) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [177, 193, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (203151) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 162, 186], ⟨areaIndex (1, 6, 7), true, ((mkRat (399093) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [181, 25, 180], ⟨areaIndex (2, 3, 4), true, ((mkRat (238027) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 31, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (347637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 192, 183, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (98753) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [35, 24, 192, 183, 2, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (229229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [35, 24, 192, 183, 6, 171, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (97681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [35, 24, 192, 183, 169, 194], ⟨areaIndex (2, 7, 9), true, ((mkRat (328949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 192, 183, 9, 172, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (31947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [39, 182, 14, 184, 2, 172, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (53913) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [46, 185, 158, 179, 23, 168, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (7457) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [51, 176, 201, 168, 0, 2, 188], ⟨areaIndex (0, 1, 9), true, ((mkRat (94921) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [51, 176, 201, 168, 5, 37, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (202967) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [51, 176, 201, 168, 6, 191], ⟨areaIndex (0, 4, 9), true, ((mkRat (338109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [51, 176, 201, 168, 169, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (12659) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 176, 201, 168, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (118173) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [51, 176, 201, 168, 51], ⟨areaIndex (4, 7, 9), false, ((mkRat (24149) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [200, 204, 27, 25, 6, 189], ⟨areaIndex (0, 2, 6), true, ((mkRat (46163) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [209, 178, 31, 30, 19, 195, 162], ⟨areaIndex (1, 6, 8), true, ((mkRat (167373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [209, 178, 31, 30, 28, 174], ⟨areaIndex (3, 4, 8), true, ((mkRat (169147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [209, 178, 31, 30, 53, 210], ⟨areaIndex (4, 7, 8), false, ((mkRat (16639) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [214, 178, 33, 176, 203, 195, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (43057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 205, 192], ⟨areaIndex (0, 1, 7), true, ((mkRat (799849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 211, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (92663) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [176, 207, 192], ⟨areaIndex (0, 4, 7), true, ((mkRat (393121) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 204], ⟨areaIndex (2, 4, 9), true, ((mkRat (16757) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 218, 6, 85, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (188701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [85, 14, 190, 13, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (39777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 217, 27, 6, 200], ⟨areaIndex (0, 2, 6), true, ((mkRat (37113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [219, 2, 23, 6, 199], ⟨areaIndex (1, 2, 4), true, ((mkRat (75473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [174, 2, 23, 9, 199], ⟨areaIndex (1, 3, 4), true, ((mkRat (226309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [219, 218, 176, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (348429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [213, 225, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (172169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 192, 24, 225, 198], ⟨areaIndex (4, 7, 9), true, ((mkRat (127247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [219, 192, 227, 217, 199], ⟨areaIndex (2, 7, 9), true, ((mkRat (171019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [197, 33, 31, 227, 202], ⟨areaIndex (7, 8, 9), true, ((mkRat (86401) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [223, 13, 25, 216, 203, 220, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (4433) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [224, 13, 203, 85, 19, 218, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (189597) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [196, 13, 231, 220, 25, 85, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (10111) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [231, 192, 204, 85, 226, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (5149) 25000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [216, 219, 24, 6, 192, 223, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (1583) 4000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [213, 27, 33, 232, 31, 25, 202], ⟨areaIndex (2, 6, 8), true, ((mkRat (6759) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 226, 192, 231, 14, 28, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (28839) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 2 7), [0, 227, 220, 23, 216, 219, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (69787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 222, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (74313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [226, 9, 199], ⟨areaIndex (0, 3, 9), true, ((mkRat (66361) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [227, 237, 192], ⟨areaIndex (0, 4, 7), true, ((mkRat (803347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 236], ⟨areaIndex (0, 7, 9), true, ((mkRat (66039) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 215, 236], ⟨areaIndex (1, 6, 7), true, ((mkRat (409423) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [232, 25, 231], ⟨areaIndex (2, 3, 4), true, ((mkRat (484817) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [219, 228, 227], ⟨areaIndex (2, 4, 7), true, ((mkRat (32177) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 219, 227], ⟨areaIndex (2, 7, 9), false, ((mkRat (87171) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 31, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (179401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 241, 234, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (98147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [35, 24, 241, 234, 6, 223, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (4827) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 241, 234, 9, 224, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (15681) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [206, 233, 14, 221, 2, 224, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (10827) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 227, 241, 237, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (226379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [41, 227, 241, 237, 220, 244], ⟨areaIndex (2, 7, 9), true, ((mkRat (43073) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [46, 235, 212, 230, 23, 219, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (4793) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [51, 227, 252, 219, 5, 37, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (401803) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [51, 227, 252, 219, 6, 240], ⟨areaIndex (0, 4, 9), true, ((mkRat (357669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [51, 227, 252, 219, 220, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (194097) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 227, 252, 219, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (464341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [51, 227, 252, 219, 51], ⟨areaIndex (4, 7, 9), false, ((mkRat (109259) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [248, 253, 27, 25, 6, 238], ⟨areaIndex (0, 2, 6), true, ((mkRat (93989) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [257, 229, 31, 30, 19, 242, 215], ⟨areaIndex (1, 6, 8), true, ((mkRat (86121) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [257, 229, 31, 30, 28, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (173479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [257, 229, 31, 30, 53, 258], ⟨areaIndex (4, 7, 8), false, ((mkRat (523043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [262, 229, 33, 227, 250, 242, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (177379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 234, 241], ⟨areaIndex (0, 1, 7), true, ((mkRat (163789) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 259, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (186989) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [227, 255, 241], ⟨areaIndex (0, 4, 7), true, ((mkRat (815111) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [219, 252, 227], ⟨areaIndex (2, 4, 7), true, ((mkRat (806971) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 253], ⟨areaIndex (2, 4, 9), true, ((mkRat (21211) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 266, 6, 85, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (380117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [85, 14, 239, 13, 256], ⟨areaIndex (0, 3, 6), true, ((mkRat (167377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 265, 27, 6, 248], ⟨areaIndex (0, 2, 6), true, ((mkRat (2357) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [268, 2, 23, 6, 251], ⟨areaIndex (1, 2, 4), true, ((mkRat (38429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [226, 2, 23, 9, 251], ⟨areaIndex (1, 3, 4), true, ((mkRat (230481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [268, 266, 227, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (365903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [261, 274, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (177477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 241, 24, 274, 247], ⟨areaIndex (4, 7, 9), true, ((mkRat (65959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [268, 241, 276, 265, 251], ⟨areaIndex (2, 7, 9), true, ((mkRat (35647) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [268, 241, 276, 265, 245], ⟨areaIndex (0, 4, 9), true, ((mkRat (185147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [246, 33, 31, 276, 249], ⟨areaIndex (7, 8, 9), true, ((mkRat (36379) 200000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [267, 14, 276, 271, 268, 13, 245], ⟨areaIndex (0, 4, 6), true, ((mkRat (30167) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [272, 13, 25, 264, 250, 269, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (144597) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [273, 13, 250, 85, 19, 266, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (48329) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [243, 13, 282, 269, 25, 85, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (102617) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [282, 241, 253, 85, 275, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (211897) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [264, 268, 24, 6, 241, 272, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (81653) 200000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [261, 27, 33, 283, 31, 25, 249], ⟨areaIndex (2, 6, 8), true, ((mkRat (3497) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 275, 241, 282, 14, 28, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (146517) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 279, 266, 31, 85, 33, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (396249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 271, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (2341) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [275, 9, 251], ⟨areaIndex (0, 3, 9), true, ((mkRat (337309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [276, 278, 241], ⟨areaIndex (0, 4, 7), true, ((mkRat (832407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 287], ⟨areaIndex (0, 7, 9), true, ((mkRat (332517) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 263, 287], ⟨areaIndex (1, 6, 7), true, ((mkRat (6514) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [268, 277, 276], ⟨areaIndex (2, 4, 7), true, ((mkRat (206941) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 268, 276], ⟨areaIndex (2, 7, 9), false, ((mkRat (106737) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [276, 253, 287], ⟨areaIndex (4, 6, 7), true, ((mkRat (431811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 292, 285, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (488413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 292, 285, 9, 273, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (61693) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 282, 280, 270, 288, 31, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (30457) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [254, 284, 14, 270, 2, 273, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (10891) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 276, 292, 278, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (89153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [41, 276, 292, 278, 6, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (76127) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [41, 276, 292, 278, 269, 294], ⟨areaIndex (2, 7, 9), true, ((mkRat (89373) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [46, 286, 260, 281, 23, 268, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (156219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [51, 276, 303, 268, 5, 37, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (99697) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [51, 276, 303, 268, 6, 291], ⟨areaIndex (0, 4, 9), true, ((mkRat (93641) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [51, 276, 303, 268, 269, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (376807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 276, 303, 268, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (28701) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [51, 276, 303, 268, 51], ⟨areaIndex (4, 7, 9), false, ((mkRat (100687) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [302, 304, 27, 25, 6, 289], ⟨areaIndex (0, 2, 6), true, ((mkRat (191439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 9, false⟩, [302, 304, 27, 25, 302], ⟨areaIndex (4, 6, 9), false, ((mkRat (38927) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 9, true⟩, [302, 304, 27, 25, 295, 276], ⟨areaIndex (6, 7, 9), false, ((mkRat (93043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [308, 279, 31, 30, 19, 293, 263], ⟨areaIndex (1, 6, 8), true, ((mkRat (175683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [308, 279, 31, 30, 28, 275], ⟨areaIndex (3, 4, 8), true, ((mkRat (17649) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [308, 279, 31, 30, 282, 296, 304], ⟨areaIndex (4, 6, 8), true, ((mkRat (9069) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [308, 279, 31, 30, 53, 309], ⟨areaIndex (4, 7, 8), false, ((mkRat (103297) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [316, 279, 33, 276, 300, 293, 313], ⟨areaIndex (1, 6, 9), true, ((mkRat (181421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 285, 292], ⟨areaIndex (0, 1, 7), true, ((mkRat (416891) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 310, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (377439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [276, 306, 292], ⟨areaIndex (0, 4, 7), true, ((mkRat (838999) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [268, 303, 276], ⟨areaIndex (2, 4, 7), true, ((mkRat (414393) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 304], ⟨areaIndex (2, 4, 9), true, ((mkRat (342219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 292, 319, 85, 305], ⟨areaIndex (0, 2, 7), true, ((mkRat (385983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [85, 14, 290, 13, 307], ⟨areaIndex (0, 3, 6), true, ((mkRat (347587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [25, 319, 27, 6, 302], ⟨areaIndex (0, 2, 6), true, ((mkRat (96071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [322, 2, 23, 6, 301], ⟨areaIndex (1, 2, 4), true, ((mkRat (156721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [275, 2, 23, 9, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (58801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [322, 320, 276, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (37971) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [314, 328, 33, 9, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (181613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 8, 9⟩), [25, 299, 27, 315, 311], ⟨areaIndex (2, 6, 8), true, ((mkRat (181097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 292, 24, 328, 297], ⟨areaIndex (4, 7, 9), true, ((mkRat (135617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [322, 292, 331, 319, 301], ⟨areaIndex (2, 7, 9), true, ((mkRat (370107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [322, 292, 331, 319, 295], ⟨areaIndex (0, 4, 9), true, ((mkRat (193209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 333, 33, 290, 298], ⟨areaIndex (0, 8, 9), true, ((mkRat (99967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [331, 334, 33, 292, 301], ⟨areaIndex (7, 8, 9), true, ((mkRat (95513) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [321, 14, 331, 325, 322, 13, 295], ⟨areaIndex (0, 4, 6), true, ((mkRat (158053) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [326, 13, 25, 318, 300, 323, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (147389) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [327, 13, 300, 85, 19, 320, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (196741) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [338, 292, 304, 85, 329, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (54089) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [318, 322, 24, 6, 292, 326, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (418019) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 329, 292, 338, 14, 28, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (4641) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 335, 320, 31, 85, 33, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (3279) 8000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 325, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (189071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [329, 9, 301], ⟨areaIndex (0, 3, 9), true, ((mkRat (685747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [331, 333, 292], ⟨areaIndex (0, 4, 7), true, ((mkRat (106819) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 341], ⟨areaIndex (0, 7, 9), true, ((mkRat (20907) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [27, 337, 317], ⟨areaIndex (1, 2, 9), true, ((mkRat (42181) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [332, 347, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (884917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 317, 341], ⟨areaIndex (1, 6, 7), true, ((mkRat (422933) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [322, 332, 331], ⟨areaIndex (2, 4, 7), true, ((mkRat (847943) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 322, 331], ⟨areaIndex (2, 7, 9), false, ((mkRat (210203) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 322, 332], ⟨areaIndex (4, 7, 9), false, ((mkRat (46479) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 31, 335], ⟨areaIndex (3, 7, 9), true, ((mkRat (188513) 500000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [335, 312, 299], ⟨areaIndex (6, 7, 8), true, ((mkRat (6289) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 346, 340, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (243209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [35, 24, 346, 340, 9, 327, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (48559) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 338, 336, 324, 342, 31, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (156047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [305, 339, 14, 324, 2, 327, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (109581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 331, 346, 333, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (440071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [41, 331, 346, 333, 6, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (186677) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [46, 330, 313, 337, 23, 322, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (79113) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [51, 331, 332, 322, 5, 37, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (15857) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [51, 331, 332, 322, 6, 345], ⟨areaIndex (0, 4, 9), true, ((mkRat (9683) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [51, 331, 332, 322, 323, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (367727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 331, 332, 322, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (455613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [360, 361, 27, 25, 6, 343], ⟨areaIndex (0, 2, 6), true, ((mkRat (6127) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 4, false⟩, [360, 361, 27, 25, 360], ⟨areaIndex (2, 4, 6), false, ((mkRat (7633) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [360, 361, 27, 25, 350, 332], ⟨areaIndex (2, 6, 7), true, ((mkRat (18963) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 9, true⟩, [360, 361, 27, 25, 351, 331], ⟨areaIndex (6, 7, 9), false, ((mkRat (35437) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [365, 335, 31, 30, 362, 364], ⟨areaIndex (0, 8, 9), false, ((mkRat (544237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [365, 335, 31, 30, 19, 349, 317], ⟨areaIndex (1, 6, 8), true, ((mkRat (89197) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [365, 335, 31, 30, 53, 352], ⟨areaIndex (4, 7, 8), false, ((mkRat (511091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [372, 335, 33, 331, 358, 349, 371], ⟨areaIndex (1, 6, 9), true, ((mkRat (184859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 340, 346], ⟨areaIndex (0, 1, 7), true, ((mkRat (845531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [27, 366, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (23879) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [331, 363, 346], ⟨areaIndex (0, 4, 7), true, ((mkRat (857449) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [27, 337, 373], ⟨areaIndex (1, 2, 9), true, ((mkRat (13289) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 361], ⟨areaIndex (2, 4, 9), true, ((mkRat (172113) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [329, 353, 331], ⟨areaIndex (3, 4, 7), true, ((mkRat (43391) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [85, 14, 344, 13, 364], ⟨areaIndex (0, 3, 6), true, ((mkRat (71797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [378, 2, 23, 6, 359], ⟨areaIndex (1, 2, 4), true, ((mkRat (39793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [329, 2, 23, 9, 359], ⟨areaIndex (1, 3, 4), true, ((mkRat (119561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [378, 376, 331, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (19517) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 9⟩), [368, 14, 27, 13, 369], ⟨areaIndex (0, 2, 6), true, ((mkRat (3251) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 7, 8, 9⟩), [13, 357, 14, 354, 369], ⟨areaIndex (0, 6, 8), true, ((mkRat (41107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 7⟩), [377, 346, 24, 375, 351], ⟨areaIndex (0, 1, 9), true, ((mkRat (211441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 346, 24, 383, 355], ⟨areaIndex (4, 7, 9), true, ((mkRat (138587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [33, 386, 23, 342, 359], ⟨areaIndex (1, 8, 9), true, ((mkRat (87993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [378, 346, 387, 375, 359], ⟨areaIndex (2, 7, 9), true, ((mkRat (47747) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [378, 346, 387, 375, 351], ⟨areaIndex (0, 4, 9), true, ((mkRat (99961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 390, 33, 344, 370], ⟨areaIndex (3, 4, 9), true, ((mkRat (185507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 390, 33, 344, 356], ⟨areaIndex (0, 8, 9), true, ((mkRat (415823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [387, 392, 33, 346, 359], ⟨areaIndex (7, 8, 9), true, ((mkRat (201643) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 7 9), [348, 14, 24, 384, 377, 13, 351], ⟨areaIndex (0, 1, 6), true, ((mkRat (167927) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [350, 14, 387, 384, 378, 13, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (332313) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [382, 13, 358, 85, 19, 376, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (49889) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [396, 346, 361, 85, 391, 13, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (109919) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [374, 378, 24, 6, 346, 381, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (85129) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 9), [2, 27, 23, 384, 398, 25, 359], ⟨areaIndex (1, 2, 6), true, ((mkRat (6143) 40000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [376, 27, 387, 384, 346, 25, 359], ⟨areaIndex (2, 6, 7), true, ((mkRat (15871) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 391, 346, 396, 14, 379, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (150251) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 393, 376, 31, 85, 33, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (84927) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [367, 384, 395], ⟨areaIndex (0, 2, 4), true, ((mkRat (418249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 384, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (24629) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [389, 404, 364], ⟨areaIndex (0, 2, 7), true, ((mkRat (408313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [391, 9, 359], ⟨areaIndex (0, 3, 9), true, ((mkRat (139067) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 401], ⟨areaIndex (0, 7, 9), true, ((mkRat (336251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [364, 402, 393], ⟨areaIndex (0, 7, 8), true, ((mkRat (258551) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [27, 399, 373], ⟨areaIndex (1, 2, 9), true, ((mkRat (215717) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [389, 409, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (90641) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 373, 401], ⟨areaIndex (1, 6, 7), true, ((mkRat (42811) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 388, 393], ⟨areaIndex (1, 7, 8), true, ((mkRat (470629) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [378, 389, 387], ⟨areaIndex (2, 4, 7), true, ((mkRat (864789) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 378, 387], ⟨areaIndex (2, 7, 9), false, ((mkRat (415429) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 378, 389], ⟨areaIndex (4, 7, 9), false, ((mkRat (4301) 25000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [393, 369, 357], ⟨areaIndex (6, 7, 8), true, ((mkRat (36101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [35, 24, 407, 398, 35], ⟨areaIndex (0, 1, 9), false, ((mkRat (484679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 371, 385, 394, 390, 23, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (159881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 396, 395, 380, 402, 31, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (19991) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [362, 397, 14, 380, 2, 382, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (110139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 387, 407, 390, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (217681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [41, 387, 407, 390, 403, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (9149) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [41, 387, 407, 390, 9, 53], ⟨areaIndex (3, 4, 9), false, ((mkRat (118903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 8, false⟩, [364, 401, 14, 13, 408, 402], ⟨areaIndex (0, 6, 8), true, ((mkRat (172781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [51, 387, 389, 378, 405, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (178981) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [51, 387, 389, 378, 50, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (90593) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 4, false⟩, [422, 418, 27, 25, 422], ⟨areaIndex (2, 4, 6), false, ((mkRat (113079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 9, true⟩, [422, 418, 27, 25, 414, 387], ⟨areaIndex (6, 7, 9), false, ((mkRat (42267) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [426, 393, 31, 30, 19, 411, 373], ⟨areaIndex (1, 6, 8), true, ((mkRat (90331) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [426, 393, 31, 30, 53, 415], ⟨areaIndex (4, 7, 8), false, ((mkRat (126639) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [430, 393, 33, 387, 420, 411, 429], ⟨areaIndex (1, 6, 9), true, ((mkRat (18781) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [387, 390, 407], ⟨areaIndex (0, 4, 7), true, ((mkRat (437341) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [424, 14, 419], ⟨areaIndex (0, 8, 9), true, ((mkRat (425709) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [27, 399, 431], ⟨areaIndex (1, 2, 9), true, ((mkRat (86877) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [25, 27, 418], ⟨areaIndex (2, 4, 9), true, ((mkRat (345881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [435, 432, 387, 403, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (401339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 9⟩), [400, 14, 27, 13, 428], ⟨areaIndex (0, 2, 6), true, ((mkRat (225761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 7, 8, 9⟩), [13, 419, 14, 416, 428], ⟨areaIndex (0, 6, 8), true, ((mkRat (187263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 7⟩), [434, 407, 24, 404, 414], ⟨areaIndex (0, 1, 9), true, ((mkRat (439811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 407, 24, 436, 417], ⟨areaIndex (4, 7, 9), true, ((mkRat (17691) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [33, 439, 23, 433, 421], ⟨areaIndex (1, 8, 9), true, ((mkRat (23111) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [435, 407, 440, 404, 421], ⟨areaIndex (2, 7, 9), true, ((mkRat (395243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [435, 407, 440, 404, 414], ⟨areaIndex (0, 4, 9), true, ((mkRat (414207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 443, 33, 406, 423], ⟨areaIndex (0, 8, 9), true, ((mkRat (216957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [440, 14, 418, 407, 421], ⟨areaIndex (6, 7, 9), true, ((mkRat (38429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [440, 444, 33, 407, 421], ⟨areaIndex (7, 8, 9), true, ((mkRat (42577) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 7 9), [410, 14, 24, 437, 434, 13, 414], ⟨areaIndex (0, 1, 6), true, ((mkRat (350697) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [413, 14, 440, 437, 435, 13, 414], ⟨areaIndex (0, 4, 6), true, ((mkRat (173969) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 6 7 9), [13, 441, 407, 429, 14, 412, 428], ⟨areaIndex (0, 1, 8), true, ((mkRat (179973) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [427, 437, 448], ⟨areaIndex (0, 2, 4), true, ((mkRat (23031) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 437, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (411761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [442, 451, 425], ⟨areaIndex (0, 2, 7), true, ((mkRat (224521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [440, 41, 443], ⟨areaIndex (0, 7, 9), false, ((mkRat (70893) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 14, 445], ⟨areaIndex (0, 7, 9), true, ((mkRat (84929) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [438, 14, 419], ⟨areaIndex (0, 8, 9), true, ((mkRat (440191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [453, 455, 446], ⟨areaIndex (0, 7, 8), true, ((mkRat (298611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 431, 445], ⟨areaIndex (1, 6, 7), true, ((mkRat (217263) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [435, 442, 440], ⟨areaIndex (2, 4, 7), true, ((mkRat (220663) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [440, 418, 445], ⟨areaIndex (4, 6, 7), true, ((mkRat (3641) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 8, false⟩, [35, 457, 13, 447, 449, 456], ⟨areaIndex (0, 6, 8), true, ((mkRat (187839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 429, 460, 447, 443, 23, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (81951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [41, 459, 13, 448, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (14483) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [41, 440, 454, 443, 450, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (175849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [41, 440, 454, 443, 452, 458], ⟨areaIndex (2, 7, 9), true, ((mkRat (49907) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [51, 440, 464, 435, 51], ⟨areaIndex (4, 7, 9), false, ((mkRat (30621) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [463, 461, 27, 25, 51, 465], ⟨areaIndex (4, 6, 7), false, ((mkRat (463681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [466, 445, 440, 461, 462, 13], ⟨areaIndex (0, 6, 9), false, ((mkRat (907) 10000))⟩⟩]⟩, .interval 14 467⟩

def mmpm_node_rmmpmmmEndInput : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))]

def mmpm_node_rmmpmmmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))

def mmpm_node_rmmpmmmEndSignData1 : List SignStep := (mmpm_node_rmmpmmmEnd.signs.drop 0).take 8
def mmpm_node_rmmpmmmEndFacts1 : List SFact := mmpm_node_rmmpmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmmEndFacts0
theorem mmpm_node_rmmpmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts0 mmpm_node_rmmpmmmEndSignData1 = some mmpm_node_rmmpmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpmmmEndSignData2 : List SignStep := (mmpm_node_rmmpmmmEnd.signs.drop 8).take 8
def mmpm_node_rmmpmmmEndFacts2 : List SFact := mmpm_node_rmmpmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmmEndFacts1
theorem mmpm_node_rmmpmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts1 mmpm_node_rmmpmmmEndSignData2 = some mmpm_node_rmmpmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpmmmEndSignData3 : List SignStep := (mmpm_node_rmmpmmmEnd.signs.drop 16).take 8
def mmpm_node_rmmpmmmEndFacts3 : List SFact := mmpm_node_rmmpmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmmEndFacts2
theorem mmpm_node_rmmpmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts2 mmpm_node_rmmpmmmEndSignData3 = some mmpm_node_rmmpmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpmmmEndSignData4 : List SignStep := (mmpm_node_rmmpmmmEnd.signs.drop 24).take 8
def mmpm_node_rmmpmmmEndFacts4 : List SFact := mmpm_node_rmmpmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmmEndFacts3
theorem mmpm_node_rmmpmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts3 mmpm_node_rmmpmmmEndSignData4 = some mmpm_node_rmmpmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts0 mmpm_node_rmmpmmmEnd.signs = some mmpm_node_rmmpmmmEndFacts4 := by
  let chunks := mmpm_node_rmmpmmmEndSignData1 ++ (mmpm_node_rmmpmmmEndSignData2 ++ (mmpm_node_rmmpmmmEndSignData3 ++ (mmpm_node_rmmpmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts0 steps = some mmpm_node_rmmpmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmmmEndSigns1_checked (replaySigns_compose mmpm_node_rmmpmmmEndSigns2_checked (replaySigns_compose mmpm_node_rmmpmmmEndSigns3_checked (mmpm_node_rmmpmmmEndSigns4_checked))))

theorem mmpm_node_rmmpmmmEndSeeds0_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds1_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds2_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds3_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds4_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds5_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds6_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds7_checked :
    (listSlice mmpm_node_rmmpmmmEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndSeeds_checked : mmpm_node_rmmpmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmmEndSeeds0_checked, mmpm_node_rmmpmmmEndSeeds1_checked, mmpm_node_rmmpmmmEndSeeds2_checked, mmpm_node_rmmpmmmEndSeeds3_checked, mmpm_node_rmmpmmmEndSeeds4_checked, mmpm_node_rmmpmmmEndSeeds5_checked, mmpm_node_rmmpmmmEndSeeds6_checked, mmpm_node_rmmpmmmEndSeeds7_checked]

def mmpm_node_rmmpmmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (8087319057) 25000000000))⟩,
    ⟨13, true, ((mkRat (79099) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (2800341897) 12500000000))⟩,
    ⟨19, true, ((mkRat (16940079137) 50000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (102243) 250000))⟩,
    ⟨26, true, ((mkRat (35063112177) 250000000000))⟩,
    ⟨27, true, ((mkRat (90228527313) 250000000000))⟩,
    ⟨34, true, ((mkRat (23747488639) 25000000000))⟩,
    ⟨37, true, ((mkRat (655111) 1000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (306040340113) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93860415123) 1000000000000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (6409995449) 50000000000))⟩,
    ⟨134, true, ((mkRat (1559319549) 10000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (91393) 100000))⟩,
    ⟨17, false, ((mkRat (91393) 100000))⟩,
    ⟨18, false, ((mkRat (81844350753) 100000000000))⟩,
    ⟨34, false, ((mkRat (494409873391) 500000000000))⟩,
    ⟨37, false, ((mkRat (45157875159) 50000000000))⟩,
    ⟨39, false, ((mkRat (406877697027) 500000000000))⟩,
    ⟨46, false, ((mkRat (237445606619) 500000000000))⟩,
    ⟨47, false, ((mkRat (455099740411) 500000000000))⟩,
    ⟨48, false, ((mkRat (106927169767) 125000000000))⟩,
    ⟨49, false, ((mkRat (256933007919) 500000000000))⟩,
    ⟨123, false, ((mkRat (3165751367) 5000000000))⟩,
    ⟨127, false, ((mkRat (49339059863) 50000000000))⟩,
    ⟨128, false, ((mkRat (335625810963) 500000000000))⟩,
    ⟨134, false, ((mkRat (179543199111) 500000000000))⟩,
    ⟨137, false, ((mkRat (890129) 1000000))⟩,
    ⟨147, false, ((mkRat (99849520621) 500000000000))⟩,
    ⟨237, false, ((mkRat (4211872389) 7812500000))⟩,
    ⟨247, false, ((mkRat (449121) 500000))⟩,
    ⟨249, false, ((mkRat (13794303957) 31250000000))⟩,
    ⟨347, false, ((mkRat (399775626609) 500000000000))⟩,
    ⟨349, false, ((mkRat (61191814861) 200000000000))⟩,
    ⟨379, false, ((mkRat (254431802973) 500000000000))⟩,
    ⟨478, false, ((mkRat (68029705233) 125000000000))⟩,
    ⟨479, false, ((mkRat (131035992081) 500000000000))⟩,
    ⟨17, true, ((mkRat (710801) 1000000))⟩,
    ⟨29, true, ((mkRat (81563) 250000))⟩,
    ⟨36, true, ((mkRat (120537) 500000))⟩,
    ⟨26, true, ((mkRat (1549) 10000))⟩,
    ⟨346, true, ((mkRat (137791) 1000000))⟩,
    ⟨348, true, ((mkRat (17979) 125000))⟩,
    ⟨134, true, ((mkRat (37749) 200000))⟩,
    ⟨49, true, ((mkRat (270101) 1000000))⟩,
    ⟨148, true, ((mkRat (63803) 500000))⟩,
    ⟨234, true, ((mkRat (304687) 1000000))⟩,
    ⟨349, true, ((mkRat (148687) 1000000))⟩,
    ⟨479, true, ((mkRat (9901) 100000))⟩,
    ⟨379, true, ((mkRat (283991) 1000000))⟩,
    ⟨479, true, ((mkRat (102179) 1000000))⟩,
    ⟨789, true, ((mkRat (117381) 1000000))⟩,
    ⟨126, true, ((mkRat (122601) 1000000))⟩,
    ⟨346, true, ((mkRat (156489) 1000000))⟩,
    ⟨139, true, ((mkRat (48181) 200000))⟩,
    ⟨189, true, ((mkRat (121331) 1000000))⟩,
    ⟨236, true, ((mkRat (160119) 1000000))⟩,
    ⟨369, true, ((mkRat (8131) 62500))⟩,
    ⟨46, true, ((mkRat (6951) 31250))⟩,
    ⟨679, true, ((mkRat (30881) 250000))⟩,
    ⟨469, true, ((mkRat (104089) 1000000))⟩,
    ⟨169, true, ((mkRat (113251) 1000000))⟩,
    ⟨29, true, ((mkRat (3409) 10000))⟩,
    ⟨47, true, ((mkRat (370371) 500000))⟩,
    ⟨37, true, ((mkRat (7337) 10000))⟩,
    ⟨49, true, ((mkRat (284831) 1000000))⟩,
    ⟨39, true, ((mkRat (7309) 12500))⟩,
    ⟨79, true, ((mkRat (77381) 250000))⟩,
    ⟨167, true, ((mkRat (13191) 40000))⟩,
    ⟨178, true, ((mkRat (5183) 15625))⟩,
    ⟨234, true, ((mkRat (51201) 125000))⟩,
    ⟨249, true, ((mkRat (290089) 1000000))⟩,
    ⟨36, true, ((mkRat (130169) 500000))⟩,
    ⟨19, false, ((mkRat (255703) 500000))⟩,
    ⟨49, false, ((mkRat (238911) 500000))⟩,
    ⟨249, false, ((mkRat (208797) 500000))⟩,
    ⟨349, false, ((mkRat (286821) 1000000))⟩,
    ⟨479, true, ((mkRat (106873) 1000000))⟩,
    ⟨789, true, ((mkRat (121893) 1000000))⟩,
    ⟨369, true, ((mkRat (131683) 1000000))⟩,
    ⟨146, true, ((mkRat (51971) 500000))⟩,
    ⟨379, true, ((mkRat (322151) 1000000))⟩,
    ⟨469, true, ((mkRat (33183) 250000))⟩,
    ⟨26, true, ((mkRat (166999) 1000000))⟩,
    ⟨169, true, ((mkRat (442) 3125))⟩,
    ⟨168, true, ((mkRat (1161) 8000))⟩,
    ⟨348, true, ((mkRat (154009) 1000000))⟩,
    ⟨169, true, ((mkRat (150619) 1000000))⟩,
    ⟨349, true, ((mkRat (74417) 500000))⟩,
    ⟨17, true, ((mkRat (29653) 40000))⟩,
    ⟨29, true, ((mkRat (352999) 1000000))⟩,
    ⟨167, true, ((mkRat (367143) 1000000))⟩,
    ⟨249, true, ((mkRat (79683) 250000))⟩,
    ⟨27, true, ((mkRat (373123) 1000000))⟩,
    ⟨26, true, ((mkRat (84847) 500000))⟩,
    ⟨38, true, ((mkRat (62953) 250000))⟩,
    ⟨348, true, ((mkRat (30923) 200000))⟩,
    ⟨124, true, ((mkRat (28327) 200000))⟩,
    ⟨134, true, ((mkRat (213849) 1000000))⟩,
    ⟨49, true, ((mkRat (19469) 62500))⟩,
    ⟨349, true, ((mkRat (6383) 40000))⟩,
    ⟨479, true, ((mkRat (56467) 500000))⟩,
    ⟨279, true, ((mkRat (2899) 10000))⟩,
    ⟨789, true, ((mkRat (141073) 1000000))⟩,
    ⟨126, true, ((mkRat (66413) 500000))⟩,
    ⟨346, true, ((mkRat (180581) 1000000))⟩,
    ⟨139, true, ((mkRat (34707) 125000))⟩,
    ⟨236, true, ((mkRat (47711) 250000))⟩,
    ⟨369, true, ((mkRat (92353) 500000))⟩,
    ⟨16, true, ((mkRat (129289) 500000))⟩,
    ⟨19, true, ((mkRat (1771) 5000))⟩,
    ⟨268, true, ((mkRat (142167) 1000000))⟩,
    ⟨679, true, ((mkRat (68403) 500000))⟩,
    ⟨49, true, ((mkRat (311637) 1000000))⟩,
    ⟨17, true, ((mkRat (189181) 250000))⟩,
    ⟨29, true, ((mkRat (177847) 500000))⟩,
    ⟨79, true, ((mkRat (161403) 500000))⟩,
    ⟨129, true, ((mkRat (75289) 200000))⟩,
    ⟨127, true, ((mkRat (151869) 200000))⟩,
    ⟨137, true, ((mkRat (708149) 1000000))⟩,
    ⟨167, true, ((mkRat (15217) 40000))⟩,
    ⟨234, true, ((mkRat (18577) 40000))⟩,
    ⟨36, true, ((mkRat (11523) 40000))⟩,
    ⟨19, false, ((mkRat (124531) 250000))⟩,
    ⟨49, false, ((mkRat (463243) 1000000))⟩,
    ⟨249, false, ((mkRat (397931) 1000000))⟩,
    ⟨279, true, ((mkRat (306173) 1000000))⟩,
    ⟨349, false, ((mkRat (263591) 1000000))⟩,
    ⟨146, true, ((mkRat (106811) 1000000))⟩,
    ⟨379, true, ((mkRat (84291) 250000))⟩,
    ⟨469, true, ((mkRat (141803) 1000000))⟩,
    ⟨19, true, ((mkRat (71499) 200000))⟩,
    ⟨49, true, ((mkRat (314263) 1000000))⟩,
    ⟨379, false, ((mkRat (60387) 125000))⟩,
    ⟨26, true, ((mkRat (178709) 1000000))⟩,
    ⟨169, true, ((mkRat (39047) 250000))⟩,
    ⟨138, true, ((mkRat (7591) 40000))⟩,
    ⟨168, true, ((mkRat (32099) 200000))⟩,
    ⟨348, true, ((mkRat (1027) 6250))⟩,
    ⟨478, false, ((mkRat (271081) 500000))⟩,
    ⟨139, true, ((mkRat (142479) 500000))⟩,
    ⟨169, true, ((mkRat (2577) 15625))⟩,
    ⟨17, true, ((mkRat (773301) 1000000))⟩,
    ⟨29, true, ((mkRat (364709) 1000000))⟩,
    ⟨47, true, ((mkRat (750003) 1000000))⟩,
    ⟨137, true, ((mkRat (357561) 500000))⟩,
    ⟨167, true, ((mkRat (197367) 500000))⟩,
    ⟨249, true, ((mkRat (327803) 1000000))⟩,
    ⟨27, true, ((mkRat (186997) 500000))⟩,
    ⟨26, true, ((mkRat (11301) 62500))⟩,
    ⟨124, true, ((mkRat (147913) 1000000))⟩,
    ⟨134, true, ((mkRat (13921) 62500))⟩,
    ⟨49, true, ((mkRat (81281) 250000))⟩,
    ⟨349, true, ((mkRat (82863) 500000))⟩,
    ⟨367, true, ((mkRat (19483) 50000))⟩,
    ⟨479, true, ((mkRat (15121) 125000))⟩,
    ⟨279, true, ((mkRat (323663) 1000000))⟩,
    ⟨789, true, ((mkRat (161637) 1000000))⟩,
    ⟨126, true, ((mkRat (138013) 1000000))⟩,
    ⟨346, true, ((mkRat (184731) 1000000))⟩,
    ⟨236, true, ((mkRat (198323) 1000000))⟩,
    ⟨369, true, ((mkRat (98377) 500000))⟩,
    ⟨19, true, ((mkRat (188853) 500000))⟩,
    ⟨36, true, ((mkRat (301461) 1000000))⟩,
    ⟨268, true, ((mkRat (160759) 1000000))⟩,
    ⟨679, true, ((mkRat (28233) 200000))⟩,
    ⟨49, true, ((mkRat (331789) 1000000))⟩,
    ⟨17, true, ((mkRat (99189) 125000))⟩,
    ⟨29, true, ((mkRat (11463) 31250))⟩,
    ⟨39, true, ((mkRat (326191) 500000))⟩,
    ⟨47, true, ((mkRat (775563) 1000000))⟩,
    ⟨79, true, ((mkRat (65433) 200000))⟩,
    ⟨129, true, ((mkRat (395941) 1000000))⟩,
    ⟨127, true, ((mkRat (203151) 250000))⟩,
    ⟨167, true, ((mkRat (399093) 1000000))⟩,
    ⟨234, true, ((mkRat (238027) 500000))⟩,
    ⟨379, true, ((mkRat (347637) 1000000))⟩,
    ⟨19, false, ((mkRat (98753) 200000))⟩,
    ⟨49, false, ((mkRat (229229) 500000))⟩,
    ⟨249, false, ((mkRat (97681) 250000))⟩,
    ⟨279, true, ((mkRat (328949) 1000000))⟩,
    ⟨349, false, ((mkRat (31947) 125000))⟩,
    ⟨146, true, ((mkRat (53913) 500000))⟩,
    ⟨469, true, ((mkRat (7457) 50000))⟩,
    ⟨19, true, ((mkRat (94921) 250000))⟩,
    ⟨39, false, ((mkRat (202967) 250000))⟩,
    ⟨49, true, ((mkRat (338109) 1000000))⟩,
    ⟨79, false, ((mkRat (12659) 31250))⟩,
    ⟨379, false, ((mkRat (118173) 250000))⟩,
    ⟨479, false, ((mkRat (24149) 100000))⟩,
    ⟨26, true, ((mkRat (46163) 250000))⟩,
    ⟨168, true, ((mkRat (167373) 1000000))⟩,
    ⟨348, true, ((mkRat (169147) 1000000))⟩,
    ⟨478, false, ((mkRat (16639) 31250))⟩,
    ⟨169, true, ((mkRat (43057) 250000))⟩,
    ⟨17, true, ((mkRat (799849) 1000000))⟩,
    ⟨29, true, ((mkRat (92663) 250000))⟩,
    ⟨47, true, ((mkRat (393121) 500000))⟩,
    ⟨249, true, ((mkRat (16757) 50000))⟩,
    ⟨27, true, ((mkRat (188701) 500000))⟩,
    ⟨36, true, ((mkRat (39777) 125000))⟩,
    ⟨26, true, ((mkRat (37113) 200000))⟩,
    ⟨124, true, ((mkRat (75473) 500000))⟩,
    ⟨134, true, ((mkRat (226309) 1000000))⟩,
    ⟨49, true, ((mkRat (348429) 1000000))⟩,
    ⟨349, true, ((mkRat (172169) 1000000))⟩,
    ⟨479, true, ((mkRat (127247) 1000000))⟩,
    ⟨279, true, ((mkRat (171019) 500000))⟩,
    ⟨789, true, ((mkRat (86401) 500000))⟩,
    ⟨126, true, ((mkRat (4433) 31250))⟩,
    ⟨346, true, ((mkRat (189597) 1000000))⟩,
    ⟨236, true, ((mkRat (10111) 50000))⟩,
    ⟨369, true, ((mkRat (5149) 25000))⟩,
    ⟨19, true, ((mkRat (1583) 4000))⟩,
    ⟨268, true, ((mkRat (6759) 40000))⟩,
    ⟨679, true, ((mkRat (28839) 200000))⟩,
    ⟨49, true, ((mkRat (69787) 200000))⟩,
    ⟨29, true, ((mkRat (74313) 200000))⟩,
    ⟨39, true, ((mkRat (66361) 100000))⟩,
    ⟨47, true, ((mkRat (803347) 1000000))⟩,
    ⟨79, true, ((mkRat (66039) 200000))⟩,
    ⟨167, true, ((mkRat (409423) 1000000))⟩,
    ⟨234, true, ((mkRat (484817) 1000000))⟩,
    ⟨247, true, ((mkRat (32177) 40000))⟩,
    ⟨279, false, ((mkRat (87171) 200000))⟩,
    ⟨379, true, ((mkRat (179401) 500000))⟩,
    ⟨19, false, ((mkRat (98147) 200000))⟩,
    ⟨249, false, ((mkRat (4827) 12500))⟩,
    ⟨349, false, ((mkRat (15681) 62500))⟩,
    ⟨146, true, ((mkRat (10827) 100000))⟩,
    ⟨49, false, ((mkRat (226379) 500000))⟩,
    ⟨279, true, ((mkRat (43073) 125000))⟩,
    ⟨469, true, ((mkRat (4793) 31250))⟩,
    ⟨39, false, ((mkRat (401803) 500000))⟩,
    ⟨49, true, ((mkRat (357669) 1000000))⟩,
    ⟨79, false, ((mkRat (194097) 500000))⟩,
    ⟨379, false, ((mkRat (464341) 1000000))⟩,
    ⟨479, false, ((mkRat (109259) 500000))⟩,
    ⟨26, true, ((mkRat (93989) 500000))⟩,
    ⟨168, true, ((mkRat (86121) 500000))⟩,
    ⟨348, true, ((mkRat (173479) 1000000))⟩,
    ⟨478, false, ((mkRat (523043) 1000000))⟩,
    ⟨169, true, ((mkRat (177379) 1000000))⟩,
    ⟨17, true, ((mkRat (163789) 200000))⟩,
    ⟨29, true, ((mkRat (186989) 500000))⟩,
    ⟨47, true, ((mkRat (815111) 1000000))⟩,
    ⟨247, true, ((mkRat (806971) 1000000))⟩,
    ⟨249, true, ((mkRat (21211) 62500))⟩,
    ⟨27, true, ((mkRat (380117) 1000000))⟩,
    ⟨36, true, ((mkRat (167377) 500000))⟩,
    ⟨26, true, ((mkRat (2357) 12500))⟩,
    ⟨124, true, ((mkRat (38429) 250000))⟩,
    ⟨134, true, ((mkRat (230481) 1000000))⟩,
    ⟨49, true, ((mkRat (365903) 1000000))⟩,
    ⟨349, true, ((mkRat (177477) 1000000))⟩,
    ⟨479, true, ((mkRat (65959) 500000))⟩,
    ⟨279, true, ((mkRat (35647) 100000))⟩,
    ⟨49, true, ((mkRat (185147) 500000))⟩,
    ⟨789, true, ((mkRat (36379) 200000))⟩,
    ⟨46, true, ((mkRat (30167) 100000))⟩,
    ⟨126, true, ((mkRat (144597) 1000000))⟩,
    ⟨346, true, ((mkRat (48329) 250000))⟩,
    ⟨236, true, ((mkRat (102617) 500000))⟩,
    ⟨369, true, ((mkRat (211897) 1000000))⟩,
    ⟨19, true, ((mkRat (81653) 200000))⟩,
    ⟨268, true, ((mkRat (3497) 20000))⟩,
    ⟨679, true, ((mkRat (146517) 1000000))⟩,
    ⟨89, true, ((mkRat (396249) 1000000))⟩,
    ⟨29, true, ((mkRat (2341) 6250))⟩,
    ⟨39, true, ((mkRat (337309) 500000))⟩,
    ⟨47, true, ((mkRat (832407) 1000000))⟩,
    ⟨79, true, ((mkRat (332517) 1000000))⟩,
    ⟨167, true, ((mkRat (6514) 15625))⟩,
    ⟨247, true, ((mkRat (206941) 250000))⟩,
    ⟨279, false, ((mkRat (106737) 250000))⟩,
    ⟨467, true, ((mkRat (431811) 1000000))⟩,
    ⟨19, false, ((mkRat (488413) 1000000))⟩,
    ⟨349, false, ((mkRat (61693) 250000))⟩,
    ⟨689, true, ((mkRat (30457) 200000))⟩,
    ⟨146, true, ((mkRat (10891) 100000))⟩,
    ⟨49, false, ((mkRat (89153) 200000))⟩,
    ⟨249, false, ((mkRat (76127) 200000))⟩,
    ⟨279, true, ((mkRat (89373) 250000))⟩,
    ⟨469, true, ((mkRat (156219) 1000000))⟩,
    ⟨39, false, ((mkRat (99697) 125000))⟩,
    ⟨49, true, ((mkRat (93641) 250000))⟩,
    ⟨79, false, ((mkRat (376807) 1000000))⟩,
    ⟨379, false, ((mkRat (28701) 62500))⟩,
    ⟨479, false, ((mkRat (100687) 500000))⟩,
    ⟨26, true, ((mkRat (191439) 1000000))⟩,
    ⟨469, false, ((mkRat (38927) 200000))⟩,
    ⟨679, false, ((mkRat (93043) 500000))⟩,
    ⟨168, true, ((mkRat (175683) 1000000))⟩,
    ⟨348, true, ((mkRat (17649) 100000))⟩,
    ⟨468, true, ((mkRat (9069) 40000))⟩,
    ⟨478, false, ((mkRat (103297) 200000))⟩,
    ⟨169, true, ((mkRat (181421) 1000000))⟩,
    ⟨17, true, ((mkRat (416891) 500000))⟩,
    ⟨29, true, ((mkRat (377439) 1000000))⟩,
    ⟨47, true, ((mkRat (838999) 1000000))⟩,
    ⟨247, true, ((mkRat (414393) 500000))⟩,
    ⟨249, true, ((mkRat (342219) 1000000))⟩,
    ⟨27, true, ((mkRat (385983) 1000000))⟩,
    ⟨36, true, ((mkRat (347587) 1000000))⟩,
    ⟨26, true, ((mkRat (96071) 500000))⟩,
    ⟨124, true, ((mkRat (156721) 1000000))⟩,
    ⟨134, true, ((mkRat (58801) 250000))⟩,
    ⟨49, true, ((mkRat (37971) 100000))⟩,
    ⟨349, true, ((mkRat (181613) 1000000))⟩,
    ⟨268, true, ((mkRat (181097) 1000000))⟩,
    ⟨479, true, ((mkRat (135617) 1000000))⟩,
    ⟨279, true, ((mkRat (370107) 1000000))⟩,
    ⟨49, true, ((mkRat (193209) 500000))⟩,
    ⟨89, true, ((mkRat (99967) 250000))⟩,
    ⟨789, true, ((mkRat (95513) 500000))⟩,
    ⟨46, true, ((mkRat (158053) 500000))⟩,
    ⟨126, true, ((mkRat (147389) 1000000))⟩,
    ⟨346, true, ((mkRat (196741) 1000000))⟩,
    ⟨369, true, ((mkRat (54089) 250000))⟩,
    ⟨19, true, ((mkRat (418019) 1000000))⟩,
    ⟨679, true, ((mkRat (4641) 31250))⟩,
    ⟨89, true, ((mkRat (3279) 8000))⟩,
    ⟨29, true, ((mkRat (189071) 500000))⟩,
    ⟨39, true, ((mkRat (685747) 1000000))⟩,
    ⟨47, true, ((mkRat (106819) 125000))⟩,
    ⟨79, true, ((mkRat (20907) 62500))⟩,
    ⟨129, true, ((mkRat (42181) 100000))⟩,
    ⟨127, true, ((mkRat (884917) 1000000))⟩,
    ⟨167, true, ((mkRat (422933) 1000000))⟩,
    ⟨247, true, ((mkRat (847943) 1000000))⟩,
    ⟨279, false, ((mkRat (210203) 500000))⟩,
    ⟨479, false, ((mkRat (46479) 250000))⟩,
    ⟨379, true, ((mkRat (188513) 500000))⟩,
    ⟨678, true, ((mkRat (6289) 40000))⟩,
    ⟨19, false, ((mkRat (243209) 500000))⟩,
    ⟨349, false, ((mkRat (48559) 200000))⟩,
    ⟨689, true, ((mkRat (156047) 1000000))⟩,
    ⟨146, true, ((mkRat (109581) 1000000))⟩,
    ⟨49, false, ((mkRat (440071) 1000000))⟩,
    ⟨249, false, ((mkRat (186677) 500000))⟩,
    ⟨469, true, ((mkRat (79113) 500000))⟩,
    ⟨39, false, ((mkRat (15857) 20000))⟩,
    ⟨49, true, ((mkRat (9683) 25000))⟩,
    ⟨79, false, ((mkRat (367727) 1000000))⟩,
    ⟨379, false, ((mkRat (455613) 1000000))⟩,
    ⟨26, true, ((mkRat (6127) 31250))⟩,
    ⟨246, false, ((mkRat (7633) 62500))⟩,
    ⟨267, true, ((mkRat (18963) 62500))⟩,
    ⟨679, false, ((mkRat (35437) 200000))⟩,
    ⟨89, false, ((mkRat (544237) 1000000))⟩,
    ⟨168, true, ((mkRat (89197) 500000))⟩,
    ⟨478, false, ((mkRat (511091) 1000000))⟩,
    ⟨169, true, ((mkRat (184859) 1000000))⟩,
    ⟨17, true, ((mkRat (845531) 1000000))⟩,
    ⟨29, true, ((mkRat (23879) 62500))⟩,
    ⟨47, true, ((mkRat (857449) 1000000))⟩,
    ⟨129, true, ((mkRat (13289) 31250))⟩,
    ⟨249, true, ((mkRat (172113) 500000))⟩,
    ⟨347, true, ((mkRat (43391) 62500))⟩,
    ⟨36, true, ((mkRat (71797) 200000))⟩,
    ⟨124, true, ((mkRat (39793) 250000))⟩,
    ⟨134, true, ((mkRat (119561) 500000))⟩,
    ⟨49, true, ((mkRat (19517) 50000))⟩,
    ⟨26, true, ((mkRat (3251) 15625))⟩,
    ⟨68, true, ((mkRat (41107) 250000))⟩,
    ⟨19, true, ((mkRat (211441) 500000))⟩,
    ⟨479, true, ((mkRat (138587) 1000000))⟩,
    ⟨189, true, ((mkRat (87993) 500000))⟩,
    ⟨279, true, ((mkRat (47747) 125000))⟩,
    ⟨49, true, ((mkRat (99961) 250000))⟩,
    ⟨349, true, ((mkRat (185507) 1000000))⟩,
    ⟨89, true, ((mkRat (415823) 1000000))⟩,
    ⟨789, true, ((mkRat (201643) 1000000))⟩,
    ⟨16, true, ((mkRat (167927) 500000))⟩,
    ⟨46, true, ((mkRat (332313) 1000000))⟩,
    ⟨346, true, ((mkRat (49889) 250000))⟩,
    ⟨369, true, ((mkRat (109919) 500000))⟩,
    ⟨19, true, ((mkRat (85129) 200000))⟩,
    ⟨126, true, ((mkRat (6143) 40000))⟩,
    ⟨267, true, ((mkRat (15871) 50000))⟩,
    ⟨679, true, ((mkRat (150251) 1000000))⟩,
    ⟨89, true, ((mkRat (84927) 200000))⟩,
    ⟨24, true, ((mkRat (418249) 1000000))⟩,
    ⟨29, true, ((mkRat (24629) 62500))⟩,
    ⟨27, true, ((mkRat (408313) 1000000))⟩,
    ⟨39, true, ((mkRat (139067) 200000))⟩,
    ⟨79, true, ((mkRat (336251) 1000000))⟩,
    ⟨78, true, ((mkRat (258551) 1000000))⟩,
    ⟨129, true, ((mkRat (215717) 500000))⟩,
    ⟨127, true, ((mkRat (90641) 100000))⟩,
    ⟨167, true, ((mkRat (42811) 100000))⟩,
    ⟨178, true, ((mkRat (470629) 1000000))⟩,
    ⟨247, true, ((mkRat (864789) 1000000))⟩,
    ⟨279, false, ((mkRat (415429) 1000000))⟩,
    ⟨479, false, ((mkRat (4301) 25000))⟩,
    ⟨678, true, ((mkRat (36101) 200000))⟩,
    ⟨19, false, ((mkRat (484679) 1000000))⟩,
    ⟨469, true, ((mkRat (159881) 1000000))⟩,
    ⟨689, true, ((mkRat (19991) 125000))⟩,
    ⟨146, true, ((mkRat (110139) 1000000))⟩,
    ⟨49, false, ((mkRat (217681) 500000))⟩,
    ⟨249, false, ((mkRat (9149) 25000))⟩,
    ⟨349, false, ((mkRat (118903) 500000))⟩,
    ⟨68, true, ((mkRat (172781) 1000000))⟩,
    ⟨79, false, ((mkRat (178981) 500000))⟩,
    ⟨379, false, ((mkRat (90593) 200000))⟩,
    ⟨246, false, ((mkRat (113079) 1000000))⟩,
    ⟨679, false, ((mkRat (42267) 250000))⟩,
    ⟨168, true, ((mkRat (90331) 500000))⟩,
    ⟨478, false, ((mkRat (126639) 250000))⟩,
    ⟨169, true, ((mkRat (18781) 100000))⟩,
    ⟨47, true, ((mkRat (437341) 500000))⟩,
    ⟨89, true, ((mkRat (425709) 1000000))⟩,
    ⟨129, true, ((mkRat (86877) 200000))⟩,
    ⟨249, true, ((mkRat (345881) 1000000))⟩,
    ⟨49, true, ((mkRat (401339) 1000000))⟩,
    ⟨26, true, ((mkRat (225761) 1000000))⟩,
    ⟨68, true, ((mkRat (187263) 1000000))⟩,
    ⟨19, true, ((mkRat (439811) 1000000))⟩,
    ⟨479, true, ((mkRat (17691) 125000))⟩,
    ⟨189, true, ((mkRat (23111) 125000))⟩,
    ⟨279, true, ((mkRat (395243) 1000000))⟩,
    ⟨49, true, ((mkRat (414207) 1000000))⟩,
    ⟨89, true, ((mkRat (216957) 500000))⟩,
    ⟨679, true, ((mkRat (38429) 250000))⟩,
    ⟨789, true, ((mkRat (42577) 200000))⟩,
    ⟨16, true, ((mkRat (350697) 1000000))⟩,
    ⟨46, true, ((mkRat (173969) 500000))⟩,
    ⟨18, true, ((mkRat (179973) 250000))⟩,
    ⟨24, true, ((mkRat (23031) 50000))⟩,
    ⟨29, true, ((mkRat (411761) 1000000))⟩,
    ⟨27, true, ((mkRat (224521) 500000))⟩,
    ⟨79, false, ((mkRat (70893) 200000))⟩,
    ⟨79, true, ((mkRat (84929) 250000))⟩,
    ⟨89, true, ((mkRat (440191) 1000000))⟩,
    ⟨78, true, ((mkRat (298611) 1000000))⟩,
    ⟨167, true, ((mkRat (217263) 500000))⟩,
    ⟨247, true, ((mkRat (220663) 250000))⟩,
    ⟨467, true, ((mkRat (3641) 8000))⟩,
    ⟨68, true, ((mkRat (187839) 1000000))⟩,
    ⟨469, true, ((mkRat (81951) 500000))⟩,
    ⟨46, false, ((mkRat (14483) 40000))⟩,
    ⟨249, false, ((mkRat (175849) 500000))⟩,
    ⟨279, true, ((mkRat (49907) 125000))⟩,
    ⟨479, false, ((mkRat (30621) 200000))⟩,
    ⟨467, false, ((mkRat (463681) 1000000))⟩,
    ⟨69, false, ((mkRat (907) 10000))⟩]
theorem mmpm_node_rmmpmmmEndRecords_eq : mmpm_node_rmmpmmmEndRecords = mmpm_node_rmmpmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmmmEndArea0_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea1_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea2_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea3_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea4_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea5_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea6_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea7_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea8_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea9_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea10_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea11_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea12_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea13_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea14_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea15_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea16_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea17_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea18_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea19_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea20_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea21_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea22_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea23_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea24_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea25_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea26_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea27_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea28_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea29_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea30_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea31_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea32_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (384,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea33_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (396,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea34_checked :
    mmpm_node_rmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 mmpm_node_rmmpmmmEndRecords (408,2) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmmEndArea_checked :
    mmpm_node_rmmpmmmEnd.area.check .mmpm mmpm_node_rmmpmmmEndInput mmpm_node_rmmpmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 2)] mmpm_node_rmmpmmmEndRecords_eq (by decide +kernel) mmpm_node_rmmpmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmmEndArea0_checked, mmpm_node_rmmpmmmEndArea1_checked, mmpm_node_rmmpmmmEndArea2_checked, mmpm_node_rmmpmmmEndArea3_checked, mmpm_node_rmmpmmmEndArea4_checked, mmpm_node_rmmpmmmEndArea5_checked, mmpm_node_rmmpmmmEndArea6_checked, mmpm_node_rmmpmmmEndArea7_checked, mmpm_node_rmmpmmmEndArea8_checked, mmpm_node_rmmpmmmEndArea9_checked, mmpm_node_rmmpmmmEndArea10_checked, mmpm_node_rmmpmmmEndArea11_checked, mmpm_node_rmmpmmmEndArea12_checked, mmpm_node_rmmpmmmEndArea13_checked, mmpm_node_rmmpmmmEndArea14_checked, mmpm_node_rmmpmmmEndArea15_checked, mmpm_node_rmmpmmmEndArea16_checked, mmpm_node_rmmpmmmEndArea17_checked, mmpm_node_rmmpmmmEndArea18_checked, mmpm_node_rmmpmmmEndArea19_checked, mmpm_node_rmmpmmmEndArea20_checked, mmpm_node_rmmpmmmEndArea21_checked, mmpm_node_rmmpmmmEndArea22_checked, mmpm_node_rmmpmmmEndArea23_checked, mmpm_node_rmmpmmmEndArea24_checked, mmpm_node_rmmpmmmEndArea25_checked, mmpm_node_rmmpmmmEndArea26_checked, mmpm_node_rmmpmmmEndArea27_checked, mmpm_node_rmmpmmmEndArea28_checked, mmpm_node_rmmpmmmEndArea29_checked, mmpm_node_rmmpmmmEndArea30_checked, mmpm_node_rmmpmmmEndArea31_checked, mmpm_node_rmmpmmmEndArea32_checked, mmpm_node_rmmpmmmEndArea33_checked, mmpm_node_rmmpmmmEndArea34_checked]

theorem mmpm_node_rmmpmmmEnd_checked : mmpm_node_rmmpmmmEnd.check .mmpm mmpm_node_rmmpmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpmmmEndSigns_checked mmpm_node_rmmpmmmEndArea_checked
  rw [← mmpm_node_rmmpmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpmmm : Branch :=
  .area mmpm_node_rmmpmmmEnd

theorem mmpm_node_rmmpmmm_checked : mmpm_node_rmmpmmm.check .mmpm [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true := by
  change mmpm_node_rmmpmmmEnd.check .mmpm mmpm_node_rmmpmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))) = true
  rw [mmpm_node_rmmpmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
