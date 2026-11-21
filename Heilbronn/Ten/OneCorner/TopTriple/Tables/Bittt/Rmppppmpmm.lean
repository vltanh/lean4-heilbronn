module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-240337535281) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-35006087203) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-23502101289) 50000000000)),
    .box (0, 5, 7) false ((mkRat (-278067620901) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-164027799189) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-239102145981) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-7356488373) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-76740174249) 250000000000)),
    .box (1, 3, 5) false ((mkRat (4991219313) 250000000000)),
    .box (1, 3, 9) true ((mkRat (56541111) 125000000000)),
    .box (1, 5, 6) true ((mkRat (57887232213) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-54958943859) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-69447520917) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-3871097397) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-5956235761) 40000000000)),
    .box (1, 6, 8) true ((mkRat (-40326573991) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-17614023) 20000000000)),
    .box (1, 7, 9) false ((mkRat (25168943309) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-77153726291) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-34362638887) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-172013703) 1250000000)),
    .box (2, 5, 7) false ((mkRat (-366011568963) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-79677312231) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-232817971431) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (1845175673) 100000000000)),
    .box (2, 6, 9) false ((mkRat (2653283829) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-57220455857) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-63070253999) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-16775541411) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-150847700253) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-4047177881) 500000000000)),
    .box (4, 5, 6) true ((mkRat (-33175428227) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-170661730659) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-32163291161) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-79740326747) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-45978853919) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-529479199) 100000000000)),
    .box (5, 6, 8) true ((mkRat (-17862144537) 500000000000)),
    .box (5, 6, 9) true ((mkRat (193736949) 5000000000)),
    .box (5, 7, 9) false ((mkRat (13003779669) 200000000000)),
    .box (5, 8, 9) false ((mkRat (-55830467583) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (8268047373) 250000000000)),
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true,
    .capacity ⟨(0, 5, 7), [6], 9, ((0, 7, 9), false)⟩ false ((mkRat (65430224941) 100000000000)),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (818857) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (177149066809) 250000000000))),
    (.floor (0, 1, 8) false, ((mkRat (567653781539) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (389751) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (193241274057) 1000000000000))),
    (.floor (0, 2, 6) true, ((mkRat (5864583297) 50000000000))),
    (.floor (0, 2, 7) true, ((mkRat (120788122161) 500000000000))),
    (.floor (0, 2, 9) true, ((mkRat (172444160697) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (227257573777) 250000000000))),
    (.floor (0, 3, 5) true, ((mkRat (452915286873) 1000000000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (240337535281) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (27256822637) 50000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (9111722357) 31250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (244008234037) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (5678051791) 40000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (57220455857) 200000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (22330481789) 31250000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (120659) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (11495303589) 31250000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (14045793531) 25000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (120659) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (21000819609) 25000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (102157510917) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (185071) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (964205184433) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (140409260639) 200000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (94243322907) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (183182267347) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (913853373937) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (24768066979) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (410732305827) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (319782696951) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (719219238779) 1000000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (280952956191) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (682094903191) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (916550396743) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (27864960837) 62500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (39280583997) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (158632005451) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (56708614049) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (34785533631) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (145553) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (127439591043) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (127465274243) 250000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [25, 9, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (379241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [50, 32, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (46979) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [42, 16, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (426337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [8, 2, 17, 75, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (194417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [77, 3, 0, 19, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (5053) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [6, 19, 3, 22, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (5859) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [27, 2, 32, 0, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (150939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [28, 3, 27, 6, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (5859) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [32, 6, 82, 2, 50], ⟨areaIndex (1, 5, 9), true, ((mkRat (26079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [36, 0, 26, 15, 55], ⟨areaIndex (1, 3, 8), true, ((mkRat (41257) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 26, 16, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (69901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [34, 79, 38, 13, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (50697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 15, 43, 13, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (73099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 31, 13, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (63473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 31, 13, 67], ⟨areaIndex (0, 4, 8), true, ((mkRat (364213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [44, 1, 31, 18, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (59919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [33, 13, 86, 8, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (41277) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [44, 5, 31, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (15389) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [24, 14, 29, 7, 25, 13, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (233351) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [91, 19, 86, 11, 33, 77, 61], ⟨areaIndex (2, 3, 6), true, ((mkRat (145287) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [36, 22, 43, 18, 37, 21, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (140013) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [24, 80, 33, 6, 30, 12, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (80889) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [88, 22, 35, 6, 90, 87, 63], ⟨areaIndex (1, 3, 7), true, ((mkRat (175383) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [81, 80, 38, 6, 32, 87, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (94219) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [14, 96, 38, 75, 79, 25, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (186687) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [14, 96, 38, 75, 79, 25, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (338817) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 7), [39, 75, 19, 100, 77, 96, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (14067) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 98, 33, 0, 10, 88, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (262979) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 98, 33, 0, 10, 88, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (362113) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 29, 91, 2, 13, 25, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (83683) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 5 6), [38, 6, 99, 85, 101, 83, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (170913) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 98, 8, 101, 24, 69], ⟨areaIndex (0, 1, 6), true, ((mkRat (67837) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 98, 8, 101, 24, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (383073) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 9), [105, 8, 80, 24, 6, 33, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (282093) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [14, 33, 38, 8, 101, 93, 69], ⟨areaIndex (0, 5, 6), true, ((mkRat (206277) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [39, 8, 19, 107, 77, 33, 71], ⟨areaIndex (0, 3, 6), true, ((mkRat (529) 2000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [39, 8, 19, 107, 77, 33, 57], ⟨areaIndex (2, 4, 7), true, ((mkRat (390511) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [19, 108, 45, 8, 22, 33, 71], ⟨areaIndex (0, 6, 9), true, ((mkRat (102241) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 7), [98, 111, 39, 24, 97, 33, 69], ⟨areaIndex (1, 6, 7), true, ((mkRat (147793) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 43, 22, 84, 6, 41, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (184723) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 43, 31, 87, 5, 37, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (16563) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 6), [98, 18, 110, 90, 106, 35, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (118647) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [115, 109, 87, 32, 6, 38, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (13043) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [75, 39, 103, 19, 7, 113, 48], ⟨areaIndex (2, 6, 7), true, ((mkRat (172981) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 5), [0, 117, 104, 112, 2, 40, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (7553) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [92, 112, 21, 119, 5, 45, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (30577) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [13, 46, 36, 22, 89, 42, 59], ⟨areaIndex (4, 7, 9), true, ((mkRat (78983) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 95, 88, 23, 1, 43, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (109641) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 78, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (380417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [98, 110, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (256167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 109], ⟨areaIndex (0, 1, 6), true, ((mkRat (392277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [113, 125, 19], ⟨areaIndex (0, 1, 7), true, ((mkRat (780863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [51, 125, 19], ⟨areaIndex (1, 6, 7), false, ((mkRat (95999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 110, 109], ⟨areaIndex (0, 3, 5), true, ((mkRat (563777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [42, 87, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (119599) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [116, 102, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (593273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 112, 120], ⟨areaIndex (0, 8, 9), true, ((mkRat (317549) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [94, 96, 98], ⟨areaIndex (1, 2, 3), true, ((mkRat (495503) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 115, 114], ⟨areaIndex (1, 3, 7), true, ((mkRat (443353) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 115, 122], ⟨areaIndex (1, 3, 8), true, ((mkRat (59739) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 121], ⟨areaIndex (3, 4, 7), true, ((mkRat (171983) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (326013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (77077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 1, 3, true⟩, [47, 25, 78, 2, 0, 132], ⟨areaIndex (1, 3, 5), true, ((mkRat (8553) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [48, 138, 128, 2, 123, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (115573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 3, false⟩, [48, 138, 128, 2, 48], ⟨areaIndex (1, 3, 5), false, ((mkRat (61699) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, false⟩, [48, 98, 110, 125, 123, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (71017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [48, 98, 110, 125, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (384557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 9, true⟩, [48, 98, 110, 125, 53, 87], ⟨areaIndex (0, 6, 9), false, ((mkRat (51691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [48, 98, 110, 125, 126, 133], ⟨areaIndex (1, 6, 7), true, ((mkRat (83153) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [48, 98, 110, 125, 5, 134], ⟨areaIndex (1, 6, 8), true, ((mkRat (152517) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [48, 98, 110, 125, 6, 115], ⟨areaIndex (1, 6, 9), true, ((mkRat (202791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 2, 3, false⟩, [48, 98, 110, 125, 7, 132], ⟨areaIndex (2, 3, 6), true, ((mkRat (15393) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 98, 110, 125, 13, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (247029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [48, 98, 110, 125, 130, 90, 135], ⟨areaIndex (4, 6, 7), true, ((mkRat (18959) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [48, 98, 110, 125, 89, 31, 136], ⟨areaIndex (4, 6, 8), true, ((mkRat (240639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 2, 6, false⟩, [49, 29, 17, 2, 141, 96, 33], ⟨areaIndex (2, 5, 6), true, ((mkRat (24557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [124, 32, 109, 2, 48, 142], ⟨areaIndex (0, 3, 5), false, ((mkRat (342321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [124, 32, 109, 2, 52, 20], ⟨areaIndex (0, 5, 8), false, ((mkRat (518183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 9, true⟩, [124, 32, 109, 2, 53, 143], ⟨areaIndex (0, 5, 9), false, ((mkRat (558091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [124, 32, 109, 2, 126, 144], ⟨areaIndex (1, 5, 7), true, ((mkRat (5053) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 8, true⟩, [124, 32, 109, 2, 5, 145], ⟨areaIndex (1, 5, 8), true, ((mkRat (39603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [124, 32, 109, 2, 6, 146], ⟨areaIndex (1, 5, 9), true, ((mkRat (162787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [124, 32, 109, 2, 13, 88, 148], ⟨areaIndex (3, 4, 5), true, ((mkRat (9249) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [124, 32, 109, 2, 130, 90, 149], ⟨areaIndex (4, 5, 7), true, ((mkRat (239087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [124, 32, 109, 2, 89, 31, 150], ⟨areaIndex (4, 5, 8), true, ((mkRat (16903) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [124, 32, 109, 2, 19, 127], ⟨areaIndex (5, 6, 7), false, ((mkRat (144427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [51, 144, 19, 125, 0, 129], ⟨areaIndex (0, 3, 6), true, ((mkRat (68327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [51, 144, 19, 125, 6, 22], ⟨areaIndex (0, 6, 9), true, ((mkRat (52329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 2, true⟩, [152, 38, 109, 162, 123, 65, 25], ⟨areaIndex (1, 2, 6), false, ((mkRat (4567) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [152, 38, 109, 162, 126, 133, 155], ⟨areaIndex (1, 6, 7), true, ((mkRat (44177) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [152, 38, 109, 162, 5, 134, 156], ⟨areaIndex (1, 6, 8), true, ((mkRat (62053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [152, 38, 109, 162, 6, 115, 157], ⟨areaIndex (1, 6, 9), true, ((mkRat (117901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [152, 38, 109, 162, 13, 158], ⟨areaIndex (3, 4, 6), true, ((mkRat (271167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [152, 38, 109, 162, 130, 135, 159], ⟨areaIndex (4, 6, 7), true, ((mkRat (318797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [152, 38, 109, 162, 89, 136, 160], ⟨areaIndex (4, 6, 8), true, ((mkRat (6071) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [58, 42, 22, 87, 5, 134, 92], ⟨areaIndex (1, 8, 9), true, ((mkRat (112283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [58, 42, 22, 87, 89, 136, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (156997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [59, 137, 20, 162, 1, 88, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (43031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [59, 43, 131, 87, 1, 88, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (33567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 0, 4, false⟩, [154, 117, 163, 109, 17, 63], ⟨areaIndex (0, 4, 6), false, ((mkRat (398819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 5, false⟩, [68, 43, 171, 115, 2, 152, 153], ⟨areaIndex (0, 5, 9), false, ((mkRat (139373) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [69, 168, 33, 147, 123, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (80293) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [69, 168, 33, 147, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (299793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [69, 168, 33, 147, 139, 128, 17], ⟨areaIndex (0, 5, 6), true, ((mkRat (55259) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 7, true⟩, [69, 168, 33, 147, 70, 73], ⟨areaIndex (3, 6, 7), false, ((mkRat (102769) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [71, 169, 118, 33, 25, 29, 155], ⟨areaIndex (1, 5, 6), true, ((mkRat (53793) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 4, true⟩, [71, 169, 118, 33, 69, 135], ⟨areaIndex (3, 4, 6), false, ((mkRat (345959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 4, false⟩, [74, 172, 43, 37, 69, 72], ⟨areaIndex (2, 4, 9), false, ((mkRat (254623) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [74, 172, 43, 37, 168, 137], ⟨areaIndex (3, 6, 9), true, ((mkRat (105697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [180, 45, 42, 184, 134, 166, 92], ⟨areaIndex (1, 8, 9), true, ((mkRat (245721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [180, 45, 42, 184, 136, 170, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (89807) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [25, 139, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (208573) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [98, 162, 177], ⟨areaIndex (0, 1, 3), true, ((mkRat (863211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [48, 98, 162], ⟨areaIndex (0, 1, 6), false, ((mkRat (251763) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [181, 2, 179], ⟨areaIndex (0, 1, 6), true, ((mkRat (210811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [189, 181, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (15147) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [165, 190, 19], ⟨areaIndex (0, 1, 7), true, ((mkRat (434019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [51, 190, 19], ⟨areaIndex (1, 6, 7), false, ((mkRat (9013) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [167, 190, 163], ⟨areaIndex (0, 1, 9), true, ((mkRat (381041) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [53, 190, 163], ⟨areaIndex (1, 6, 9), false, ((mkRat (290981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [53, 167, 163], ⟨areaIndex (0, 1, 6), false, ((mkRat (476801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 162, 179], ⟨areaIndex (0, 3, 5), true, ((mkRat (36709) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [152, 38, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (185303) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [43, 87, 131], ⟨areaIndex (0, 3, 8), true, ((mkRat (140589) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [169, 178, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (71159) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 115, 185], ⟨areaIndex (1, 3, 8), true, ((mkRat (504351) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [147, 151, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (73943) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 186], ⟨areaIndex (3, 4, 8), true, ((mkRat (182807) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [42, 184, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (291697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [7, 1, 13, 187, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (419721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 192, 129, 187, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (72593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 9⟩), [7, 194, 87, 187, 48], ⟨areaIndex (0, 2, 9), true, ((mkRat (199783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 6, 7⟩), [206, 190, 187, 19, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (83511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [129, 190, 188, 19, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (2337) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [201, 1, 31, 188, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (65769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [98, 2, 181, 188, 196], ⟨areaIndex (1, 3, 5), true, ((mkRat (23153) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [133, 190, 98, 192, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (90777) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [195, 48, 115, 190, 194], ⟨areaIndex (1, 3, 6), false, ((mkRat (276929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [173, 2, 181, 1, 196], ⟨areaIndex (1, 4, 5), true, ((mkRat (48263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [181, 192, 212, 2, 196], ⟨areaIndex (1, 5, 7), true, ((mkRat (266689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [181, 194, 167, 2, 196], ⟨areaIndex (1, 5, 9), true, ((mkRat (4359) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [210, 197, 211, 13, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (75623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [217, 209, 38, 13, 152], ⟨areaIndex (3, 4, 6), true, ((mkRat (56963) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 199, 43, 13, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (73507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [135, 38, 217, 204, 182], ⟨areaIndex (3, 5, 7), true, ((mkRat (411273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [203, 1, 31, 13, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (72919) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [44, 1, 31, 200, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (72021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [33, 221, 218, 24, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (86813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [202, 2, 25, 197, 140], ⟨areaIndex (0, 2, 5), true, ((mkRat (144259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [220, 181, 38, 215, 161], ⟨areaIndex (1, 3, 5), true, ((mkRat (47809) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [33, 190, 223, 208, 175], ⟨areaIndex (1, 2, 6), true, ((mkRat (17103) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [38, 190, 181, 209, 191], ⟨areaIndex (1, 3, 6), true, ((mkRat (233179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [38, 190, 181, 209, 213], ⟨areaIndex (0, 5, 6), true, ((mkRat (255081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [204, 190, 227, 19, 198], ⟨areaIndex (1, 6, 7), true, ((mkRat (97591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [204, 190, 227, 19, 193], ⟨areaIndex (0, 3, 6), true, ((mkRat (80257) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [167, 19, 190, 45, 193], ⟨areaIndex (0, 6, 9), true, ((mkRat (135671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 4⟩), [33, 230, 218, 208, 175], ⟨areaIndex (2, 3, 6), true, ((mkRat (97069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 7⟩), [232, 19, 204, 208, 198], ⟨areaIndex (2, 6, 7), true, ((mkRat (11261) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [233, 227, 204, 226, 193], ⟨areaIndex (2, 3, 6), true, ((mkRat (50983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [38, 229, 204, 181, 161], ⟨areaIndex (1, 3, 6), true, ((mkRat (234327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [38, 229, 204, 181, 213], ⟨areaIndex (5, 6, 7), true, ((mkRat (244417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [135, 192, 222, 129, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (447353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 6⟩), [204, 215, 237, 236, 193], ⟨areaIndex (3, 5, 7), true, ((mkRat (415251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 194, 174, 219, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (41789) 250000))⟩⟩,
    ⟨.relation (.six 0 1 2 3 4 6), [218, 187, 33, 188, 234, 1, 196], ⟨areaIndex (2, 3, 4), true, ((mkRat (6711) 12500))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 6), [221, 228, 218, 2, 235, 17, 152], ⟨areaIndex (1, 4, 6), true, ((mkRat (17919) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [24, 231, 33, 194, 241, 207, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (203319) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [24, 231, 33, 194, 241, 207, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (640381) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [221, 22, 135, 194, 222, 219, 63], ⟨areaIndex (1, 3, 7), true, ((mkRat (461067) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [225, 231, 38, 194, 181, 219, 176], ⟨areaIndex (1, 3, 6), true, ((mkRat (48409) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [191, 65, 38, 187, 230, 25, 242], ⟨areaIndex (0, 3, 5), false, ((mkRat (10604) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [197, 242, 38, 187, 230, 25, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (275721) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [197, 242, 38, 187, 230, 25, 191], ⟨areaIndex (1, 2, 3), true, ((mkRat (62081) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 7), [204, 187, 19, 248, 129, 242, 198], ⟨areaIndex (1, 2, 7), true, ((mkRat (746567) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 5 6 7), [38, 249, 204, 25, 238, 242, 161], ⟨areaIndex (1, 2, 3), true, ((mkRat (626569) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [175, 65, 33, 188, 208, 221, 245], ⟨areaIndex (0, 2, 4), false, ((mkRat (118191) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [205, 245, 33, 188, 208, 221, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (42257) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 9), [208, 239, 231, 250, 207, 245, 48], ⟨areaIndex (2, 6, 9), true, ((mkRat (41771) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [252, 239, 231, 221, 243, 245, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (130057) 500000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 5 6), [38, 1, 247, 221, 230, 214, 246], ⟨areaIndex (1, 4, 6), true, ((mkRat (202393) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 214, 240, 2, 13, 25, 140], ⟨areaIndex (0, 2, 4), true, ((mkRat (116247) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 214, 240, 2, 13, 25, 251], ⟨areaIndex (1, 3, 5), true, ((mkRat (15171) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [204, 2, 19, 257, 129, 181, 198], ⟨areaIndex (1, 5, 7), true, ((mkRat (272987) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 2 4 6 9), [33, 216, 254, 25, 253, 214, 183], ⟨areaIndex (1, 5, 6), true, ((mkRat (4759) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 5), [256, 259, 17, 242, 224, 255, 196], ⟨areaIndex (2, 4, 5), true, ((mkRat (55631) 200000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 5 6), [38, 192, 247, 244, 230, 258, 193], ⟨areaIndex (0, 3, 5), true, ((mkRat (655697) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 5 6), [246, 193, 38, 192, 230, 258, 244], ⟨areaIndex (0, 5, 6), false, ((mkRat (149081) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [262, 69, 38, 256, 230, 260, 33], ⟨areaIndex (0, 3, 5), false, ((mkRat (609169) 1000000))⟩⟩]⟩, .interval 261 263⟩

def bittt_node_rmppppmpmmEndInput : Box := [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))]

def bittt_node_rmppppmpmmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmppppmpmmEndSignData1 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 0).take 8
def bittt_node_rmppppmpmmEndFacts1 : List SFact := bittt_node_rmppppmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts0
theorem bittt_node_rmppppmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts0 bittt_node_rmppppmpmmEndSignData1 = some bittt_node_rmppppmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rmppppmpmmEndSignData2 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 8).take 8
def bittt_node_rmppppmpmmEndFacts2 : List SFact := bittt_node_rmppppmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts1
theorem bittt_node_rmppppmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts1 bittt_node_rmppppmpmmEndSignData2 = some bittt_node_rmppppmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rmppppmpmmEndSignData3 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 16).take 8
def bittt_node_rmppppmpmmEndFacts3 : List SFact := bittt_node_rmppppmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts2
theorem bittt_node_rmppppmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts2 bittt_node_rmppppmpmmEndSignData3 = some bittt_node_rmppppmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rmppppmpmmEndSignData4 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 24).take 8
def bittt_node_rmppppmpmmEndFacts4 : List SFact := bittt_node_rmppppmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts3
theorem bittt_node_rmppppmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts3 bittt_node_rmppppmpmmEndSignData4 = some bittt_node_rmppppmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rmppppmpmmEndSignData5 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 32).take 8
def bittt_node_rmppppmpmmEndFacts5 : List SFact := bittt_node_rmppppmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts4
theorem bittt_node_rmppppmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts4 bittt_node_rmppppmpmmEndSignData5 = some bittt_node_rmppppmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rmppppmpmmEndSignData6 : List SignStep := (bittt_node_rmppppmpmmEnd.signs.drop 40).take 6
def bittt_node_rmppppmpmmEndFacts6 : List SFact := bittt_node_rmppppmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmmEndFacts5
theorem bittt_node_rmppppmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts5 bittt_node_rmppppmpmmEndSignData6 = some bittt_node_rmppppmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts0 bittt_node_rmppppmpmmEnd.signs = some bittt_node_rmppppmpmmEndFacts6 := by
  let chunks := bittt_node_rmppppmpmmEndSignData1 ++ (bittt_node_rmppppmpmmEndSignData2 ++ (bittt_node_rmppppmpmmEndSignData3 ++ (bittt_node_rmppppmpmmEndSignData4 ++ (bittt_node_rmppppmpmmEndSignData5 ++ (bittt_node_rmppppmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmppppmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts0 steps = some bittt_node_rmppppmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmppppmpmmEndSigns1_checked (replaySigns_compose bittt_node_rmppppmpmmEndSigns2_checked (replaySigns_compose bittt_node_rmppppmpmmEndSigns3_checked (replaySigns_compose bittt_node_rmppppmpmmEndSigns4_checked (replaySigns_compose bittt_node_rmppppmpmmEndSigns5_checked (bittt_node_rmppppmpmmEndSigns6_checked))))))

theorem bittt_node_rmppppmpmmEndSeeds0_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds1_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds2_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds3_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds4_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds5_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds6_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds7_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds8_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds9_checked :
    (listSlice bittt_node_rmppppmpmmEnd.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndSeeds_checked : bittt_node_rmppppmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmmEndSeeds0_checked, bittt_node_rmppppmpmmEndSeeds1_checked, bittt_node_rmppppmpmmEndSeeds2_checked, bittt_node_rmppppmpmmEndSeeds3_checked, bittt_node_rmppppmpmmEndSeeds4_checked, bittt_node_rmppppmpmmEndSeeds5_checked, bittt_node_rmppppmpmmEndSeeds6_checked, bittt_node_rmppppmpmmEndSeeds7_checked, bittt_node_rmppppmpmmEndSeeds8_checked, bittt_node_rmppppmpmmEndSeeds9_checked]

def bittt_node_rmppppmpmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (818857) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (177149066809) 250000000000))⟩,
    ⟨18, true, ((mkRat (567653781539) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (389751) 1000000))⟩,
    ⟨25, true, ((mkRat (193241274057) 1000000000000))⟩,
    ⟨26, true, ((mkRat (5864583297) 50000000000))⟩,
    ⟨27, true, ((mkRat (120788122161) 500000000000))⟩,
    ⟨29, true, ((mkRat (172444160697) 1000000000000))⟩,
    ⟨34, true, ((mkRat (227257573777) 250000000000))⟩,
    ⟨35, true, ((mkRat (452915286873) 1000000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (240337535281) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (27256822637) 50000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (9111722357) 31250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (244008234037) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (5678051791) 40000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (57220455857) 200000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (22330481789) 31250000000))⟩,
    ⟨13, false, ((mkRat (120659) 125000))⟩,
    ⟨14, false, ((mkRat (11495303589) 31250000000))⟩,
    ⟨16, false, ((mkRat (14045793531) 25000000000))⟩,
    ⟨17, false, ((mkRat (120659) 125000))⟩,
    ⟨18, false, ((mkRat (21000819609) 25000000000))⟩,
    ⟨19, false, ((mkRat (102157510917) 125000000000))⟩,
    ⟨24, false, ((mkRat (185071) 250000))⟩,
    ⟨34, false, ((mkRat (964205184433) 1000000000000))⟩,
    ⟨35, false, ((mkRat (140409260639) 200000000000))⟩,
    ⟨36, false, ((mkRat (94243322907) 200000000000))⟩,
    ⟨37, false, ((mkRat (183182267347) 250000000000))⟩,
    ⟨38, false, ((mkRat (913853373937) 1000000000000))⟩,
    ⟨46, false, ((mkRat (24768066979) 50000000000))⟩,
    ⟨47, false, ((mkRat (410732305827) 500000000000))⟩,
    ⟨48, false, ((mkRat (319782696951) 500000000000))⟩,
    ⟨49, false, ((mkRat (719219238779) 1000000000000))⟩,
    ⟨59, false, ((mkRat (280952956191) 500000000000))⟩,
    ⟨123, false, ((mkRat (682094903191) 1000000000000))⟩,
    ⟨127, false, ((mkRat (916550396743) 1000000000000))⟩,
    ⟨134, false, ((mkRat (27864960837) 62500000000))⟩,
    ⟨138, false, ((mkRat (39280583997) 50000000000))⟩,
    ⟨234, false, ((mkRat (158632005451) 250000000000))⟩,
    ⟨237, false, ((mkRat (56708614049) 125000000000))⟩,
    ⟨247, false, ((mkRat (34785533631) 50000000000))⟩,
    ⟨248, false, ((mkRat (145553) 250000))⟩,
    ⟨347, false, ((mkRat (127439591043) 250000000000))⟩,
    ⟨348, false, ((mkRat (127465274243) 250000000000))⟩,
    ⟨12, true, ((mkRat (379241) 1000000))⟩,
    ⟨56, false, ((mkRat (46979) 125000))⟩,
    ⟨37, true, ((mkRat (426337) 1000000))⟩,
    ⟨25, true, ((mkRat (194417) 1000000))⟩,
    ⟨36, true, ((mkRat (5053) 25000))⟩,
    ⟨69, true, ((mkRat (5859) 62500))⟩,
    ⟨135, true, ((mkRat (150939) 1000000))⟩,
    ⟨169, true, ((mkRat (5859) 62500))⟩,
    ⟨159, true, ((mkRat (26079) 200000))⟩,
    ⟨138, true, ((mkRat (41257) 100000))⟩,
    ⟨139, true, ((mkRat (69901) 500000))⟩,
    ⟨346, true, ((mkRat (50697) 250000))⟩,
    ⟨39, true, ((mkRat (73099) 250000))⟩,
    ⟨134, true, ((mkRat (63473) 250000))⟩,
    ⟨48, true, ((mkRat (364213) 1000000))⟩,
    ⟨147, true, ((mkRat (59919) 500000))⟩,
    ⟨234, true, ((mkRat (41277) 125000))⟩,
    ⟨178, true, ((mkRat (15389) 125000))⟩,
    ⟨245, true, ((mkRat (233351) 1000000))⟩,
    ⟨236, true, ((mkRat (145287) 1000000))⟩,
    ⟨489, true, ((mkRat (140013) 1000000))⟩,
    ⟨126, true, ((mkRat (80889) 500000))⟩,
    ⟨137, true, ((mkRat (175383) 500000))⟩,
    ⟨136, true, ((mkRat (94219) 500000))⟩,
    ⟨56, true, ((mkRat (186687) 1000000))⟩,
    ⟨123, true, ((mkRat (338817) 1000000))⟩,
    ⟨36, true, ((mkRat (14067) 62500))⟩,
    ⟨46, true, ((mkRat (262979) 1000000))⟩,
    ⟨123, true, ((mkRat (362113) 1000000))⟩,
    ⟨135, true, ((mkRat (83683) 500000))⟩,
    ⟨169, true, ((mkRat (170913) 1000000))⟩,
    ⟨16, true, ((mkRat (67837) 200000))⟩,
    ⟨234, true, ((mkRat (383073) 1000000))⟩,
    ⟨249, true, ((mkRat (282093) 1000000))⟩,
    ⟨56, true, ((mkRat (206277) 1000000))⟩,
    ⟨36, true, ((mkRat (529) 2000))⟩,
    ⟨247, true, ((mkRat (390511) 1000000))⟩,
    ⟨69, true, ((mkRat (102241) 1000000))⟩,
    ⟨167, true, ((mkRat (147793) 500000))⟩,
    ⟨179, true, ((mkRat (184723) 1000000))⟩,
    ⟨139, true, ((mkRat (16563) 100000))⟩,
    ⟨467, true, ((mkRat (118647) 500000))⟩,
    ⟨569, true, ((mkRat (13043) 100000))⟩,
    ⟨267, true, ((mkRat (172981) 1000000))⟩,
    ⟨169, true, ((mkRat (7553) 40000))⟩,
    ⟨689, true, ((mkRat (30577) 250000))⟩,
    ⟨479, true, ((mkRat (78983) 500000))⟩,
    ⟨189, true, ((mkRat (109641) 500000))⟩,
    ⟨12, true, ((mkRat (380417) 1000000))⟩,
    ⟨16, false, ((mkRat (256167) 500000))⟩,
    ⟨16, true, ((mkRat (392277) 1000000))⟩,
    ⟨17, true, ((mkRat (780863) 1000000))⟩,
    ⟨167, false, ((mkRat (95999) 200000))⟩,
    ⟨35, true, ((mkRat (563777) 1000000))⟩,
    ⟨37, true, ((mkRat (119599) 250000))⟩,
    ⟨47, true, ((mkRat (593273) 1000000))⟩,
    ⟨89, true, ((mkRat (317549) 1000000))⟩,
    ⟨123, true, ((mkRat (495503) 1000000))⟩,
    ⟨137, true, ((mkRat (443353) 1000000))⟩,
    ⟨138, true, ((mkRat (59739) 125000))⟩,
    ⟨347, true, ((mkRat (171983) 500000))⟩,
    ⟨348, true, ((mkRat (326013) 1000000))⟩,
    ⟨368, true, ((mkRat (77077) 250000))⟩,
    ⟨135, true, ((mkRat (8553) 50000))⟩,
    ⟨25, true, ((mkRat (115573) 500000))⟩,
    ⟨135, false, ((mkRat (61699) 200000))⟩,
    ⟨26, true, ((mkRat (71017) 500000))⟩,
    ⟨36, false, ((mkRat (384557) 1000000))⟩,
    ⟨69, false, ((mkRat (51691) 250000))⟩,
    ⟨167, true, ((mkRat (83153) 250000))⟩,
    ⟨168, true, ((mkRat (152517) 500000))⟩,
    ⟨169, true, ((mkRat (202791) 1000000))⟩,
    ⟨236, true, ((mkRat (15393) 100000))⟩,
    ⟨346, true, ((mkRat (247029) 1000000))⟩,
    ⟨467, true, ((mkRat (18959) 62500))⟩,
    ⟨468, true, ((mkRat (240639) 1000000))⟩,
    ⟨256, true, ((mkRat (24557) 200000))⟩,
    ⟨35, false, ((mkRat (342321) 500000))⟩,
    ⟨58, false, ((mkRat (518183) 1000000))⟩,
    ⟨59, false, ((mkRat (558091) 1000000))⟩,
    ⟨157, true, ((mkRat (5053) 25000))⟩,
    ⟨158, true, ((mkRat (39603) 250000))⟩,
    ⟨159, true, ((mkRat (162787) 1000000))⟩,
    ⟨345, true, ((mkRat (9249) 25000))⟩,
    ⟨457, true, ((mkRat (239087) 1000000))⟩,
    ⟨458, true, ((mkRat (16903) 100000))⟩,
    ⟨567, false, ((mkRat (144427) 500000))⟩,
    ⟨36, true, ((mkRat (68327) 250000))⟩,
    ⟨69, true, ((mkRat (52329) 500000))⟩,
    ⟨126, false, ((mkRat (4567) 20000))⟩,
    ⟨167, true, ((mkRat (44177) 125000))⟩,
    ⟨168, true, ((mkRat (62053) 200000))⟩,
    ⟨169, true, ((mkRat (117901) 500000))⟩,
    ⟨346, true, ((mkRat (271167) 1000000))⟩,
    ⟨467, true, ((mkRat (318797) 1000000))⟩,
    ⟨468, true, ((mkRat (6071) 25000))⟩,
    ⟨189, true, ((mkRat (112283) 500000))⟩,
    ⟨489, true, ((mkRat (156997) 1000000))⟩,
    ⟨146, true, ((mkRat (43031) 250000))⟩,
    ⟨149, true, ((mkRat (33567) 200000))⟩,
    ⟨46, false, ((mkRat (398819) 1000000))⟩,
    ⟨59, false, ((mkRat (139373) 250000))⟩,
    ⟨16, true, ((mkRat (80293) 200000))⟩,
    ⟨46, true, ((mkRat (299793) 1000000))⟩,
    ⟨56, true, ((mkRat (55259) 250000))⟩,
    ⟨367, false, ((mkRat (102769) 250000))⟩,
    ⟨156, true, ((mkRat (53793) 500000))⟩,
    ⟨346, false, ((mkRat (345959) 1000000))⟩,
    ⟨249, false, ((mkRat (254623) 500000))⟩,
    ⟨369, true, ((mkRat (105697) 1000000))⟩,
    ⟨189, true, ((mkRat (245721) 1000000))⟩,
    ⟨489, true, ((mkRat (89807) 500000))⟩,
    ⟨12, true, ((mkRat (208573) 500000))⟩,
    ⟨13, true, ((mkRat (863211) 1000000))⟩,
    ⟨16, false, ((mkRat (251763) 500000))⟩,
    ⟨16, true, ((mkRat (210811) 500000))⟩,
    ⟨56, false, ((mkRat (15147) 50000))⟩,
    ⟨17, true, ((mkRat (434019) 500000))⟩,
    ⟨167, false, ((mkRat (9013) 20000))⟩,
    ⟨19, true, ((mkRat (381041) 500000))⟩,
    ⟨169, false, ((mkRat (290981) 1000000))⟩,
    ⟨16, false, ((mkRat (476801) 1000000))⟩,
    ⟨35, true, ((mkRat (36709) 62500))⟩,
    ⟨36, false, ((mkRat (185303) 500000))⟩,
    ⟨38, true, ((mkRat (140589) 200000))⟩,
    ⟨47, true, ((mkRat (71159) 100000))⟩,
    ⟨138, true, ((mkRat (504351) 1000000))⟩,
    ⟨235, true, ((mkRat (73943) 200000))⟩,
    ⟨348, true, ((mkRat (182807) 500000))⟩,
    ⟨367, true, ((mkRat (291697) 1000000))⟩,
    ⟨24, true, ((mkRat (419721) 1000000))⟩,
    ⟨27, true, ((mkRat (72593) 250000))⟩,
    ⟨29, true, ((mkRat (199783) 1000000))⟩,
    ⟨26, true, ((mkRat (83511) 500000))⟩,
    ⟨36, true, ((mkRat (2337) 8000))⟩,
    ⟨134, true, ((mkRat (65769) 250000))⟩,
    ⟨135, true, ((mkRat (23153) 100000))⟩,
    ⟨167, true, ((mkRat (90777) 250000))⟩,
    ⟨136, false, ((mkRat (276929) 1000000))⟩,
    ⟨145, true, ((mkRat (48263) 500000))⟩,
    ⟨157, true, ((mkRat (266689) 1000000))⟩,
    ⟨159, true, ((mkRat (4359) 20000))⟩,
    ⟨345, true, ((mkRat (75623) 200000))⟩,
    ⟨346, true, ((mkRat (56963) 200000))⟩,
    ⟨39, true, ((mkRat (73507) 250000))⟩,
    ⟨357, true, ((mkRat (411273) 1000000))⟩,
    ⟨134, true, ((mkRat (72919) 250000))⟩,
    ⟨147, true, ((mkRat (72021) 500000))⟩,
    ⟨146, true, ((mkRat (86813) 500000))⟩,
    ⟨25, true, ((mkRat (144259) 500000))⟩,
    ⟨135, true, ((mkRat (47809) 200000))⟩,
    ⟨126, true, ((mkRat (17103) 100000))⟩,
    ⟨136, true, ((mkRat (233179) 1000000))⟩,
    ⟨56, true, ((mkRat (255081) 1000000))⟩,
    ⟨167, true, ((mkRat (97591) 250000))⟩,
    ⟨36, true, ((mkRat (80257) 250000))⟩,
    ⟨69, true, ((mkRat (135671) 1000000))⟩,
    ⟨236, true, ((mkRat (97069) 500000))⟩,
    ⟨267, true, ((mkRat (11261) 62500))⟩,
    ⟨236, true, ((mkRat (50983) 250000))⟩,
    ⟨136, true, ((mkRat (234327) 1000000))⟩,
    ⟨567, true, ((mkRat (244417) 1000000))⟩,
    ⟨137, true, ((mkRat (447353) 1000000))⟩,
    ⟨357, true, ((mkRat (415251) 1000000))⟩,
    ⟨139, true, ((mkRat (41789) 250000))⟩,
    ⟨234, true, ((mkRat (6711) 12500))⟩,
    ⟨146, true, ((mkRat (17919) 100000))⟩,
    ⟨126, true, ((mkRat (203319) 1000000))⟩,
    ⟨49, true, ((mkRat (640381) 1000000))⟩,
    ⟨137, true, ((mkRat (461067) 1000000))⟩,
    ⟨136, true, ((mkRat (48409) 200000))⟩,
    ⟨35, false, ((mkRat (10604) 15625))⟩,
    ⟨56, true, ((mkRat (275721) 1000000))⟩,
    ⟨123, true, ((mkRat (62081) 100000))⟩,
    ⟨127, true, ((mkRat (746567) 1000000))⟩,
    ⟨123, true, ((mkRat (626569) 1000000))⟩,
    ⟨24, false, ((mkRat (118191) 200000))⟩,
    ⟨46, true, ((mkRat (42257) 125000))⟩,
    ⟨269, true, ((mkRat (41771) 250000))⟩,
    ⟨469, true, ((mkRat (130057) 500000))⟩,
    ⟨146, true, ((mkRat (202393) 1000000))⟩,
    ⟨24, true, ((mkRat (116247) 250000))⟩,
    ⟨135, true, ((mkRat (15171) 62500))⟩,
    ⟨157, true, ((mkRat (272987) 1000000))⟩,
    ⟨156, true, ((mkRat (4759) 40000))⟩,
    ⟨245, true, ((mkRat (55631) 200000))⟩,
    ⟨35, true, ((mkRat (655697) 1000000))⟩,
    ⟨56, false, ((mkRat (149081) 500000))⟩,
    ⟨35, false, ((mkRat (609169) 1000000))⟩]
theorem bittt_node_rmppppmpmmEndRecords_eq : bittt_node_rmppppmpmmEndRecords = bittt_node_rmppppmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmpmmEndArea0_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea1_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea2_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea3_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea4_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea5_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea6_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea7_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea8_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea9_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea10_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea11_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea12_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea13_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea14_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea15_checked :
    bittt_node_rmppppmpmmEnd.area.checkSlice .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 bittt_node_rmppppmpmmEndRecords (180,9) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmmEndArea_checked :
    bittt_node_rmppppmpmmEnd.area.check .bittt bittt_node_rmppppmpmmEndInput bittt_node_rmppppmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 9)] bittt_node_rmppppmpmmEndRecords_eq (by decide +kernel) bittt_node_rmppppmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmmEndArea0_checked, bittt_node_rmppppmpmmEndArea1_checked, bittt_node_rmppppmpmmEndArea2_checked, bittt_node_rmppppmpmmEndArea3_checked, bittt_node_rmppppmpmmEndArea4_checked, bittt_node_rmppppmpmmEndArea5_checked, bittt_node_rmppppmpmmEndArea6_checked, bittt_node_rmppppmpmmEndArea7_checked, bittt_node_rmppppmpmmEndArea8_checked, bittt_node_rmppppmpmmEndArea9_checked, bittt_node_rmppppmpmmEndArea10_checked, bittt_node_rmppppmpmmEndArea11_checked, bittt_node_rmppppmpmmEndArea12_checked, bittt_node_rmppppmpmmEndArea13_checked, bittt_node_rmppppmpmmEndArea14_checked, bittt_node_rmppppmpmmEndArea15_checked]

theorem bittt_node_rmppppmpmmEnd_checked : bittt_node_rmppppmpmmEnd.check .bittt bittt_node_rmppppmpmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmppppmpmmEndSigns_checked bittt_node_rmppppmpmmEndArea_checked
  rw [← bittt_node_rmppppmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rmppppmpmm : Branch :=
  .area bittt_node_rmppppmpmmEnd

theorem bittt_node_rmppppmpmm_checked : bittt_node_rmppppmpmm.check .bittt [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmppppmpmmEnd.check .bittt bittt_node_rmppppmpmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmppppmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
