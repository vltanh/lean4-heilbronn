module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmppmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmppmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-173752382683) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-149701738189) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-1556076683) 8000000000)),
    .box (0, 4, 6) false ((mkRat (-1379018773) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-117592483827) 200000000000)),
    .box (0, 5, 8) true ((mkRat (17403297207) 200000000000)),
    .box (0, 6, 7) false ((mkRat (36593095749) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (-108053073739) 1000000000000)),
    .box (0, 7, 9) false ((mkRat (-747093711) 8000000000)),
    .box (0, 8, 9) false ((mkRat (-233785873633) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-177036310759) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (463618303) 8000000000)),
    .box (1, 5, 6) true ((mkRat (22605481401) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-93882152513) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-25297446721) 125000000000)),
    .box (1, 5, 9) true ((mkRat (437727269) 40000000000)),
    .box (1, 6, 8) true ((mkRat (38632399063) 500000000000)),
    .box (1, 7, 9) false ((mkRat (-2295179553) 10000000000)),
    .box (1, 8, 9) false ((mkRat (-139535205173) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-14171110953) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-111204667129) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-8260123941) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-60485907337) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-39754745607) 200000000000)),
    .box (2, 6, 8) false ((mkRat (-14241612547) 100000000000)),
    .box (2, 6, 9) false ((mkRat (-33133035737) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-18322056543) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-16294105329) 62500000000)),
    .box (3, 5, 9) false ((mkRat (-204452189) 50000000000)),
    .box (3, 6, 8) false ((mkRat (-89932983593) 500000000000)),
    .box (3, 6, 9) false ((mkRat (80404268187) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-10102383129) 40000000000)),
    .box (4, 5, 9) true ((mkRat (-93167017613) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-85201066041) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (46400947771) 500000000000)),
    .box (5, 6, 7) false ((mkRat (5226864771) 100000000000)),
    .box (5, 7, 9) false ((mkRat (-307475601) 100000000000)),
    .box (5, 8, 9) false ((mkRat (-57537718099) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (-36407554923) 500000000000)),
    .box (6, 8, 9) false ((mkRat (-4674444253) 50000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .capacity ⟨(0, 8, 9), [5], 6, ((0, 6, 8), false)⟩ false ((mkRat (157605084539) 250000000000))],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (20953330833) 125000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (186155966063) 200000000000))),
    (.floor (0, 3, 6) true, ((mkRat (173752382683) 500000000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (694949474427) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (149701738189) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (111707456713) 200000000000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (8736008353) 50000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (88137034397) 200000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 9) false, ((mkRat (7522383981) 62500000000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 8, 9) false, ((mkRat (139535205173) 500000000000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (6, 8, 9) false, ((mkRat (4674444253) 50000000000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (223663) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (223663) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (196807559927) 250000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (193223136689) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247255488891) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (792518545359) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (232082833207) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (16137242459) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (19680849323) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207034663407) 250000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (59348664213) 125000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (87677407569) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (513054876279) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (43376845503) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (138810447801) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (130393040481) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (586412386543) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (118303111701) 200000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (57971940321) 125000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [42, 19, 1], ⟨areaIndex (0, 3, 6), false, ((mkRat (317013) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [53, 19, 27], ⟨areaIndex (3, 5, 6), false, ((mkRat (63097) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [34, 21, 29], ⟨areaIndex (1, 3, 8), true, ((mkRat (46507) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [56, 30, 34], ⟨areaIndex (4, 8, 9), false, ((mkRat (508053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (4367) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 9⟩), [8, 2, 0, 15, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (499399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [66, 12, 2, 11, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (116879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 12, 7, 11, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (165261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [8, 12, 9, 11, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (122671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [17, 68, 18, 3, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (322541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 4, 19, 3, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (164621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [30, 5, 33, 3, 49], ⟨areaIndex (3, 4, 7), true, ((mkRat (93637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 6, 34, 3, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (374767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 6, 34, 3, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (2723) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [71, 69, 35, 3, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (247441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [71, 37, 65, 35, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (32729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 8, 36, 5, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (1049) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [30, 2, 26, 74, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (27399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 15, 33, 9, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (112149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 16, 34, 9, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (112149) 500000))⟩⟩,
    ⟨.relation (.six 0 3 4 5 6 8), [35, 6, 37, 3, 76, 68, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (281119) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [36, 68, 32, 69, 73, 11, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (105239) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [36, 14, 41, 75, 79, 13, 64], ⟨areaIndex (0, 6, 7), true, ((mkRat (8589) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [70, 13, 35, 6, 71, 82, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (2222) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [70, 13, 35, 6, 71, 82, 62], ⟨areaIndex (0, 4, 8), true, ((mkRat (443567) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [17, 14, 23, 74, 19, 9, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (172789) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [75, 20, 83, 17, 8, 19, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (103391) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [75, 78, 14, 17, 9, 19, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (7847) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 9), [11, 78, 15, 18, 12, 20, 42], ⟨areaIndex (5, 7, 9), true, ((mkRat (144209) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [82, 78, 16, 18, 12, 63, 42], ⟨areaIndex (5, 8, 9), true, ((mkRat (148243) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [35, 63, 37, 17, 81, 19, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (97681) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [3, 27, 69, 19, 68, 23, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (60787) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [72, 92, 8, 19, 5, 23, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (10493) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [73, 92, 85, 19, 6, 23, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (24899) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 92, 9, 19, 74, 23, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (54303) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [66, 34, 15, 63, 2, 32, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (129663) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 9), [95, 69, 14, 22, 2, 35, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (252567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [0, 38, 26, 10, 2, 35, 51], ⟨areaIndex (1, 5, 6), true, ((mkRat (12737) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [5, 37, 32, 10, 77, 84, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (13069) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 7 9), [96, 13, 15, 94, 2, 39, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (161217) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 41, 73, 15, 85, 33, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (250313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [19, 42, 97], ⟨areaIndex (0, 3, 6), false, ((mkRat (109817) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [93, 97, 83], ⟨areaIndex (0, 1, 7), true, ((mkRat (599851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [94, 97, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (544759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [95, 45, 97], ⟨areaIndex (0, 6, 9), false, ((mkRat (10293) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [84, 68, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (400469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [87, 75, 83], ⟨areaIndex (0, 4, 7), true, ((mkRat (591647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [91, 75, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (535803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 89], ⟨areaIndex (0, 7, 9), true, ((mkRat (330209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [82, 12, 90], ⟨areaIndex (0, 8, 9), true, ((mkRat (173241) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [84, 19, 98], ⟨areaIndex (1, 3, 5), true, ((mkRat (21069) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [33, 78, 96], ⟨areaIndex (1, 3, 7), true, ((mkRat (230961) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 78, 29], ⟨areaIndex (1, 3, 8), true, ((mkRat (240833) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [98, 93, 99], ⟨areaIndex (1, 5, 7), true, ((mkRat (104077) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [98, 95, 38], ⟨areaIndex (1, 5, 9), true, ((mkRat (151751) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [86, 84, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (407997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 33, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (436313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (205149) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 100], ⟨areaIndex (3, 6, 8), true, ((mkRat (347217) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 91, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (190681) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [35, 88, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (17147) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 7, 8, 6, 0) true)) ⟨areaIndex (0, 7, 9), areaIndex (0, 6, 9), areaIndex (6, 7, 9), (mkRat (1023) 1000)⟩, [109, 105], ⟨areaIndex (6, 7, 9), true, ((mkRat (197311) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [14, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (18689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [42, 111, 68, 67, 77, 28, 32], ⟨areaIndex (5, 7, 8), true, ((mkRat (121199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 19, 106, 97, 3, 17], ⟨areaIndex (3, 4, 6), true, ((mkRat (43741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 19, 106, 97, 107, 24, 117], ⟨areaIndex (4, 6, 7), true, ((mkRat (120877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 19, 106, 97, 9, 26, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (4193) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [44, 94, 13, 97, 11, 114, 124], ⟨areaIndex (5, 6, 7), true, ((mkRat (140241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 4, false⟩, [45, 115, 12, 67, 0, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (78421) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 3, 7, false⟩, [45, 115, 12, 67, 5, 112, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (186697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [46, 125, 75, 106, 77, 32, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (106239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [102, 84, 10, 68, 0, 17, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (106841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [47, 130, 11, 68, 6, 77], ⟨areaIndex (0, 5, 8), true, ((mkRat (116549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [47, 130, 11, 68, 13, 119, 131], ⟨areaIndex (5, 6, 8), true, ((mkRat (15699) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [47, 33, 109, 74, 0, 17, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (127049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 33, 109, 74, 104, 113, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (307953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 7, true⟩, [47, 33, 109, 74, 107, 117], ⟨areaIndex (4, 7, 9), true, ((mkRat (251221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [47, 33, 109, 74, 108, 118, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (138583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [47, 33, 109, 74, 13, 119, 131], ⟨areaIndex (6, 8, 9), true, ((mkRat (633) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 8, false⟩, [51, 121, 12, 69, 6, 118, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (75581) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 9, true⟩, [51, 121, 12, 69, 109, 137], ⟨areaIndex (5, 7, 9), true, ((mkRat (82477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [51, 121, 12, 69, 110, 138], ⟨areaIndex (5, 8, 9), true, ((mkRat (174607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 127, 14, 75, 77, 36, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (108157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [52, 141, 12, 11, 103, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (126717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [52, 141, 12, 11, 5, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (178607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [52, 141, 12, 11, 107, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (251827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 1, 3, false⟩, [52, 141, 12, 11, 42, 112, 78], ⟨areaIndex (1, 3, 5), false, ((mkRat (432223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [52, 141, 12, 11, 46, 117, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (497891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 4, 9, false⟩, [52, 141, 12, 11, 51, 137], ⟨areaIndex (4, 5, 9), false, ((mkRat (90901) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [147, 84, 98, 19, 25, 118, 120], ⟨areaIndex (4, 6, 8), true, ((mkRat (28731) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [148, 35, 84, 125, 3, 146], ⟨areaIndex (0, 4, 6), true, ((mkRat (16397) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [148, 35, 84, 125, 148], ⟨areaIndex (3, 5, 6), false, ((mkRat (229927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [148, 35, 84, 125, 55, 57], ⟨areaIndex (3, 6, 7), false, ((mkRat (50379) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [148, 35, 84, 125, 56, 58], ⟨areaIndex (3, 6, 8), false, ((mkRat (263293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, false⟩, [56, 138, 34, 30, 55, 36], ⟨areaIndex (4, 7, 9), false, ((mkRat (19823) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [154, 139, 34, 31, 47, 123, 77], ⟨areaIndex (0, 7, 9), false, ((mkRat (456539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [59, 134, 150, 35, 3, 145, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (419491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, true⟩, [59, 134, 150, 35, 116, 140], ⟨areaIndex (3, 5, 6), true, ((mkRat (73021) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 9, false⟩, [59, 134, 150, 35, 121, 142], ⟨areaIndex (5, 6, 9), true, ((mkRat (50133) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [149, 159, 127, 35, 0, 144, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (137589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [19, 157, 160], ⟨areaIndex (0, 1, 3), true, ((mkRat (787669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [93, 160, 123], ⟨areaIndex (0, 1, 7), true, ((mkRat (12691) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [94, 160, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (56737) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [126, 151, 123], ⟨areaIndex (0, 4, 7), true, ((mkRat (326809) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [150, 151, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (1463) 2500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [127, 151, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (44317) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [11, 12, 141], ⟨areaIndex (0, 7, 9), true, ((mkRat (175477) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [156, 11, 12], ⟨areaIndex (5, 7, 9), false, ((mkRat (270539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [133, 12, 142], ⟨areaIndex (0, 8, 9), true, ((mkRat (96039) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [34, 78, 136], ⟨areaIndex (1, 3, 8), true, ((mkRat (510549) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [125, 158, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (207003) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 33, 137], ⟨areaIndex (3, 4, 7), true, ((mkRat (437221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (231583) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 122], ⟨areaIndex (3, 6, 7), true, ((mkRat (383311) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (4857) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [35, 126, 128], ⟨areaIndex (4, 5, 7), true, ((mkRat (94999) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 150, 134], ⟨areaIndex (4, 5, 8), true, ((mkRat (11211) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [35, 127, 159], ⟨areaIndex (4, 5, 9), true, ((mkRat (180493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [162, 12, 2, 11, 156], ⟨areaIndex (0, 1, 5), true, ((mkRat (135317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 12, 74, 11, 156], ⟨areaIndex (0, 3, 5), true, ((mkRat (185747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [164, 12, 166, 11, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (69397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 157, 19, 3, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (178679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [172, 161, 17, 5, 46], ⟨areaIndex (1, 3, 7), true, ((mkRat (470809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 161, 17, 74, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (112549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [182, 181, 35, 3, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (68369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 9⟩), [176, 12, 178, 11, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (2299) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 9⟩), [176, 12, 178, 11, 129], ⟨areaIndex (5, 7, 9), true, ((mkRat (198279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [182, 128, 174, 35, 152], ⟨areaIndex (4, 6, 7), true, ((mkRat (264023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [36, 167, 164, 41, 155], ⟨areaIndex (0, 7, 8), true, ((mkRat (94259) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [143, 180, 32, 10, 175, 11, 153], ⟨areaIndex (0, 5, 8), true, ((mkRat (128773) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [173, 167, 34, 164, 30, 189, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (37991) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [171, 13, 35, 6, 182, 190, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (80117) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [35, 169, 127, 190, 178, 13, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (57731) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [35, 170, 134, 17, 177, 19, 147], ⟨areaIndex (4, 6, 8), true, ((mkRat (257111) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [3, 98, 186, 19, 180, 23, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (139431) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 195, 166, 19, 74, 23, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (113381) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [190, 30, 169, 171, 12, 173, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (216469) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [162, 34, 167, 170, 2, 32, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (65221) 200000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [161, 35, 19, 186, 157, 132, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (145411) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [143, 186, 189, 35, 13, 176, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (31373) 200000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 7), [19, 176, 174, 132, 183, 35, 148], ⟨areaIndex (1, 6, 7), true, ((mkRat (129459) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [19, 177, 175, 132, 170, 35, 148], ⟨areaIndex (1, 6, 8), true, ((mkRat (262507) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [161, 35, 17, 10, 0, 192, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (52781) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 7 9), [198, 13, 167, 202, 2, 143, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (110387) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [161, 41, 170, 167, 163, 33, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (328759) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 41, 173, 167, 165, 33, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (326969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [192, 180, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (438981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [178, 186, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (741361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [188, 185, 200], ⟨areaIndex (0, 4, 7), true, ((mkRat (173591) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [194, 185, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (623587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [12, 10, 193], ⟨areaIndex (0, 6, 9), true, ((mkRat (150731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 187], ⟨areaIndex (0, 7, 9), true, ((mkRat (384279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [190, 12, 197], ⟨areaIndex (0, 8, 9), true, ((mkRat (219121) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [192, 19, 203], ⟨areaIndex (1, 3, 5), true, ((mkRat (89699) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [33, 184, 205], ⟨areaIndex (1, 3, 7), true, ((mkRat (133577) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [203, 201, 128], ⟨areaIndex (1, 5, 7), true, ((mkRat (504721) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [203, 196, 193], ⟨areaIndex (1, 5, 9), true, ((mkRat (66881) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 33, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (512969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (61241) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 204], ⟨areaIndex (3, 6, 8), true, ((mkRat (203387) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 194, 134], ⟨areaIndex (4, 5, 8), true, ((mkRat (475703) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [35, 127, 193], ⟨areaIndex (4, 5, 9), true, ((mkRat (188091) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [211, 156], ⟨areaIndex (0, 6, 7), true, ((mkRat (166927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [42, 214, 180, 179, 189, 28, 32], ⟨areaIndex (5, 7, 8), true, ((mkRat (131307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 19, 207, 199, 3, 17], ⟨areaIndex (3, 4, 6), true, ((mkRat (36497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 19, 207, 199, 208, 135, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (11069) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [44, 202, 13, 199, 11, 216, 224], ⟨areaIndex (5, 6, 7), true, ((mkRat (15579) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 3, 7, false⟩, [45, 217, 12, 179, 5, 215, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (203067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [46, 225, 185, 207, 189, 32, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (3457) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [47, 228, 11, 180, 13, 220, 229], ⟨areaIndex (5, 6, 8), true, ((mkRat (133951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 8, true⟩, [47, 33, 212, 74, 48, 32], ⟨areaIndex (3, 8, 9), false, ((mkRat (98733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 7, true⟩, [47, 33, 212, 74, 209, 218], ⟨areaIndex (4, 7, 9), true, ((mkRat (330211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [47, 33, 212, 74, 210, 219, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (173863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [47, 33, 212, 74, 13, 220, 229], ⟨areaIndex (6, 8, 9), true, ((mkRat (62497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [51, 222, 12, 186, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (358957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 9, true⟩, [51, 222, 12, 186, 212, 232], ⟨areaIndex (5, 7, 9), true, ((mkRat (211641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [51, 222, 12, 186, 213, 233], ⟨areaIndex (5, 8, 9), true, ((mkRat (238121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [156, 236, 12, 11, 223, 211], ⟨areaIndex (0, 5, 6), true, ((mkRat (95413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 1, 3, false⟩, [156, 236, 12, 11, 42, 215, 184], ⟨areaIndex (1, 3, 5), false, ((mkRat (39839) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [156, 236, 12, 11, 46, 218, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (231321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [156, 236, 12, 11, 48, 32, 231], ⟨areaIndex (3, 5, 8), false, ((mkRat (285699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [239, 192, 203, 19, 25, 219, 221], ⟨areaIndex (4, 6, 8), true, ((mkRat (35939) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [240, 35, 192, 225, 180, 235], ⟨areaIndex (0, 5, 6), false, ((mkRat (53937) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [240, 35, 192, 225, 56, 241], ⟨areaIndex (3, 6, 8), false, ((mkRat (101231) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [244, 234, 34, 31, 47, 223, 189], ⟨areaIndex (0, 7, 9), false, ((mkRat (217989) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 9, false⟩, [59, 230, 242, 35, 222, 237], ⟨areaIndex (5, 6, 9), true, ((mkRat (61313) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [12, 238, 246], ⟨areaIndex (0, 6, 9), true, ((mkRat (311039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [245, 11, 12], ⟨areaIndex (5, 7, 9), false, ((mkRat (124989) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [35, 226, 246], ⟨areaIndex (4, 5, 9), true, ((mkRat (39273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [11, 247, 12, 223, 245], ⟨areaIndex (0, 5, 6), true, ((mkRat (25489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [249, 250, 35, 12, 235], ⟨areaIndex (5, 6, 9), true, ((mkRat (135643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 6, 7, 9⟩), [11, 251, 12, 227, 248], ⟨areaIndex (0, 5, 6), true, ((mkRat (54211) 500000))⟩⟩]⟩, .interval 252 243⟩

def bittt_node_rpmpmmppmmEndInput : Box := [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]

def bittt_node_rpmpmmppmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmppmmEndSignData1 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmppmmEndFacts1 : List SFact := bittt_node_rpmpmmppmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts0
theorem bittt_node_rpmpmmppmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts0 bittt_node_rpmpmmppmmEndSignData1 = some bittt_node_rpmpmmppmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmppmmEndSignData2 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmppmmEndFacts2 : List SFact := bittt_node_rpmpmmppmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts1
theorem bittt_node_rpmpmmppmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts1 bittt_node_rpmpmmppmmEndSignData2 = some bittt_node_rpmpmmppmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmppmmEndSignData3 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmppmmEndFacts3 : List SFact := bittt_node_rpmpmmppmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts2
theorem bittt_node_rpmpmmppmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts2 bittt_node_rpmpmmppmmEndSignData3 = some bittt_node_rpmpmmppmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmppmmEndSignData4 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmppmmEndFacts4 : List SFact := bittt_node_rpmpmmppmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts3
theorem bittt_node_rpmpmmppmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts3 bittt_node_rpmpmmppmmEndSignData4 = some bittt_node_rpmpmmppmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmppmmEndSignData5 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmppmmEndFacts5 : List SFact := bittt_node_rpmpmmppmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts4
theorem bittt_node_rpmpmmppmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts4 bittt_node_rpmpmmppmmEndSignData5 = some bittt_node_rpmpmmppmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmppmmEndSignData6 : List SignStep := (bittt_node_rpmpmmppmmEnd.signs.drop 40).take 6
def bittt_node_rpmpmmppmmEndFacts6 : List SFact := bittt_node_rpmpmmppmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmmEndFacts5
theorem bittt_node_rpmpmmppmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts5 bittt_node_rpmpmmppmmEndSignData6 = some bittt_node_rpmpmmppmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts0 bittt_node_rpmpmmppmmEnd.signs = some bittt_node_rpmpmmppmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmppmmEndSignData1 ++ (bittt_node_rpmpmmppmmEndSignData2 ++ (bittt_node_rpmpmmppmmEndSignData3 ++ (bittt_node_rpmpmmppmmEndSignData4 ++ (bittt_node_rpmpmmppmmEndSignData5 ++ (bittt_node_rpmpmmppmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmppmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts0 steps = some bittt_node_rpmpmmppmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmppmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmppmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmppmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmppmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmppmmEndSigns5_checked (bittt_node_rpmpmmppmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmppmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmppmmEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndSeeds_checked : bittt_node_rpmpmmppmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmmEndSeeds0_checked, bittt_node_rpmpmmppmmEndSeeds1_checked, bittt_node_rpmpmmppmmEndSeeds2_checked, bittt_node_rpmpmmppmmEndSeeds3_checked, bittt_node_rpmpmmppmmEndSeeds4_checked, bittt_node_rpmpmmppmmEndSeeds5_checked, bittt_node_rpmpmmppmmEndSeeds6_checked, bittt_node_rpmpmmppmmEndSeeds7_checked]

def bittt_node_rpmpmmppmmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (20953330833) 125000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (186155966063) 200000000000))⟩,
    ⟨36, true, ((mkRat (173752382683) 500000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (694949474427) 1000000000000))⟩,
    ⟨39, true, ((mkRat (149701738189) 1000000000000))⟩,
    ⟨47, true, ((mkRat (111707456713) 200000000000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (8736008353) 50000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (88137034397) 200000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (7522383981) 62500000000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (139535205173) 500000000000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (4674444253) 50000000000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (223663) 250000))⟩,
    ⟨17, false, ((mkRat (223663) 250000))⟩,
    ⟨18, false, ((mkRat (196807559927) 250000000000))⟩,
    ⟨19, false, ((mkRat (193223136689) 250000000000))⟩,
    ⟨34, false, ((mkRat (247255488891) 250000000000))⟩,
    ⟨37, false, ((mkRat (792518545359) 1000000000000))⟩,
    ⟨38, false, ((mkRat (232082833207) 250000000000))⟩,
    ⟨39, false, ((mkRat (16137242459) 40000000000))⟩,
    ⟨48, false, ((mkRat (19680849323) 25000000000))⟩,
    ⟨49, false, ((mkRat (207034663407) 250000000000))⟩,
    ⟨79, false, ((mkRat (59348664213) 125000000000))⟩,
    ⟨135, false, ((mkRat (87677407569) 200000000000))⟩,
    ⟨345, false, ((mkRat (513054876279) 1000000000000))⟩,
    ⟨347, false, ((mkRat (43376845503) 62500000000))⟩,
    ⟨348, false, ((mkRat (138810447801) 200000000000))⟩,
    ⟨357, false, ((mkRat (130393040481) 250000000000))⟩,
    ⟨358, false, ((mkRat (586412386543) 1000000000000))⟩,
    ⟨458, false, ((mkRat (118303111701) 200000000000))⟩,
    ⟨459, false, ((mkRat (57971940321) 125000000000))⟩,
    ⟨36, false, ((mkRat (317013) 500000))⟩,
    ⟨356, false, ((mkRat (63097) 250000))⟩,
    ⟨138, true, ((mkRat (46507) 100000))⟩,
    ⟨489, false, ((mkRat (508053) 1000000))⟩,
    ⟨368, true, ((mkRat (4367) 15625))⟩,
    ⟨17, true, ((mkRat (499399) 1000000))⟩,
    ⟨15, true, ((mkRat (116879) 500000))⟩,
    ⟨35, true, ((mkRat (165261) 1000000))⟩,
    ⟨45, true, ((mkRat (122671) 500000))⟩,
    ⟨345, true, ((mkRat (322541) 1000000))⟩,
    ⟨346, true, ((mkRat (164621) 1000000))⟩,
    ⟨347, true, ((mkRat (93637) 250000))⟩,
    ⟨348, true, ((mkRat (374767) 1000000))⟩,
    ⟨39, true, ((mkRat (2723) 12500))⟩,
    ⟨46, true, ((mkRat (247441) 1000000))⟩,
    ⟨468, true, ((mkRat (32729) 200000))⟩,
    ⟨78, true, ((mkRat (1049) 6250))⟩,
    ⟨139, true, ((mkRat (27399) 250000))⟩,
    ⟨479, true, ((mkRat (112149) 500000))⟩,
    ⟨489, true, ((mkRat (112149) 500000))⟩,
    ⟨458, true, ((mkRat (281119) 1000000))⟩,
    ⟨58, true, ((mkRat (105239) 1000000))⟩,
    ⟨67, true, ((mkRat (8589) 62500))⟩,
    ⟨356, true, ((mkRat (2222) 15625))⟩,
    ⟨48, true, ((mkRat (443567) 1000000))⟩,
    ⟨346, true, ((mkRat (172789) 1000000))⟩,
    ⟨467, true, ((mkRat (103391) 500000))⟩,
    ⟨469, true, ((mkRat (7847) 50000))⟩,
    ⟨579, true, ((mkRat (144209) 1000000))⟩,
    ⟨589, true, ((mkRat (148243) 1000000))⟩,
    ⟨468, true, ((mkRat (97681) 500000))⟩,
    ⟨16, true, ((mkRat (60787) 250000))⟩,
    ⟨167, true, ((mkRat (10493) 50000))⟩,
    ⟨168, true, ((mkRat (24899) 125000))⟩,
    ⟨169, true, ((mkRat (54303) 500000))⟩,
    ⟨179, true, ((mkRat (129663) 500000))⟩,
    ⟨16, true, ((mkRat (252567) 1000000))⟩,
    ⟨156, true, ((mkRat (12737) 125000))⟩,
    ⟨567, true, ((mkRat (13069) 125000))⟩,
    ⟨689, true, ((mkRat (161217) 1000000))⟩,
    ⟨479, true, ((mkRat (250313) 1000000))⟩,
    ⟨36, false, ((mkRat (109817) 200000))⟩,
    ⟨17, true, ((mkRat (599851) 1000000))⟩,
    ⟨18, true, ((mkRat (544759) 1000000))⟩,
    ⟨69, false, ((mkRat (10293) 25000))⟩,
    ⟨36, true, ((mkRat (400469) 1000000))⟩,
    ⟨47, true, ((mkRat (591647) 1000000))⟩,
    ⟨48, true, ((mkRat (535803) 1000000))⟩,
    ⟨79, true, ((mkRat (330209) 1000000))⟩,
    ⟨89, true, ((mkRat (173241) 500000))⟩,
    ⟨135, true, ((mkRat (21069) 62500))⟩,
    ⟨137, true, ((mkRat (230961) 500000))⟩,
    ⟨138, true, ((mkRat (240833) 500000))⟩,
    ⟨157, true, ((mkRat (104077) 250000))⟩,
    ⟨159, true, ((mkRat (151751) 500000))⟩,
    ⟨345, true, ((mkRat (407997) 1000000))⟩,
    ⟨347, true, ((mkRat (436313) 1000000))⟩,
    ⟨348, true, ((mkRat (205149) 500000))⟩,
    ⟨368, true, ((mkRat (347217) 1000000))⟩,
    ⟨458, true, ((mkRat (190681) 500000))⟩,
    ⟨459, true, ((mkRat (17147) 50000))⟩,
    ⟨679, true, ((mkRat (197311) 1000000))⟩,
    ⟨67, true, ((mkRat (18689) 125000))⟩,
    ⟨578, true, ((mkRat (121199) 1000000))⟩,
    ⟨346, true, ((mkRat (43741) 250000))⟩,
    ⟨467, true, ((mkRat (120877) 500000))⟩,
    ⟨469, true, ((mkRat (4193) 25000))⟩,
    ⟨567, true, ((mkRat (140241) 1000000))⟩,
    ⟨45, false, ((mkRat (78421) 200000))⟩,
    ⟨357, true, ((mkRat (186697) 500000))⟩,
    ⟨678, true, ((mkRat (106239) 1000000))⟩,
    ⟨145, true, ((mkRat (106841) 1000000))⟩,
    ⟨58, true, ((mkRat (116549) 1000000))⟩,
    ⟨568, true, ((mkRat (15699) 125000))⟩,
    ⟨149, true, ((mkRat (127049) 1000000))⟩,
    ⟨189, true, ((mkRat (307953) 1000000))⟩,
    ⟨479, true, ((mkRat (251221) 1000000))⟩,
    ⟨489, true, ((mkRat (138583) 500000))⟩,
    ⟨689, true, ((mkRat (633) 3125))⟩,
    ⟨358, true, ((mkRat (75581) 200000))⟩,
    ⟨579, true, ((mkRat (82477) 500000))⟩,
    ⟨589, true, ((mkRat (174607) 1000000))⟩,
    ⟨678, true, ((mkRat (108157) 1000000))⟩,
    ⟨15, true, ((mkRat (126717) 500000))⟩,
    ⟨35, true, ((mkRat (178607) 1000000))⟩,
    ⟨45, true, ((mkRat (251827) 1000000))⟩,
    ⟨135, false, ((mkRat (432223) 1000000))⟩,
    ⟨345, false, ((mkRat (497891) 1000000))⟩,
    ⟨459, false, ((mkRat (90901) 200000))⟩,
    ⟨468, true, ((mkRat (28731) 125000))⟩,
    ⟨46, true, ((mkRat (16397) 62500))⟩,
    ⟨356, false, ((mkRat (229927) 1000000))⟩,
    ⟨367, false, ((mkRat (50379) 100000))⟩,
    ⟨368, false, ((mkRat (263293) 500000))⟩,
    ⟨479, false, ((mkRat (19823) 40000))⟩,
    ⟨79, false, ((mkRat (456539) 1000000))⟩,
    ⟨36, true, ((mkRat (419491) 1000000))⟩,
    ⟨356, true, ((mkRat (73021) 500000))⟩,
    ⟨569, true, ((mkRat (50133) 500000))⟩,
    ⟨16, true, ((mkRat (137589) 500000))⟩,
    ⟨13, true, ((mkRat (787669) 1000000))⟩,
    ⟨17, true, ((mkRat (12691) 20000))⟩,
    ⟨18, true, ((mkRat (56737) 100000))⟩,
    ⟨47, true, ((mkRat (326809) 500000))⟩,
    ⟨48, true, ((mkRat (1463) 2500))⟩,
    ⟨49, true, ((mkRat (44317) 62500))⟩,
    ⟨79, true, ((mkRat (175477) 500000))⟩,
    ⟨579, false, ((mkRat (270539) 1000000))⟩,
    ⟨89, true, ((mkRat (96039) 250000))⟩,
    ⟨138, true, ((mkRat (510549) 1000000))⟩,
    ⟨345, true, ((mkRat (207003) 500000))⟩,
    ⟨347, true, ((mkRat (437221) 1000000))⟩,
    ⟨348, true, ((mkRat (231583) 500000))⟩,
    ⟨367, true, ((mkRat (383311) 1000000))⟩,
    ⟨368, true, ((mkRat (4857) 12500))⟩,
    ⟨457, true, ((mkRat (94999) 200000))⟩,
    ⟨458, true, ((mkRat (11211) 25000))⟩,
    ⟨459, true, ((mkRat (180493) 500000))⟩,
    ⟨15, true, ((mkRat (135317) 500000))⟩,
    ⟨35, true, ((mkRat (185747) 1000000))⟩,
    ⟨45, true, ((mkRat (69397) 250000))⟩,
    ⟨346, true, ((mkRat (178679) 1000000))⟩,
    ⟨137, true, ((mkRat (470809) 1000000))⟩,
    ⟨139, true, ((mkRat (112549) 1000000))⟩,
    ⟨46, true, ((mkRat (68369) 250000))⟩,
    ⟨45, true, ((mkRat (2299) 8000))⟩,
    ⟨579, true, ((mkRat (198279) 1000000))⟩,
    ⟨467, true, ((mkRat (264023) 1000000))⟩,
    ⟨78, true, ((mkRat (94259) 500000))⟩,
    ⟨58, true, ((mkRat (128773) 1000000))⟩,
    ⟨489, true, ((mkRat (37991) 125000))⟩,
    ⟨356, true, ((mkRat (80117) 500000))⟩,
    ⟨569, true, ((mkRat (57731) 500000))⟩,
    ⟨468, true, ((mkRat (257111) 1000000))⟩,
    ⟨16, true, ((mkRat (139431) 500000))⟩,
    ⟨169, true, ((mkRat (113381) 1000000))⟩,
    ⟨589, true, ((mkRat (216469) 1000000))⟩,
    ⟨179, true, ((mkRat (65221) 200000))⟩,
    ⟨16, true, ((mkRat (145411) 500000))⟩,
    ⟨67, true, ((mkRat (31373) 200000))⟩,
    ⟨167, true, ((mkRat (129459) 500000))⟩,
    ⟨168, true, ((mkRat (262507) 1000000))⟩,
    ⟨156, true, ((mkRat (52781) 500000))⟩,
    ⟨689, true, ((mkRat (110387) 500000))⟩,
    ⟨179, true, ((mkRat (328759) 1000000))⟩,
    ⟨479, true, ((mkRat (326969) 1000000))⟩,
    ⟨36, true, ((mkRat (438981) 1000000))⟩,
    ⟨49, true, ((mkRat (741361) 1000000))⟩,
    ⟨47, true, ((mkRat (173591) 250000))⟩,
    ⟨48, true, ((mkRat (623587) 1000000))⟩,
    ⟨69, true, ((mkRat (150731) 500000))⟩,
    ⟨79, true, ((mkRat (384279) 1000000))⟩,
    ⟨89, true, ((mkRat (219121) 500000))⟩,
    ⟨135, true, ((mkRat (89699) 250000))⟩,
    ⟨137, true, ((mkRat (133577) 250000))⟩,
    ⟨157, true, ((mkRat (504721) 1000000))⟩,
    ⟨159, true, ((mkRat (66881) 200000))⟩,
    ⟨347, true, ((mkRat (512969) 1000000))⟩,
    ⟨348, true, ((mkRat (61241) 125000))⟩,
    ⟨368, true, ((mkRat (203387) 500000))⟩,
    ⟨458, true, ((mkRat (475703) 1000000))⟩,
    ⟨459, true, ((mkRat (188091) 500000))⟩,
    ⟨67, true, ((mkRat (166927) 1000000))⟩,
    ⟨578, true, ((mkRat (131307) 1000000))⟩,
    ⟨346, true, ((mkRat (36497) 200000))⟩,
    ⟨469, true, ((mkRat (11069) 62500))⟩,
    ⟨567, true, ((mkRat (15579) 100000))⟩,
    ⟨357, true, ((mkRat (203067) 500000))⟩,
    ⟨678, true, ((mkRat (3457) 31250))⟩,
    ⟨568, true, ((mkRat (133951) 1000000))⟩,
    ⟨389, false, ((mkRat (98733) 500000))⟩,
    ⟨479, true, ((mkRat (330211) 1000000))⟩,
    ⟨489, true, ((mkRat (173863) 500000))⟩,
    ⟨689, true, ((mkRat (62497) 250000))⟩,
    ⟨45, false, ((mkRat (358957) 1000000))⟩,
    ⟨579, true, ((mkRat (211641) 1000000))⟩,
    ⟨589, true, ((mkRat (238121) 1000000))⟩,
    ⟨56, true, ((mkRat (95413) 1000000))⟩,
    ⟨135, false, ((mkRat (39839) 100000))⟩,
    ⟨345, false, ((mkRat (231321) 500000))⟩,
    ⟨358, false, ((mkRat (285699) 500000))⟩,
    ⟨468, true, ((mkRat (35939) 125000))⟩,
    ⟨56, false, ((mkRat (53937) 500000))⟩,
    ⟨368, false, ((mkRat (101231) 200000))⟩,
    ⟨79, false, ((mkRat (217989) 500000))⟩,
    ⟨569, true, ((mkRat (61313) 500000))⟩,
    ⟨69, true, ((mkRat (311039) 1000000))⟩,
    ⟨579, false, ((mkRat (124989) 500000))⟩,
    ⟨459, true, ((mkRat (39273) 100000))⟩,
    ⟨56, true, ((mkRat (25489) 250000))⟩,
    ⟨569, true, ((mkRat (135643) 1000000))⟩,
    ⟨56, true, ((mkRat (54211) 500000))⟩]
theorem bittt_node_rpmpmmppmmEndRecords_eq : bittt_node_rpmpmmppmmEndRecords = bittt_node_rpmpmmppmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmppmmEndArea0_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea1_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea2_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea3_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea4_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea5_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea6_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea7_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea8_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea9_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea10_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea11_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea12_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea13_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea14_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea15_checked :
    bittt_node_rpmpmmppmmEnd.area.checkSlice .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 bittt_node_rpmpmmppmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmmEndArea_checked :
    bittt_node_rpmpmmppmmEnd.area.check .bittt bittt_node_rpmpmmppmmEndInput bittt_node_rpmpmmppmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmppmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12)] bittt_node_rpmpmmppmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmppmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmmEndArea0_checked, bittt_node_rpmpmmppmmEndArea1_checked, bittt_node_rpmpmmppmmEndArea2_checked, bittt_node_rpmpmmppmmEndArea3_checked, bittt_node_rpmpmmppmmEndArea4_checked, bittt_node_rpmpmmppmmEndArea5_checked, bittt_node_rpmpmmppmmEndArea6_checked, bittt_node_rpmpmmppmmEndArea7_checked, bittt_node_rpmpmmppmmEndArea8_checked, bittt_node_rpmpmmppmmEndArea9_checked, bittt_node_rpmpmmppmmEndArea10_checked, bittt_node_rpmpmmppmmEndArea11_checked, bittt_node_rpmpmmppmmEndArea12_checked, bittt_node_rpmpmmppmmEndArea13_checked, bittt_node_rpmpmmppmmEndArea14_checked, bittt_node_rpmpmmppmmEndArea15_checked]

theorem bittt_node_rpmpmmppmmEnd_checked : bittt_node_rpmpmmppmmEnd.check .bittt bittt_node_rpmpmmppmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmppmmEndSigns_checked bittt_node_rpmpmmppmmEndArea_checked
  rw [← bittt_node_rpmpmmppmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmppmm : Branch :=
  .area bittt_node_rpmpmmppmmEnd

theorem bittt_node_rpmpmmppmm_checked : bittt_node_rpmpmmppmm.check .bittt [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmppmmEnd.check .bittt bittt_node_rpmpmmppmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
