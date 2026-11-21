module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmppmpStage0 : Stage :=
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
    .capacity ⟨(0, 8, 9), [5], 6, ((0, 6, 8), false)⟩ false ((mkRat (157605084539) 250000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (288149) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (94062495113) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (238679291531) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (288149) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (68561884911) 500000000000))),
    (.floor (0, 2, 8) true, ((mkRat (25751011683) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (186155966063) 200000000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (694949474427) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (149701738189) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (111707456713) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (370643) 1000000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (164783278569) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (148881689767) 250000000000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (6, 8, 9) false, ((mkRat (4674444253) 50000000000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (195640039067) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (223663) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (197541656433) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (874709) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (769907490583) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247255488891) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (792518545359) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (232082833207) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (16137242459) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (45947788561) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (19680849323) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207034663407) 250000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (59348664213) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (193587) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (837672517411) 1000000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (114967706793) 200000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (155241) 200000))),
    (.cap (3, 4, 5) true .box, ((mkRat (513054876279) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (43376845503) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (138810447801) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (586412386543) 1000000000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (207835292081) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (118303111701) 200000000000)))], #[⟨.relation (.fan (3, 4, 8) 9), [67, 33, 38], ⟨areaIndex (4, 8, 9), false, ((mkRat (508053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (4367) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 11, 16, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (165261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 17, 14, 16, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (122671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [36, 0, 27, 9, 55], ⟨areaIndex (1, 3, 7), true, ((mkRat (72069) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (59001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 10, 38, 8, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (374767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 10, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (2723) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 8, 9⟩), [33, 27, 38, 25, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (130377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 74, 39, 8, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (26649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [77, 39, 32, 40, 65], ⟨areaIndex (4, 6, 8), true, ((mkRat (59253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 12, 43, 9, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (1049) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [36, 28, 43, 27, 67], ⟨areaIndex (1, 7, 8), true, ((mkRat (52727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [33, 21, 38, 14, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (112149) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 9), [22, 14, 30, 1, 79, 5, 53], ⟨areaIndex (1, 2, 9), true, ((mkRat (200343) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 2, 83, 73, 27, 16, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (2569) 20000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [27, 17, 38, 2, 79, 86, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (171847) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [31, 18, 39, 10, 32, 86, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (16279) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 9), [16, 85, 20, 23, 17, 24, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (63869) 500000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 6 9), [80, 30, 42, 4, 19, 76, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (22779) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 7 9), [37, 18, 20, 72, 78, 45, 54], ⟨areaIndex (6, 8, 9), true, ((mkRat (134867) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 77, 20, 13, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (3797) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [88, 87, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (395079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [81, 80, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (212349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 89], ⟨areaIndex (0, 7, 9), true, ((mkRat (156869) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 37, 92], ⟨areaIndex (3, 4, 7), true, ((mkRat (26813) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (205149) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 34, 89], ⟨areaIndex (3, 5, 7), true, ((mkRat (156869) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (320867) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 81, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (152253) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [19, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (18689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 6, 2, 8, 25, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (65221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 6, 2, 93, 26, 90], ⟨areaIndex (3, 5, 6), true, ((mkRat (66961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 6, 2, 78, 79, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (22877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [53, 32, 80, 93, 82, 36, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (100037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 98, 16, 87, 18, 99, 105], ⟨areaIndex (5, 6, 8), true, ((mkRat (24253) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 37, 95, 78, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (385781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 37, 95, 78, 94, 97, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (128767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 37, 95, 78, 18, 99, 105], ⟨areaIndex (6, 8, 9), true, ((mkRat (185141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 9, true⟩, [59, 41, 17, 74, 95, 92], ⟨areaIndex (5, 7, 9), true, ((mkRat (33247) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 19, 80, 4, 76, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (70589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 19, 80, 82, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (25351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [60, 110, 17, 16, 9, 78], ⟨areaIndex (0, 3, 5), true, ((mkRat (178607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [60, 110, 17, 16, 53, 96, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (499321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [114, 39, 103, 32, 8, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (13691) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [114, 39, 103, 32, 67, 68], ⟨areaIndex (3, 6, 8), false, ((mkRat (108947) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [114, 39, 103, 32, 97, 100], ⟨areaIndex (4, 6, 8), true, ((mkRat (66567) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [67, 108, 38, 33, 4, 5, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (53577) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, false⟩, [67, 108, 38, 33, 66, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (19823) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [116, 109, 38, 35, 54, 101, 82], ⟨areaIndex (0, 7, 9), false, ((mkRat (467733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [116, 109, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (3359) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 106, 117, 39, 8, 113, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (103497) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [117, 115, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (44519) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 17, 110], ⟨areaIndex (0, 7, 9), true, ((mkRat (79747) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 108], ⟨areaIndex (3, 4, 8), true, ((mkRat (221767) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 109], ⟨areaIndex (3, 6, 8), true, ((mkRat (371141) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 117, 106], ⟨areaIndex (4, 5, 8), true, ((mkRat (347399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 78, 16, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (90651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 17, 14, 16, 120], ⟨areaIndex (0, 4, 5), true, ((mkRat (249043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (123401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 129, 39, 8, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (43949) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [125, 39, 32, 127, 114], ⟨areaIndex (4, 6, 8), true, ((mkRat (147313) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 2, 83, 128, 27, 16, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (65317) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [125, 124, 38, 12, 33, 82, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (3297) 12500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [112, 0, 82, 26, 18, 75, 62], ⟨areaIndex (0, 6, 7), true, ((mkRat (152407) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [82, 121, 47, 0, 124, 27, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (15369) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 124, 102, 17, 96, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (154263) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [133, 33, 136, 102, 17, 125, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (90339) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 7 9), [37, 18, 124, 126, 78, 112, 54], ⟨areaIndex (6, 8, 9), true, ((mkRat (18817) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 125, 124, 123, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (36281) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [96, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (567269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 78, 136], ⟨areaIndex (0, 3, 8), true, ((mkRat (139013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [132, 131, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (230029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 137], ⟨areaIndex (0, 7, 9), true, ((mkRat (340263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [133, 17, 138], ⟨areaIndex (0, 8, 9), true, ((mkRat (50539) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 37, 140], ⟨areaIndex (3, 4, 7), true, ((mkRat (59531) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (2811) 6250))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 104, 137], ⟨areaIndex (3, 5, 7), true, ((mkRat (22603) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (37417) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 132, 106], ⟨areaIndex (4, 5, 8), true, ((mkRat (180789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 6, 2, 8, 25, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (10429) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 6, 2, 122, 26, 111], ⟨areaIndex (3, 5, 6), true, ((mkRat (17841) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 6, 2, 78, 121, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (115083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 148, 16, 128, 18, 149, 112], ⟨areaIndex (5, 6, 8), true, ((mkRat (127917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 37, 144, 78, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (44907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 37, 144, 78, 143, 147, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (144623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 37, 144, 78, 18, 149, 112], ⟨areaIndex (6, 8, 9), true, ((mkRat (54007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 41, 17, 129, 4, 130, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (110271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 19, 131, 4, 130, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (28963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [120, 137, 17, 16, 141, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (250779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [120, 137, 17, 16, 53, 146, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (482541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [120, 137, 17, 16, 55, 36, 69], ⟨areaIndex (3, 5, 8), false, ((mkRat (291001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [161, 39, 152, 32, 8, 160], ⟨areaIndex (0, 4, 6), true, ((mkRat (227721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [161, 39, 152, 32, 161], ⟨areaIndex (3, 5, 6), false, ((mkRat (296541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [161, 39, 152, 32, 67, 162], ⟨areaIndex (3, 6, 8), false, ((mkRat (538693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [161, 39, 152, 32, 147, 150], ⟨areaIndex (4, 6, 8), true, ((mkRat (9773) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 156, 38, 33, 8, 142], ⟨areaIndex (0, 3, 9), true, ((mkRat (3404) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [165, 157, 38, 35, 54, 135, 82], ⟨areaIndex (0, 7, 9), false, ((mkRat (463591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [165, 157, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (135867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 154, 166, 39, 8, 128, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (212077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 167, 145], ⟨areaIndex (0, 3, 8), true, ((mkRat (22349) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [166, 163, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (477089) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (237623) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 157], ⟨areaIndex (3, 6, 8), true, ((mkRat (100507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 167, 16, 168], ⟨areaIndex (0, 3, 5), true, ((mkRat (7317) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [141, 17, 14, 16, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (12651) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 155], ⟨areaIndex (2, 3, 4), true, ((mkRat (4141) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 171, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (220549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 155, 33, 171, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (196429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 176, 39, 8, 161], ⟨areaIndex (0, 4, 6), true, ((mkRat (228153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 154, 174, 39, 164], ⟨areaIndex (4, 6, 8), true, ((mkRat (166199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 144, 141, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (42577) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 2, 83, 175, 27, 16, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (26171) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [173, 144, 38, 141, 33, 182, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (72649) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [39, 145, 42, 183, 41, 18, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (96181) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 6, 8, 23, 1, 158, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (7549) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [146, 6, 141, 158, 9, 186, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (11761) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 144, 151, 17, 146, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (168343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [183, 33, 145, 151, 17, 173, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (193421) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 173, 144, 172, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (9851) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [187, 6, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (465343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (614509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 178, 145], ⟨areaIndex (0, 3, 8), true, ((mkRat (717861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [181, 180, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (60919) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 15, 185], ⟨areaIndex (0, 6, 9), true, ((mkRat (282181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 188], ⟨areaIndex (0, 7, 9), true, ((mkRat (354343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [183, 17, 189], ⟨areaIndex (0, 8, 9), true, ((mkRat (104319) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 37, 190], ⟨areaIndex (3, 4, 7), true, ((mkRat (31327) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (119149) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 153, 188], ⟨areaIndex (3, 5, 7), true, ((mkRat (188213) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 181, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (96779) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 42, 185], ⟨areaIndex (4, 5, 9), true, ((mkRat (282181) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [195, 168], ⟨areaIndex (0, 6, 7), true, ((mkRat (30861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 6, 2, 8, 25, 177], ⟨areaIndex (3, 4, 5), true, ((mkRat (346591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 6, 2, 170, 26, 159], ⟨areaIndex (3, 5, 6), true, ((mkRat (14481) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 6, 2, 178, 169, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (115669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 200, 16, 175, 18, 174, 112], ⟨areaIndex (5, 6, 8), true, ((mkRat (131203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 37, 196, 178, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (43147) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 37, 196, 178, 194, 199, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (62157) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 37, 196, 178, 18, 174, 112], ⟨areaIndex (6, 8, 9), true, ((mkRat (58377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 202, 17, 176, 4, 177, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (56159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 195, 180, 4, 177, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (30323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 195, 180, 182, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (101681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [168, 188, 17, 16, 9, 178], ⟨areaIndex (0, 3, 5), true, ((mkRat (36693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [168, 188, 17, 16, 192, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (262497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [168, 188, 17, 16, 53, 198, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (118251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [168, 188, 17, 16, 55, 36, 179], ⟨areaIndex (3, 5, 8), false, ((mkRat (576619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [216, 39, 205, 32, 8, 215], ⟨areaIndex (0, 4, 6), true, ((mkRat (29327) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [216, 39, 205, 32, 216], ⟨areaIndex (3, 5, 6), false, ((mkRat (71751) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [216, 39, 205, 32, 67, 217], ⟨areaIndex (3, 6, 8), false, ((mkRat (267251) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [216, 39, 205, 32, 199, 201], ⟨areaIndex (4, 6, 8), true, ((mkRat (169819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 209, 38, 33, 8, 193], ⟨areaIndex (0, 3, 9), true, ((mkRat (22091) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [220, 210, 38, 35, 54, 203, 182], ⟨areaIndex (0, 7, 9), false, ((mkRat (115063) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [220, 210, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (136933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 207, 221, 39, 8, 214, 193], ⟨areaIndex (0, 3, 6), true, ((mkRat (86649) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 222, 197], ⟨areaIndex (0, 3, 8), true, ((mkRat (365593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [221, 218, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (99487) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (99357) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 210], ⟨areaIndex (3, 6, 8), true, ((mkRat (104877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [191, 17, 118, 16, 223], ⟨areaIndex (0, 2, 5), true, ((mkRat (34333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 222, 16, 223], ⟨areaIndex (0, 3, 5), true, ((mkRat (184869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [192, 17, 14, 16, 223], ⟨areaIndex (0, 4, 5), true, ((mkRat (264401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [30, 0, 224, 4, 208], ⟨areaIndex (1, 2, 3), true, ((mkRat (48041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 208], ⟨areaIndex (2, 3, 4), true, ((mkRat (137917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 226, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (27837) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 208, 33, 226, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (18433) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 232, 39, 8, 216], ⟨areaIndex (0, 4, 6), true, ((mkRat (234991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 207, 229, 39, 219], ⟨areaIndex (4, 6, 8), true, ((mkRat (3569) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 196, 192, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (36363) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 2, 83, 231, 27, 16, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (1639) 12500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [198, 18, 43, 225, 36, 237, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (156703) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [233, 16, 211, 3, 23, 9, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (88341) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [228, 196, 38, 192, 33, 239, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (78891) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [205, 196, 35, 16, 206, 241, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (9853) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [239, 224, 47, 0, 196, 27, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (418941) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 230, 8, 23, 1, 211, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (75629) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [198, 230, 192, 211, 9, 246, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (61381) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 196, 204, 17, 198, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (45013) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [240, 33, 245, 204, 17, 228, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (6433) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 39, 25, 15, 1, 205, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (47021) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 228, 196, 227, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (3327) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [247, 230, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (29741) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [198, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (639493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 235, 245], ⟨areaIndex (0, 3, 8), true, ((mkRat (734637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [238, 237, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (506441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 15, 244], ⟨areaIndex (0, 6, 9), true, ((mkRat (28453) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 248], ⟨areaIndex (0, 7, 9), true, ((mkRat (91513) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [240, 17, 249], ⟨areaIndex (0, 8, 9), true, ((mkRat (53747) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [250, 29, 207], ⟨areaIndex (1, 5, 8), true, ((mkRat (63649) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 37, 251], ⟨areaIndex (3, 4, 7), true, ((mkRat (5187) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 243], ⟨areaIndex (3, 4, 8), true, ((mkRat (125391) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 206, 248], ⟨areaIndex (3, 5, 7), true, ((mkRat (388721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 206, 249], ⟨areaIndex (3, 5, 8), true, ((mkRat (16581) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 238, 207], ⟨areaIndex (4, 5, 8), true, ((mkRat (402653) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 42, 244], ⟨areaIndex (4, 5, 9), true, ((mkRat (28453) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 230, 2, 8, 25, 234], ⟨areaIndex (3, 4, 5), true, ((mkRat (354223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 230, 2, 225, 26, 212], ⟨areaIndex (3, 5, 6), true, ((mkRat (5901) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 230, 2, 235, 224, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (58061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 262, 16, 231, 18, 229, 213], ⟨areaIndex (5, 6, 8), true, ((mkRat (133339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 37, 257, 235, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (333467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 37, 257, 235, 255, 261, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (13209) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 37, 257, 235, 18, 229, 213], ⟨areaIndex (6, 8, 9), true, ((mkRat (30781) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [55, 263, 240, 231, 1, 25, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (119271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 265, 17, 232, 4, 234, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (28383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 256, 237, 4, 234, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (155817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 256, 237, 239, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (102973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [223, 248, 17, 16, 252, 118], ⟨areaIndex (0, 2, 5), true, ((mkRat (2179) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [223, 248, 17, 16, 9, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (18523) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [223, 248, 17, 16, 253, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (269449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [223, 248, 17, 16, 53, 260, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (46573) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [223, 248, 17, 16, 55, 36, 236], ⟨areaIndex (3, 5, 8), false, ((mkRat (571623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [280, 39, 267, 32, 8, 279], ⟨areaIndex (0, 4, 6), true, ((mkRat (239669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [280, 39, 267, 32, 280], ⟨areaIndex (3, 5, 6), false, ((mkRat (27973) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [280, 39, 267, 32, 67, 281], ⟨areaIndex (3, 6, 8), false, ((mkRat (132753) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [280, 39, 267, 32, 261, 264], ⟨areaIndex (4, 6, 8), true, ((mkRat (180559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 271, 38, 33, 8, 254], ⟨areaIndex (0, 3, 9), true, ((mkRat (111579) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [67, 271, 38, 33, 242, 273, 259], ⟨areaIndex (1, 5, 9), true, ((mkRat (2707) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [284, 272, 38, 35, 54, 241, 239], ⟨areaIndex (0, 7, 9), false, ((mkRat (455633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [284, 272, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (586873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [284, 272, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (137833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 269, 285, 39, 8, 278, 254], ⟨areaIndex (0, 3, 6), true, ((mkRat (43967) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [287, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (113593) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [247, 277, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (23899) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 286, 258], ⟨areaIndex (0, 3, 8), true, ((mkRat (373067) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [285, 282, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (128307) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (20649) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 268, 249], ⟨areaIndex (3, 5, 8), true, ((mkRat (207489) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 272], ⟨areaIndex (3, 6, 8), true, ((mkRat (54031) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 17, 292, 16, 288], ⟨areaIndex (0, 1, 5), true, ((mkRat (190177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [293, 17, 118, 16, 288], ⟨areaIndex (0, 2, 5), true, ((mkRat (17663) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 286, 16, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (93601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [253, 17, 14, 16, 288], ⟨areaIndex (0, 4, 5), true, ((mkRat (272181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [30, 0, 290, 4, 270], ⟨areaIndex (1, 2, 3), true, ((mkRat (99581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 270], ⟨areaIndex (2, 3, 4), true, ((mkRat (3569) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 270, 33, 9, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (89653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 294, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (224699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 270, 33, 294, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (34821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 302, 39, 8, 280], ⟨areaIndex (0, 4, 6), true, ((mkRat (48043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 269, 298, 39, 283], ⟨areaIndex (4, 6, 8), true, ((mkRat (188037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 257, 253, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (188701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 257, 306, 47, 289], ⟨areaIndex (3, 7, 9), true, ((mkRat (46807) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [242, 295, 297, 1, 27, 302, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (10053) 31250))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 299, 83, 301, 27, 16, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (32921) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [260, 18, 43, 291, 36, 308, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (32121) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [303, 16, 274, 3, 23, 9, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (4457) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [296, 257, 38, 253, 33, 310, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (167811) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [267, 257, 35, 16, 268, 314, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (20517) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [310, 290, 47, 0, 257, 27, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (53859) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 300, 8, 23, 1, 274, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (152623) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [260, 300, 253, 274, 9, 319, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (63653) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [296, 300, 295, 274, 294, 319, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (24781) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 257, 266, 17, 260, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (94311) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [313, 33, 318, 266, 17, 296, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (215243) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 296, 257, 295, 311, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (348553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [287, 299, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (18257) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [320, 300, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (122229) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [321, 300, 313], ⟨areaIndex (0, 2, 8), true, ((mkRat (260399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [260, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (656961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 306, 318], ⟨areaIndex (0, 3, 8), true, ((mkRat (748571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [309, 308, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (130313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 15, 317], ⟨areaIndex (0, 6, 9), true, ((mkRat (57717) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 322], ⟨areaIndex (0, 7, 9), true, ((mkRat (187311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [313, 17, 323], ⟨areaIndex (0, 8, 9), true, ((mkRat (439927) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 311, 324], ⟨areaIndex (3, 4, 7), true, ((mkRat (535167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (260811) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [311, 268, 322], ⟨areaIndex (3, 5, 7), true, ((mkRat (199179) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 268, 323], ⟨areaIndex (3, 5, 8), true, ((mkRat (84873) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 309, 269], ⟨areaIndex (4, 5, 8), true, ((mkRat (51797) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 42, 317], ⟨areaIndex (4, 5, 9), true, ((mkRat (57717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 300, 299, 8, 25, 304], ⟨areaIndex (3, 4, 5), true, ((mkRat (179021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 300, 299, 291, 26, 275], ⟨areaIndex (3, 5, 6), true, ((mkRat (18683) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 300, 299, 306, 290, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (58373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 336, 16, 301, 329, 310], ⟨areaIndex (0, 5, 8), true, ((mkRat (2069) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 336, 16, 301, 18, 298, 276], ⟨areaIndex (5, 6, 8), true, ((mkRat (27033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 311, 332, 306, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (324283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 311, 332, 306, 330, 335, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (173097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 311, 332, 306, 18, 298, 276], ⟨areaIndex (6, 8, 9), true, ((mkRat (256189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [55, 337, 343, 301, 1, 25, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (11953) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 339, 17, 302, 4, 304, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (5731) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 331, 308, 4, 304, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (20011) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 331, 308, 310, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (103747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [288, 322, 17, 16, 3, 325], ⟨areaIndex (0, 1, 5), true, ((mkRat (47649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [288, 322, 17, 16, 326, 118], ⟨areaIndex (0, 2, 5), true, ((mkRat (8971) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [288, 322, 17, 16, 9, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (187517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [288, 322, 17, 16, 328, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (137873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [288, 322, 17, 16, 53, 334, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (57133) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [288, 322, 17, 16, 54, 305], ⟨areaIndex (3, 5, 7), false, ((mkRat (505593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [288, 322, 17, 16, 55, 36, 307], ⟨areaIndex (3, 5, 8), false, ((mkRat (3537) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 298, 29, 26, 23, 349, 321], ⟨areaIndex (2, 5, 6), true, ((mkRat (112587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [356, 39, 341, 32, 8, 355], ⟨areaIndex (0, 4, 6), true, ((mkRat (122747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [356, 39, 341, 32, 356], ⟨areaIndex (3, 5, 6), false, ((mkRat (33883) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [356, 39, 341, 32, 66, 357], ⟨areaIndex (3, 6, 7), false, ((mkRat (64309) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [356, 39, 341, 32, 67, 358], ⟨areaIndex (3, 6, 8), false, ((mkRat (526761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [356, 39, 341, 32, 335, 338], ⟨areaIndex (4, 6, 8), true, ((mkRat (190449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [67, 346, 38, 33, 4, 5, 327], ⟨areaIndex (0, 2, 9), true, ((mkRat (107541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 346, 38, 33, 8, 329], ⟨areaIndex (0, 3, 9), true, ((mkRat (9001) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [67, 346, 38, 33, 315, 348, 312], ⟨areaIndex (1, 5, 9), true, ((mkRat (175923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [363, 347, 38, 35, 54, 314, 310], ⟨areaIndex (0, 7, 9), false, ((mkRat (45101) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [363, 347, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (292059) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [363, 347, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (27789) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 344, 364, 39, 8, 354, 329], ⟨areaIndex (0, 3, 6), true, ((mkRat (445567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [367, 352, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (459519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [320, 353, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (122787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 366, 333], ⟨areaIndex (0, 3, 8), true, ((mkRat (11843) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [364, 360, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (528943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [343, 17, 323], ⟨areaIndex (0, 8, 9), true, ((mkRat (440659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 346], ⟨areaIndex (3, 4, 8), true, ((mkRat (266097) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 342, 323], ⟨areaIndex (3, 5, 8), true, ((mkRat (424989) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 347], ⟨areaIndex (3, 6, 8), true, ((mkRat (442189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 17, 372, 16, 368], ⟨areaIndex (0, 1, 5), true, ((mkRat (193187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [373, 17, 365, 16, 368], ⟨areaIndex (0, 2, 5), true, ((mkRat (145627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 17, 366, 16, 368], ⟨areaIndex (0, 3, 5), true, ((mkRat (94753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [328, 17, 14, 16, 368], ⟨areaIndex (0, 4, 5), true, ((mkRat (278573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [30, 0, 370, 4, 345], ⟨areaIndex (1, 2, 3), true, ((mkRat (102561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 345], ⟨areaIndex (2, 3, 4), true, ((mkRat (146803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 345, 33, 9, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (86229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 374, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (113141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 345, 33, 374, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (41519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 383, 39, 8, 356], ⟨areaIndex (0, 4, 6), true, ((mkRat (24607) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 344, 379, 39, 361], ⟨areaIndex (4, 6, 8), true, ((mkRat (39617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 332, 328, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (193587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 332, 387, 47, 369], ⟨areaIndex (3, 7, 9), true, ((mkRat (11959) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [315, 375, 378, 1, 27, 383, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (10337) 31250))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [351, 382, 36, 15, 379, 16, 362], ⟨areaIndex (0, 5, 8), true, ((mkRat (1687) 12500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [334, 18, 43, 371, 36, 389, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (82193) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [384, 16, 349, 3, 23, 9, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (7187) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [377, 332, 38, 328, 33, 391, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (21961) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [341, 332, 35, 16, 342, 395, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (5289) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 381, 8, 23, 1, 349, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (38521) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [334, 381, 328, 349, 9, 399, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (263057) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [377, 381, 375, 349, 374, 399, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (257747) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 332, 340, 17, 334, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (194687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [394, 33, 376, 340, 17, 377, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (222259) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 39, 25, 15, 1, 341, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (1181) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 377, 332, 375, 392, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (9063) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [367, 380, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (46211) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [399, 381, 383], ⟨areaIndex (0, 2, 4), true, ((mkRat (144571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [359, 381, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (175607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [400, 381, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (125421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [401, 381, 394], ⟨areaIndex (0, 2, 8), true, ((mkRat (269167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [334, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (168357) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 8, 345], ⟨areaIndex (0, 4, 9), true, ((mkRat (87437) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [392, 387, 332], ⟨areaIndex (0, 3, 7), true, ((mkRat (10884) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 387, 376], ⟨areaIndex (0, 3, 8), true, ((mkRat (759941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [390, 389, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (107431) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 15, 398], ⟨areaIndex (0, 6, 9), true, ((mkRat (14589) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 402], ⟨areaIndex (0, 7, 9), true, ((mkRat (380687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [394, 17, 403], ⟨areaIndex (0, 8, 9), true, ((mkRat (450219) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 392, 405], ⟨areaIndex (3, 4, 7), true, ((mkRat (68899) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 397], ⟨areaIndex (3, 4, 8), true, ((mkRat (16793) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [392, 342, 402], ⟨areaIndex (3, 5, 7), true, ((mkRat (81421) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 390, 344], ⟨areaIndex (4, 5, 8), true, ((mkRat (341) 800))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 42, 398], ⟨areaIndex (4, 5, 9), true, ((mkRat (14589) 50000))⟩⟩,
    ⟨.relation (.contact 0), [407], ⟨areaIndex (0, 1, 3), true, ((mkRat (144571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 381, 380, 8, 25, 385], ⟨areaIndex (3, 4, 5), true, ((mkRat (360063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 381, 380, 371, 26, 350], ⟨areaIndex (3, 5, 6), true, ((mkRat (151461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 381, 380, 387, 370, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (117389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 421, 16, 382, 414, 391], ⟨areaIndex (0, 5, 8), true, ((mkRat (135467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 421, 16, 382, 18, 379, 351], ⟨areaIndex (5, 6, 8), true, ((mkRat (68273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 392, 417, 387, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (988) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 4, false⟩, [54, 392, 417, 387, 8, 66], ⟨areaIndex (3, 4, 9), false, ((mkRat (164507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 392, 417, 387, 415, 420, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (180037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 392, 417, 387, 18, 379, 351], ⟨areaIndex (6, 8, 9), true, ((mkRat (263801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 423, 17, 383, 4, 385, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (14441) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 416, 389, 4, 385, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (163679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 416, 389, 391, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (20859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [368, 402, 17, 16, 3, 406], ⟨areaIndex (0, 1, 5), true, ((mkRat (96861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [368, 402, 17, 16, 409, 365], ⟨areaIndex (0, 2, 5), true, ((mkRat (147799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [368, 402, 17, 16, 413, 387], ⟨areaIndex (0, 3, 5), true, ((mkRat (23787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [368, 402, 17, 16, 411, 412], ⟨areaIndex (0, 4, 5), true, ((mkRat (141551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [368, 402, 17, 16, 395, 416], ⟨areaIndex (0, 5, 6), true, ((mkRat (94063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [368, 402, 17, 16, 53, 419, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (448307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [368, 402, 17, 16, 54, 386], ⟨areaIndex (3, 5, 7), false, ((mkRat (12531) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [368, 402, 17, 16, 55, 36, 388], ⟨areaIndex (3, 5, 8), false, ((mkRat (560549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 379, 29, 26, 23, 434, 401], ⟨areaIndex (2, 5, 6), true, ((mkRat (113791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [442, 39, 426, 32, 8, 440], ⟨areaIndex (0, 4, 6), true, ((mkRat (31477) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [442, 39, 426, 32, 442], ⟨areaIndex (3, 5, 6), false, ((mkRat (262307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [442, 39, 426, 32, 66, 443], ⟨areaIndex (3, 6, 7), false, ((mkRat (255031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [442, 39, 426, 32, 67, 444], ⟨areaIndex (3, 6, 8), false, ((mkRat (522379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [442, 39, 426, 32, 420, 422], ⟨areaIndex (4, 6, 8), true, ((mkRat (199901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 432, 38, 33, 8, 414], ⟨areaIndex (0, 3, 9), true, ((mkRat (226549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [449, 433, 38, 35, 4, 408, 410], ⟨areaIndex (0, 2, 9), true, ((mkRat (218253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [449, 433, 38, 35, 54, 395, 391], ⟨areaIndex (0, 7, 9), false, ((mkRat (223301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [449, 433, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (58123) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [449, 433, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (14011) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [449, 433, 38, 35, 396, 404, 393], ⟨areaIndex (1, 5, 9), true, ((mkRat (179573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 6, 7, false⟩, [449, 433, 38, 35, 448, 436], ⟨areaIndex (6, 7, 9), false, ((mkRat (7747) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 429, 450, 39, 8, 439, 414], ⟨areaIndex (0, 3, 6), true, ((mkRat (450791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [456, 437, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (93259) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [400, 438, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (31491) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [392, 451, 417], ⟨areaIndex (0, 3, 7), true, ((mkRat (175727) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 451, 418], ⟨areaIndex (0, 3, 8), true, ((mkRat (96221) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [450, 446, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (544717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 441, 398], ⟨areaIndex (0, 6, 9), true, ((mkRat (292843) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [428, 17, 403], ⟨areaIndex (0, 8, 9), true, ((mkRat (225363) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 432], ⟨areaIndex (3, 4, 8), true, ((mkRat (273037) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 427, 403], ⟨areaIndex (3, 5, 8), true, ((mkRat (54081) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 433], ⟨areaIndex (3, 6, 8), true, ((mkRat (449801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 17, 459, 16, 453], ⟨areaIndex (0, 1, 5), true, ((mkRat (39301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [460, 17, 452, 16, 453], ⟨areaIndex (0, 2, 5), true, ((mkRat (150371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [461, 17, 451, 16, 453], ⟨areaIndex (0, 3, 5), true, ((mkRat (193549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [461, 18, 458, 391, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (164421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [411, 17, 412, 16, 453], ⟨areaIndex (0, 4, 5), true, ((mkRat (35737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [16, 464, 17, 472, 453], ⟨areaIndex (0, 5, 6), true, ((mkRat (4761) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [30, 424, 455, 4, 430], ⟨areaIndex (1, 2, 3), true, ((mkRat (211319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 430], ⟨areaIndex (2, 3, 4), true, ((mkRat (301149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 430, 33, 461, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (165511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 462, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (113933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 430, 33, 462, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (79419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 473, 39, 8, 442], ⟨areaIndex (0, 4, 6), true, ((mkRat (50479) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 429, 468, 39, 447], ⟨areaIndex (4, 6, 8), true, ((mkRat (207887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 417, 411, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (24727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 417, 478, 47, 454], ⟨areaIndex (3, 7, 9), true, ((mkRat (97371) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [475, 473, 434, 1, 23, 8, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (180313) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [484, 463, 467, 1, 27, 473, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (170303) 500000))⟩⟩,
    ⟨.relation (.six 0 5 6 7 8 9), [436, 17, 47, 474, 433, 16, 457], ⟨areaIndex (0, 5, 8), true, ((mkRat (17381) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [419, 18, 43, 458, 36, 480, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (168081) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [475, 16, 434, 3, 23, 461, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (91031) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [466, 417, 38, 411, 33, 482, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (72909) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [426, 417, 35, 16, 427, 487, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (27141) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 470, 8, 23, 1, 434, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (77829) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [419, 470, 411, 434, 461, 491, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (136547) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [466, 470, 463, 434, 462, 491, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (66951) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 417, 425, 17, 419, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (199167) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [486, 33, 465, 425, 17, 466, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (114257) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 7 8 9), [482, 35, 47, 458, 417, 468, 448], ⟨areaIndex (0, 8, 9), true, ((mkRat (453971) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [424, 39, 25, 474, 1, 426, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (2387) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 466, 417, 463, 483, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (374311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [456, 469, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (234539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [491, 470, 473], ⟨areaIndex (0, 2, 4), true, ((mkRat (23677) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [445, 470, 474], ⟨areaIndex (0, 2, 6), true, ((mkRat (179691) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [492, 470, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (103293) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [493, 470, 486], ⟨areaIndex (0, 2, 8), true, ((mkRat (557223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [419, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (689453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 8, 430], ⟨areaIndex (0, 4, 9), true, ((mkRat (707619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [483, 478, 417], ⟨areaIndex (0, 3, 7), true, ((mkRat (176481) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 478, 496], ⟨areaIndex (0, 3, 8), true, ((mkRat (774837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [481, 480, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (276641) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 474, 490], ⟨areaIndex (0, 6, 9), true, ((mkRat (18549) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 494], ⟨areaIndex (0, 7, 9), true, ((mkRat (385167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [486, 17, 495], ⟨areaIndex (0, 8, 9), true, ((mkRat (230281) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 483, 498], ⟨areaIndex (3, 4, 7), true, ((mkRat (282341) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 489], ⟨areaIndex (3, 4, 8), true, ((mkRat (110109) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [483, 427, 494], ⟨areaIndex (3, 5, 7), true, ((mkRat (413927) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 481, 429], ⟨areaIndex (4, 5, 8), true, ((mkRat (437433) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 42, 490], ⟨areaIndex (4, 5, 9), true, ((mkRat (73641) 250000))⟩⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] true), [431], ⟨areaIndex (1, 3, 4), true, ((mkRat (284493) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [500], ⟨areaIndex (0, 1, 3), true, ((mkRat (23677) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 470, 469, 8, 517, 476], ⟨areaIndex (3, 4, 5), true, ((mkRat (9137) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 470, 469, 458, 26, 435], ⟨areaIndex (3, 5, 6), true, ((mkRat (38317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 470, 469, 478, 455, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (118079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 519, 473, 471, 482, 36, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (131733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 514, 16, 471, 18, 468, 436], ⟨areaIndex (5, 6, 8), true, ((mkRat (34407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 483, 510, 478, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (309981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 4, false⟩, [54, 483, 510, 478, 8, 66], ⟨areaIndex (3, 4, 9), false, ((mkRat (157101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 483, 510, 478, 508, 513, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (4649) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 483, 510, 478, 18, 468, 436], ⟨areaIndex (6, 8, 9), true, ((mkRat (134827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 516, 17, 473, 4, 476, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (931) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [59, 42, 509, 480, 4, 476, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (33519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 509, 480, 482, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (10477) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [453, 494, 17, 16, 3, 499], ⟨areaIndex (0, 1, 5), true, ((mkRat (39417) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [453, 494, 17, 16, 502, 452], ⟨areaIndex (0, 2, 5), true, ((mkRat (152997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [453, 494, 17, 16, 506, 478], ⟨areaIndex (0, 3, 5), true, ((mkRat (194451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [453, 494, 17, 16, 504, 505], ⟨areaIndex (0, 4, 5), true, ((mkRat (11637) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [453, 494, 17, 16, 487, 509], ⟨areaIndex (0, 5, 6), true, ((mkRat (96803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [453, 494, 17, 16, 53, 512, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (440161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [453, 494, 17, 16, 54, 477], ⟨areaIndex (3, 5, 7), false, ((mkRat (248459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [453, 494, 17, 16, 55, 36, 479], ⟨areaIndex (3, 5, 8), false, ((mkRat (138853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 9, true⟩, [453, 494, 17, 16, 524, 483], ⟨areaIndex (3, 5, 9), false, ((mkRat (32121) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 4, 7, false⟩, [453, 494, 17, 16, 57, 119], ⟨areaIndex (4, 5, 7), false, ((mkRat (639429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 468, 29, 26, 23, 528, 493], ⟨areaIndex (2, 5, 6), true, ((mkRat (57501) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [536, 39, 520, 32, 8, 534], ⟨areaIndex (0, 4, 6), true, ((mkRat (258129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [536, 39, 520, 32, 536], ⟨areaIndex (3, 5, 6), false, ((mkRat (254161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [536, 39, 520, 32, 66, 537], ⟨areaIndex (3, 6, 7), false, ((mkRat (31609) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [536, 39, 520, 32, 67, 538], ⟨areaIndex (3, 6, 8), false, ((mkRat (129529) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [536, 39, 520, 32, 513, 515], ⟨areaIndex (4, 6, 8), true, ((mkRat (104373) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 526, 38, 33, 8, 507], ⟨areaIndex (0, 3, 9), true, ((mkRat (45709) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [545, 527, 38, 35, 4, 501, 503], ⟨areaIndex (0, 2, 9), true, ((mkRat (224141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [545, 527, 38, 35, 54, 487, 482], ⟨areaIndex (0, 7, 9), false, ((mkRat (442333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [545, 527, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (289187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [545, 527, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (141263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [545, 527, 38, 35, 488, 497, 485], ⟨areaIndex (1, 5, 9), true, ((mkRat (9227) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 6, 7, false⟩, [545, 527, 38, 35, 544, 530], ⟨areaIndex (6, 7, 9), false, ((mkRat (15269) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [70, 523, 546, 39, 8, 533, 507], ⟨areaIndex (0, 3, 6), true, ((mkRat (228511) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 7, false⟩, [70, 523, 546, 39, 540, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (375499) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [552, 531, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (3797) 8000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [492, 532, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (519091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [483, 547, 510], ⟨areaIndex (0, 3, 7), true, ((mkRat (711083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 547, 511], ⟨areaIndex (0, 3, 8), true, ((mkRat (782107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [546, 542, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (4479) 8000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 535, 490], ⟨areaIndex (0, 6, 9), true, ((mkRat (298367) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 526], ⟨areaIndex (3, 4, 8), true, ((mkRat (3487) 6250))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 521, 495], ⟨areaIndex (3, 5, 8), true, ((mkRat (439593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 527], ⟨areaIndex (3, 6, 8), true, ((mkRat (227827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [558, 1, 504, 518, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (479499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [565, 17, 556, 16, 549], ⟨areaIndex (0, 1, 5), true, ((mkRat (200603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [557, 17, 548, 16, 549], ⟨areaIndex (0, 2, 5), true, ((mkRat (156263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [558, 17, 547, 16, 549], ⟨areaIndex (0, 3, 5), true, ((mkRat (39511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [558, 18, 554, 482, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (168621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [504, 17, 505, 16, 549], ⟨areaIndex (0, 4, 5), true, ((mkRat (73433) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [16, 561, 17, 569, 549], ⟨areaIndex (0, 5, 6), true, ((mkRat (98183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [30, 518, 551, 4, 524], ⟨areaIndex (1, 2, 3), true, ((mkRat (219969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 524], ⟨areaIndex (2, 3, 4), true, ((mkRat (19197) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 524, 33, 558, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (160087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 559, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (229519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 524, 33, 559, 8], ⟨areaIndex (3, 8, 9), false, ((mkRat (76499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 570, 39, 8, 536], ⟨areaIndex (0, 4, 6), true, ((mkRat (129361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 8⟩), [519, 523, 563, 39, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (3083) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 523, 564, 39, 543], ⟨areaIndex (4, 6, 8), true, ((mkRat (217087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 510, 504, 47, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (3151) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 510, 575, 47, 550], ⟨areaIndex (3, 7, 9), true, ((mkRat (49419) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [572, 570, 528, 1, 23, 8, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (185201) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [582, 560, 563, 1, 27, 570, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (352289) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [582, 505, 521, 1, 551, 570, 53], ⟨areaIndex (1, 5, 9), true, ((mkRat (185563) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 6 7 8 9), [530, 17, 47, 571, 527, 16, 553], ⟨areaIndex (0, 5, 8), true, ((mkRat (143927) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [512, 18, 43, 554, 36, 577, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (171571) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [562, 510, 38, 504, 33, 580, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (375721) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [578, 510, 35, 16, 521, 586, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (111393) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [517, 567, 8, 23, 1, 528, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (158543) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [512, 567, 504, 528, 558, 589, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (71083) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [562, 567, 560, 528, 559, 589, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (139701) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 510, 519, 17, 512, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (12761) 62500))⟩⟩,
    ⟨.relation (.six 3 6 0 7 8 9), [580, 35, 47, 554, 510, 564, 544], ⟨areaIndex (0, 8, 9), true, ((mkRat (468143) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 5 7 8 9), [522, 35, 47, 578, 592, 564, 544], ⟨areaIndex (5, 8, 9), true, ((mkRat (59131) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [518, 39, 517, 571, 1, 578, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (98397) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 562, 510, 560, 581, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (24021) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [584, 566, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (239583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [589, 567, 570], ⟨areaIndex (0, 2, 4), true, ((mkRat (304269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [541, 567, 571], ⟨areaIndex (0, 2, 6), true, ((mkRat (46181) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [590, 567, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (106719) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [591, 567, 585], ⟨areaIndex (0, 2, 8), true, ((mkRat (72449) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [512, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (702943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 8, 524], ⟨areaIndex (0, 4, 9), true, ((mkRat (356899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [581, 575, 510], ⟨areaIndex (0, 3, 7), true, ((mkRat (178381) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 575, 593], ⟨areaIndex (0, 3, 8), true, ((mkRat (395331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [579, 577, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (568809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 571, 588], ⟨areaIndex (0, 6, 9), true, ((mkRat (18911) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 592], ⟨areaIndex (0, 7, 9), true, ((mkRat (12193) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [585, 17, 594], ⟨areaIndex (0, 8, 9), true, ((mkRat (473451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 581, 596], ⟨areaIndex (3, 4, 7), true, ((mkRat (288087) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 587], ⟨areaIndex (3, 4, 8), true, ((mkRat (561721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [581, 521, 592], ⟨areaIndex (3, 5, 7), true, ((mkRat (421093) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] true), [525], ⟨areaIndex (1, 3, 4), true, ((mkRat (291899) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 9, 3) [6] false 0)) ⟨areaIndex (3, 4, 5), areaIndex (4, 5, 9), areaIndex (3, 5, 9), (mkRat (2697) 5000)⟩, [519, 539], ⟨areaIndex (4, 5, 9), true, ((mkRat (9449) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [607, 549], ⟨areaIndex (0, 6, 7), true, ((mkRat (34349) 200000))⟩⟩,
    ⟨.relation (.contact 0), [598], ⟨areaIndex (0, 1, 3), true, ((mkRat (304269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 567, 566, 8, 613, 573], ⟨areaIndex (3, 4, 5), true, ((mkRat (185867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 23, 567, 566, 554, 26, 529], ⟨areaIndex (3, 5, 6), true, ((mkRat (77691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 567, 566, 575, 551, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (118861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 617, 570, 568, 580, 36, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (66921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 612, 16, 568, 18, 564, 530], ⟨areaIndex (5, 6, 8), true, ((mkRat (13849) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 581, 608, 575, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (60701) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 4, false⟩, [54, 581, 608, 575, 8, 66], ⟨areaIndex (3, 4, 9), false, ((mkRat (74853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 581, 608, 575, 606, 611, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (191551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 581, 608, 575, 18, 564, 530], ⟨areaIndex (6, 8, 9), true, ((mkRat (274951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 614, 17, 570, 4, 573, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (117049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 607, 577, 580, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (52601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [549, 592, 17, 16, 565, 597], ⟨areaIndex (0, 1, 5), true, ((mkRat (100779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [549, 592, 17, 16, 600, 548], ⟨areaIndex (0, 2, 5), true, ((mkRat (159313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [549, 592, 17, 16, 604, 575], ⟨areaIndex (0, 3, 5), true, ((mkRat (198273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [549, 592, 17, 16, 602, 603], ⟨areaIndex (0, 4, 5), true, ((mkRat (74467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [549, 592, 17, 16, 615, 607], ⟨areaIndex (0, 5, 6), true, ((mkRat (3989) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [549, 592, 17, 16, 53, 610, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (6757) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [549, 592, 17, 16, 54, 574], ⟨areaIndex (3, 5, 7), false, ((mkRat (19717) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [549, 592, 17, 16, 55, 36, 576], ⟨areaIndex (3, 5, 8), false, ((mkRat (110117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 9, true⟩, [549, 592, 17, 16, 622, 581], ⟨areaIndex (3, 5, 9), false, ((mkRat (77551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 4, 7, false⟩, [549, 592, 17, 16, 57, 119], ⟨areaIndex (4, 5, 7), false, ((mkRat (159183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [550, 594, 17, 585, 58, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (591177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 564, 29, 26, 23, 626, 591], ⟨areaIndex (2, 5, 6), true, ((mkRat (29091) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [633, 39, 618, 32, 8, 631], ⟨areaIndex (0, 4, 6), true, ((mkRat (132113) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [633, 39, 618, 32, 633], ⟨areaIndex (3, 5, 6), false, ((mkRat (15403) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [633, 39, 618, 32, 66, 634], ⟨areaIndex (3, 6, 7), false, ((mkRat (501527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [633, 39, 618, 32, 67, 635], ⟨areaIndex (3, 6, 8), false, ((mkRat (25697) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 624, 38, 33, 8, 605], ⟨areaIndex (0, 3, 9), true, ((mkRat (46133) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [643, 625, 38, 35, 4, 599, 601], ⟨areaIndex (0, 2, 9), true, ((mkRat (9243) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [643, 625, 38, 35, 54, 615, 580], ⟨areaIndex (0, 7, 9), false, ((mkRat (27383) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [643, 625, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (575531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 3, false⟩, [643, 625, 38, 35, 26, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (142411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [643, 625, 38, 35, 582, 595, 583], ⟨areaIndex (1, 5, 9), true, ((mkRat (95389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 8, true⟩, [643, 625, 38, 35, 643], ⟨areaIndex (3, 8, 9), false, ((mkRat (145989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 7, false⟩, [643, 625, 38, 35, 66, 555, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (493973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 6, 7, false⟩, [643, 625, 38, 35, 642, 627], ⟨areaIndex (6, 7, 9), false, ((mkRat (300983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [638, 621, 579, 39, 8, 630, 605], ⟨areaIndex (0, 3, 6), true, ((mkRat (463061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 7, false⟩, [638, 621, 579, 39, 637, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (186387) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [638, 621, 579, 39, 638], ⟨areaIndex (4, 6, 8), false, ((mkRat (359687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [649, 628, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (60667) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [590, 629, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (107329) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [581, 644, 608], ⟨areaIndex (0, 3, 7), true, ((mkRat (719679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 644, 609], ⟨areaIndex (0, 3, 8), true, ((mkRat (199279) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [579, 640, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (574313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 632, 588], ⟨areaIndex (0, 6, 9), true, ((mkRat (152059) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 624], ⟨areaIndex (3, 4, 8), true, ((mkRat (284551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [581, 619, 592], ⟨areaIndex (3, 5, 7), true, ((mkRat (27) 64))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 619, 594], ⟨areaIndex (3, 5, 8), true, ((mkRat (89677) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 625], ⟨areaIndex (3, 6, 8), true, ((mkRat (460951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [658, 1, 602, 616, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (125047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [666, 17, 656, 16, 646], ⟨areaIndex (0, 1, 5), true, ((mkRat (209193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [657, 17, 645, 16, 646], ⟨areaIndex (0, 2, 5), true, ((mkRat (162961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [658, 17, 644, 16, 646], ⟨areaIndex (0, 3, 5), true, ((mkRat (100863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [658, 18, 653, 580, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (172689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [602, 17, 603, 16, 646], ⟨areaIndex (0, 4, 5), true, ((mkRat (150363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [16, 661, 17, 670, 646], ⟨areaIndex (0, 5, 6), true, ((mkRat (10121) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 622], ⟨areaIndex (2, 3, 4), true, ((mkRat (156853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 8, 9⟩), [30, 659, 650, 50, 622], ⟨areaIndex (2, 3, 8), true, ((mkRat (9327) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 622, 33, 658, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (154399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 659, 38, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (23153) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 671, 39, 8, 633], ⟨areaIndex (0, 4, 6), true, ((mkRat (264841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 8⟩), [617, 621, 664, 39, 638], ⟨areaIndex (3, 5, 6), true, ((mkRat (157619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 621, 665, 39, 641], ⟨areaIndex (4, 6, 8), true, ((mkRat (45241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 608, 602, 47, 651], ⟨areaIndex (0, 7, 8), true, ((mkRat (1029) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 608, 676, 47, 647], ⟨areaIndex (3, 7, 9), true, ((mkRat (100461) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 6 7 8 9), [627, 17, 47, 672, 625, 16, 652], ⟨areaIndex (0, 5, 8), true, ((mkRat (29747) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [610, 18, 43, 653, 36, 677, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (8737) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [662, 608, 38, 602, 33, 680, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (386821) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [678, 608, 35, 16, 619, 683, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (717) 6250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [613, 668, 8, 23, 1, 626, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (40523) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [610, 668, 602, 626, 658, 686, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (296077) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [662, 668, 660, 626, 659, 686, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (14619) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 608, 617, 17, 610, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (8383) 40000))⟩⟩,
    ⟨.relation (.six 3 6 0 7 8 9), [680, 35, 47, 653, 608, 665, 642], ⟨areaIndex (0, 8, 9), true, ((mkRat (241319) 500000))⟩⟩,
    ⟨.relation (.six 3 6 5 7 8 9), [620, 35, 47, 678, 689, 665, 642], ⟨areaIndex (5, 8, 9), true, ((mkRat (123333) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 7 8 9), [680, 42, 47, 677, 608, 679, 647], ⟨areaIndex (4, 6, 7), true, ((mkRat (57351) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 8), [673, 621, 662, 639, 674, 39, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (159167) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 6 8), [653, 620, 665, 16, 18, 663, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (155203) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 662, 608, 660, 681, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (98647) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 6 8), [653, 47, 665, 608, 18, 681, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (25019) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [686, 668, 671], ⟨areaIndex (0, 2, 4), true, ((mkRat (625779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [639, 668, 672], ⟨areaIndex (0, 2, 6), true, ((mkRat (76107) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [687, 668, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (276019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [688, 668, 682], ⟨areaIndex (0, 2, 8), true, ((mkRat (151019) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [610, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (142887) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 8, 622], ⟨areaIndex (0, 4, 9), true, ((mkRat (360137) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [681, 676, 608], ⟨areaIndex (0, 3, 7), true, ((mkRat (722167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 676, 690], ⟨areaIndex (0, 3, 8), true, ((mkRat (12612) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [679, 677, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (292023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 672, 685], ⟨areaIndex (0, 6, 9), true, ((mkRat (30893) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 689], ⟨areaIndex (0, 7, 9), true, ((mkRat (15823) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [682, 17, 691], ⟨areaIndex (0, 8, 9), true, ((mkRat (488401) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 681, 695], ⟨areaIndex (3, 4, 7), true, ((mkRat (588049) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 684], ⟨areaIndex (3, 4, 8), true, ((mkRat (572821) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [681, 619, 689], ⟨areaIndex (3, 5, 7), true, ((mkRat (428897) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [39, 692, 694], ⟨areaIndex (4, 5, 7), true, ((mkRat (477607) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] true), [623], ⟨areaIndex (1, 3, 4), true, ((mkRat (149647) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 9, 3) [6] false 0)) ⟨areaIndex (3, 4, 5), areaIndex (4, 5, 9), areaIndex (3, 5, 9), (mkRat (2697) 5000)⟩, [617, 636], ⟨areaIndex (4, 5, 9), true, ((mkRat (314341) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [706, 646], ⟨areaIndex (0, 6, 7), true, ((mkRat (88311) 500000))⟩⟩,
    ⟨.relation (.contact 0), [697], ⟨areaIndex (0, 1, 3), true, ((mkRat (625779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [48, 23, 668, 667, 8, 713, 673], ⟨areaIndex (3, 4, 5), true, ((mkRat (23637) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [48, 23, 668, 667, 676, 648, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (14969) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 717, 671, 669, 680, 36, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (136133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 711, 16, 669, 18, 665, 627], ⟨areaIndex (5, 6, 8), true, ((mkRat (139283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 681, 707, 676, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (296483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 3, true⟩, [54, 681, 707, 676, 716, 61], ⟨areaIndex (1, 3, 9), false, ((mkRat (210361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 4, false⟩, [54, 681, 707, 676, 8, 66], ⟨areaIndex (3, 4, 9), false, ((mkRat (141651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 681, 707, 676, 705, 710, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (197371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 681, 707, 676, 18, 665, 627], ⟨areaIndex (6, 8, 9), true, ((mkRat (140111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 714, 17, 671, 4, 673, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (23557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [59, 42, 706, 677, 680, 43, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (105667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [646, 689, 17, 16, 699, 645], ⟨areaIndex (0, 2, 5), true, ((mkRat (41557) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [646, 689, 17, 16, 703, 676], ⟨areaIndex (0, 3, 5), true, ((mkRat (101219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [646, 689, 17, 16, 701, 702], ⟨areaIndex (0, 4, 5), true, ((mkRat (15227) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [646, 689, 17, 16, 715, 706], ⟨areaIndex (0, 5, 6), true, ((mkRat (51533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [646, 689, 17, 16, 53, 709, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (84917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [646, 689, 17, 16, 54, 675], ⟨areaIndex (3, 5, 7), false, ((mkRat (244421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [646, 689, 17, 16, 55, 36, 650], ⟨areaIndex (3, 5, 8), false, ((mkRat (8523) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 9, true⟩, [646, 689, 17, 16, 721, 681], ⟨areaIndex (3, 5, 9), false, ((mkRat (37323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [647, 691, 17, 682, 58, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (146969) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 665, 29, 26, 23, 726, 688], ⟨areaIndex (2, 5, 6), true, ((mkRat (117887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [732, 39, 693, 32, 8, 730], ⟨areaIndex (0, 4, 6), true, ((mkRat (270581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [732, 39, 693, 32, 732], ⟨areaIndex (3, 5, 6), false, ((mkRat (47717) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [732, 39, 693, 32, 66, 733], ⟨areaIndex (3, 6, 7), false, ((mkRat (124267) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [732, 39, 693, 32, 67, 734], ⟨areaIndex (3, 6, 8), false, ((mkRat (101897) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [732, 39, 693, 32, 709, 712], ⟨areaIndex (4, 6, 7), true, ((mkRat (116709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [67, 724, 38, 33, 8, 704], ⟨areaIndex (0, 3, 9), true, ((mkRat (232877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 7, true⟩, [740, 696, 681, 35, 740], ⟨areaIndex (3, 7, 9), false, ((mkRat (76939) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [741, 725, 38, 35, 4, 698, 700], ⟨areaIndex (0, 2, 9), true, ((mkRat (29847) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [741, 725, 38, 35, 54, 715, 680], ⟨areaIndex (0, 7, 9), false, ((mkRat (54173) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [741, 725, 38, 35, 55, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (286223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 8, true⟩, [741, 725, 38, 35, 741], ⟨areaIndex (3, 8, 9), false, ((mkRat (136263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 7, false⟩, [741, 725, 38, 35, 66, 654, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (491727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [741, 725, 38, 35, 67, 655], ⟨areaIndex (4, 8, 9), false, ((mkRat (63291) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 6, 7, false⟩, [741, 725, 38, 35, 740, 727], ⟨areaIndex (6, 7, 9), false, ((mkRat (296313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 6, 8, false⟩, [741, 725, 38, 35, 741], ⟨areaIndex (6, 8, 9), false, ((mkRat (64697) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [736, 720, 679, 39, 8, 729, 704], ⟨areaIndex (0, 3, 6), true, ((mkRat (470667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [687, 728, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (111061) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [681, 743, 707], ⟨areaIndex (0, 3, 7), true, ((mkRat (728913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 743, 708], ⟨areaIndex (0, 3, 8), true, ((mkRat (407139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [679, 738, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (294893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 731, 685], ⟨areaIndex (0, 6, 9), true, ((mkRat (155393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [746, 16, 17], ⟨areaIndex (5, 7, 9), false, ((mkRat (30923) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 724], ⟨areaIndex (3, 4, 8), true, ((mkRat (290371) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [681, 718, 689], ⟨areaIndex (3, 5, 7), true, ((mkRat (107447) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 718, 691], ⟨areaIndex (3, 5, 8), true, ((mkRat (229709) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 725], ⟨areaIndex (3, 6, 8), true, ((mkRat (233111) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [39, 742, 694], ⟨areaIndex (4, 5, 7), true, ((mkRat (481621) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 679, 720], ⟨areaIndex (4, 5, 8), true, ((mkRat (57311) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [754, 17, 745, 16, 746], ⟨areaIndex (0, 2, 5), true, ((mkRat (85201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [755, 18, 753, 680, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (177363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [701, 17, 702, 16, 746], ⟨areaIndex (0, 4, 5), true, ((mkRat (153937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [16, 758, 17, 767, 746], ⟨areaIndex (0, 5, 6), true, ((mkRat (6547) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 8, 33, 4, 721], ⟨areaIndex (2, 3, 4), true, ((mkRat (20071) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 9⟩), [30, 755, 744, 50, 721], ⟨areaIndex (2, 3, 7), true, ((mkRat (126117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 8, 9⟩), [30, 756, 748, 50, 721], ⟨areaIndex (2, 3, 8), true, ((mkRat (16463) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [38, 753, 35, 756, 741], ⟨areaIndex (0, 3, 9), true, ((mkRat (4691) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 7⟩), [709, 39, 32, 764, 732], ⟨areaIndex (4, 6, 7), true, ((mkRat (234297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 9⟩), [761, 17, 718, 16, 759], ⟨areaIndex (0, 3, 5), true, ((mkRat (20659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 8⟩), [717, 720, 762, 39, 736], ⟨areaIndex (3, 5, 6), true, ((mkRat (162281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [32, 720, 763, 39, 739], ⟨areaIndex (4, 6, 8), true, ((mkRat (29503) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 8, 9⟩), [32, 725, 35, 777, 741], ⟨areaIndex (4, 6, 9), true, ((mkRat (47117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [43, 707, 701, 47, 749], ⟨areaIndex (0, 7, 8), true, ((mkRat (41987) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [38, 707, 773, 47, 747], ⟨areaIndex (3, 7, 9), true, ((mkRat (10237) 100000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [727, 775, 36, 769, 763, 16, 740], ⟨areaIndex (0, 5, 8), true, ((mkRat (18843) 125000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 8 9), [763, 17, 38, 769, 35, 781, 752], ⟨areaIndex (0, 3, 5), true, ((mkRat (207489) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 6 7 8 9), [727, 17, 47, 769, 725, 16, 751], ⟨areaIndex (0, 5, 8), true, ((mkRat (153991) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [760, 707, 38, 701, 33, 779, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (199171) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [713, 766, 8, 23, 1, 726, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (33201) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [709, 766, 701, 726, 755, 785, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (308747) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [760, 766, 757, 726, 756, 785, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (306971) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 707, 717, 17, 709, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (26913) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 7 8 9), [779, 35, 47, 753, 707, 763, 740], ⟨areaIndex (0, 8, 9), true, ((mkRat (99673) 200000))⟩⟩,
    ⟨.relation (.six 3 6 5 7 8 9), [719, 35, 47, 776, 788, 763, 740], ⟨areaIndex (5, 8, 9), true, ((mkRat (10311) 40000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 8), [785, 38, 765, 30, 787, 33, 735], ⟨areaIndex (2, 4, 8), true, ((mkRat (290123) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 7 9), [16, 778, 707, 39, 17, 774, 759], ⟨areaIndex (0, 4, 6), true, ((mkRat (54443) 200000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 8), [770, 720, 760, 737, 772, 39, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (3311) 20000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 760, 707, 757, 780, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (81149) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 6 8), [753, 47, 763, 707, 18, 780, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (25607) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [770, 50, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (216357) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [785, 766, 768], ⟨areaIndex (0, 2, 4), true, ((mkRat (644281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [737, 766, 769], ⟨areaIndex (0, 2, 6), true, ((mkRat (393041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [786, 766, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (572149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [709, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (72631) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 8, 721], ⟨areaIndex (0, 4, 9), true, ((mkRat (11364) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [780, 773, 707], ⟨areaIndex (0, 3, 7), true, ((mkRat (146499) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 773, 789], ⟨areaIndex (0, 3, 8), true, ((mkRat (165183) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [777, 792, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (601239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 17, 788], ⟨areaIndex (0, 7, 9), true, ((mkRat (50163) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 780, 794], ⟨areaIndex (3, 4, 7), true, ((mkRat (120223) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 784], ⟨areaIndex (3, 4, 8), true, ((mkRat (292171) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [780, 718, 788], ⟨areaIndex (3, 5, 7), true, ((mkRat (218713) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [780, 35, 795], ⟨areaIndex (3, 6, 7), true, ((mkRat (5643) 12500))⟩⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] false), [722], ⟨areaIndex (1, 4, 9), true, ((mkRat (238639) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] true), [723], ⟨areaIndex (1, 3, 4), true, ((mkRat (307349) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 9, 3) [6] false 0)) ⟨areaIndex (3, 4, 5), areaIndex (4, 5, 9), areaIndex (3, 5, 9), (mkRat (2697) 5000)⟩, [717, 735], ⟨areaIndex (4, 5, 9), true, ((mkRat (32647) 100000))⟩⟩,
    ⟨.relation (.contact 0), [797], ⟨areaIndex (0, 1, 3), true, ((mkRat (644281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [54, 808, 16, 782, 54], ⟨areaIndex (0, 3, 5), false, ((mkRat (262093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [54, 808, 16, 782, 18, 763, 727], ⟨areaIndex (5, 6, 8), true, ((mkRat (8757) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 780, 805, 773, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (57769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 780, 805, 773, 804, 807, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (50931) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 780, 805, 773, 18, 763, 727], ⟨areaIndex (6, 8, 9), true, ((mkRat (57147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [59, 812, 17, 768, 4, 770, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (118619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [746, 788, 17, 16, 802, 773], ⟨areaIndex (0, 3, 5), true, ((mkRat (103759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [746, 788, 17, 16, 800, 801], ⟨areaIndex (0, 4, 5), true, ((mkRat (311929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [746, 788, 17, 16, 53, 806, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (415603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [746, 788, 17, 16, 55, 36, 748], ⟨areaIndex (3, 5, 8), false, ((mkRat (269597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [747, 790, 17, 783, 58, 750], ⟨areaIndex (4, 5, 8), false, ((mkRat (23351) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [62, 763, 29, 26, 23, 819, 787], ⟨areaIndex (2, 5, 6), true, ((mkRat (119599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [822, 39, 793, 32, 53, 814], ⟨areaIndex (0, 3, 6), false, ((mkRat (302521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [822, 39, 793, 32, 8, 821], ⟨areaIndex (0, 4, 6), true, ((mkRat (139041) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [822, 39, 793, 32, 67, 823], ⟨areaIndex (3, 6, 8), false, ((mkRat (504091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 8, true⟩, [828, 818, 38, 35, 828], ⟨areaIndex (3, 8, 9), false, ((mkRat (31339) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [824, 815, 777, 39, 822, 807], ⟨areaIndex (3, 4, 6), false, ((mkRat (31311) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 799 (0, 2, 7) true, [((mkRat (-572149) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 796 (0, 2, 4) true, [((mkRat (216357) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 802 (0, 3, 7) true, [((mkRat (-146499) 200000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 803 (0, 3, 8) true, [((mkRat (-165183) 200000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 813 (0, 1, 3) false, [((mkRat (-644281) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 804 (0, 4, 8) false, [((mkRat (-601239) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 771 (2, 3, 7) true, [((mkRat (-126117) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 770 (2, 3, 4) true, [((mkRat (42429) 62500), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 791 (2, 4, 8) false, [((mkRat (-290123) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 806 (3, 4, 7) false, [((mkRat (-320223) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 807 (3, 4, 8) false, [((mkRat (-792171) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 811 (1, 3, 4) true, [((mkRat (692651) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 43 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 808 (3, 5, 7) false, [((mkRat (-218713) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 830 (3, 4, 6) true, [((mkRat (-168689) 200000), []), (1, [2, 3]), (-1, [2, 6]), (-1, [3, 7]), (1, [6]), (1, [7])]⟩,
    ⟨.endpoint 798 (0, 2, 6) true, [((mkRat (-393041) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 809 (3, 6, 7) false, [((mkRat (-5643) 12500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 777 (4, 6, 8) true, [((mkRat (-29503) 125000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 817 (4, 8, 9) false, [((mkRat (-50931) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 810 (1, 4, 9) false, [((mkRat (-238639) 1000000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 794 (4, 7, 9) false, [((mkRat (-81149) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 38 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 829 (3, 8, 9) true, [((mkRat (31339) 250000), []), (1, [2, 10]), (-1, [2, 12]), (-1, [10, 13]), (-1, [11]), (1, [11, 12]), (1, [13])]⟩,
    ⟨.endpoint 39 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 820 (0, 3, 5) true, [((mkRat (-103759) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 814 (0, 3, 5) true, [((mkRat (262093) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 16 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 17 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 26 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 826 (0, 3, 6) true, [((mkRat (302521) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 816 (0, 3, 9) true, [((mkRat (57769) 200000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 827 (0, 4, 6) false, [((mkRat (-139041) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 801 (0, 4, 9) false, [((mkRat (-11364) 15625), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 805 (0, 7, 9) false, [((mkRat (-50163) 125000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 47 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 30 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 825 (2, 5, 6) false, [((mkRat (-119599) 1000000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 819 (2, 3, 5) true, [((mkRat (-118619) 1000000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩],
    [⟨0, 2, true, ((mkRat (106321) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (650031) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (216357) 250000))⟩,
    ⟨3, 2, false, ((mkRat (2786) 15625))⟩,
    ⟨3, 9, true, ((mkRat (410281) 500000))⟩,
    ⟨4, 11, true, ((mkRat (89791) 100000))⟩,
    ⟨5, 0, true, ((mkRat (644281) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (694373) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (103951) 1000000))⟩,
    ⟨8, 1, false, ((mkRat (86393) 100000))⟩,
    ⟨9, 1, false, ((mkRat (401809) 500000))⟩,
    ⟨10, 3, false, ((mkRat (299683) 1000000))⟩,
    ⟨11, 10, false, ((mkRat (35193) 40000))⟩,
    ⟨12, 3, false, ((mkRat (3488) 15625))⟩,
    ⟨12, 8, true, ((mkRat (896711) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (189453) 250000))⟩,
    ⟨14, 0, false, ((mkRat (430577) 500000))⟩,
    ⟨15, 9, false, ((mkRat (110017) 125000))⟩,
    ⟨15, 11, true, ((mkRat (188339) 200000))⟩,
    ⟨16, 4, false, ((mkRat (236791) 500000))⟩,
    ⟨16, 5, false, ((mkRat (395619) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (108679) 250000))⟩,
    ⟨18, 7, true, ((mkRat (92423) 200000))⟩,
    ⟨19, 7, true, ((mkRat (489089) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (83321) 200000))⟩,
    ⟨21, 7, false, ((mkRat (173949) 250000))⟩,
    ⟨22, 13, false, ((mkRat (474853) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (172923) 500000))⟩,
    ⟨24, 0, false, ((mkRat (106931) 125000))⟩,
    ⟨25, 13, false, ((mkRat (231353) 500000))⟩,
    ⟨26, 12, false, ((mkRat (863727) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (745563) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (314801) 1000000))⟩,
    ⟨29, 5, true, ((mkRat (9689) 40000))⟩,
    ⟨30, 5, false, ((mkRat (67921) 200000))⟩,
    ⟨31, 4, true, ((mkRat (88113) 250000))⟩,
    ⟨31, 5, false, ((mkRat (322969) 1000000))⟩,
    ⟨32, 5, true, ((mkRat (124399) 500000))⟩,
    ⟨33, 7, true, ((mkRat (128291) 250000))⟩,
    ⟨34, 7, false, ((mkRat (27173) 40000))⟩,
    ⟨35, 13, false, ((mkRat (442851) 1000000))⟩,
    ⟨36, 6, true, ((mkRat (13257) 40000))⟩,
    ⟨37, 12, true, ((mkRat (763247) 1000000))⟩,
    ⟨38, 9, true, ((mkRat (102959) 125000))⟩,
    ⟨38, 12, true, ((mkRat (161663) 200000))⟩,
    ⟨38, 13, false, ((mkRat (400233) 1000000))⟩,
    ⟨39, 0, true, ((mkRat (650031) 1000000))⟩,
    ⟨40, 0, false, ((mkRat (815923) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (57863) 500000))⟩,
    ⟨1, 1, true, ((mkRat (162517) 250000))⟩,
    ⟨3, 2, false, ((mkRat (20581) 125000))⟩,
    ⟨3, 9, true, ((mkRat (836267) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (113981) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (790203) 1000000))⟩,
    ⟨11, 10, false, ((mkRat (439169) 500000))⟩,
    ⟨12, 3, false, ((mkRat (213623) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (182773) 200000))⟩,
    ⟨13, 10, true, ((mkRat (193699) 250000))⟩,
    ⟨15, 9, false, ((mkRat (87833) 100000))⟩,
    ⟨15, 11, true, ((mkRat (479903) 500000))⟩,
    ⟨16, 0, true, ((mkRat (132313) 200000))⟩,
    ⟨16, 1, true, ((mkRat (671057) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (85281) 200000))⟩,
    ⟨18, 7, true, ((mkRat (521277) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (408029) 1000000))⟩,
    ⟨41, 8, true, ((mkRat (461599) 500000))⟩,
    ⟨41, 10, false, ((mkRat (218591) 250000))⟩,
    ⟨23, 12, true, ((mkRat (410051) 500000))⟩,
    ⟨23, 13, true, ((mkRat (178347) 500000))⟩,
    ⟨42, 1, false, ((mkRat (149259) 200000))⟩,
    ⟨26, 12, false, ((mkRat (860593) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (339581) 1000000))⟩,
    ⟨31, 4, true, ((mkRat (36739) 100000))⟩,
    ⟨31, 5, false, ((mkRat (60989) 200000))⟩,
    ⟨32, 5, true, ((mkRat (130169) 500000))⟩,
    ⟨33, 7, true, ((mkRat (265923) 500000))⟩,
    ⟨34, 7, false, ((mkRat (21007) 31250))⟩,
    ⟨38, 8, false, ((mkRat (248519) 250000))⟩,
    ⟨38, 9, true, ((mkRat (848953) 1000000))⟩,
    ⟨38, 12, true, ((mkRat (831809) 1000000))⟩,
    ⟨38, 13, false, ((mkRat (384079) 1000000))⟩,
    ⟨43, 7, true, ((mkRat (548059) 1000000))⟩,
    ⟨39, 0, true, ((mkRat (671057) 1000000))⟩,
    ⟨40, 0, false, ((mkRat (195209) 250000))⟩,
    ⟨0, 2, true, ((mkRat (24923) 200000))⟩,
    ⟨3, 2, false, ((mkRat (9873) 62500))⟩,
    ⟨7, 3, true, ((mkRat (119103) 1000000))⟩,
    ⟨11, 10, false, ((mkRat (870047) 1000000))⟩,
    ⟨12, 3, false, ((mkRat (3056) 15625))⟩,
    ⟨12, 8, true, ((mkRat (37129) 40000))⟩,
    ⟨13, 10, true, ((mkRat (196657) 250000))⟩,
    ⟨15, 9, false, ((mkRat (219039) 250000))⟩,
    ⟨15, 11, true, ((mkRat (974753) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (11847) 15625))⟩,
    ⟨16, 1, true, ((mkRat (364911) 500000))⟩,
    ⟨16, 4, false, ((mkRat (378371) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (271827) 1000000))⟩,
    ⟨44, 2, true, ((mkRat (2493) 20000))⟩,
    ⟨20, 6, false, ((mkRat (395949) 1000000))⟩,
    ⟨41, 8, true, ((mkRat (939891) 1000000))⟩,
    ⟨41, 10, false, ((mkRat (427471) 500000))⟩,
    ⟨23, 2, false, ((mkRat (71429) 500000))⟩,
    ⟨23, 3, false, ((mkRat (85571) 500000))⟩,
    ⟨23, 12, true, ((mkRat (84517) 100000))⟩,
    ⟨23, 13, true, ((mkRat (368753) 1000000))⟩],
    [((mkRat (11847) 15625), (mkRat (195209) 250000)), ((mkRat (364911) 500000), (mkRat (149259) 200000)), ((mkRat (2493) 20000), (mkRat (71429) 500000)), ((mkRat (119103) 1000000), (mkRat (85571) 500000)), ((mkRat (36739) 100000), (mkRat (378371) 1000000)), ((mkRat (130169) 500000), (mkRat (271827) 1000000)), ((mkRat (339581) 1000000), (mkRat (395949) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (939891) 1000000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (219039) 250000)), ((mkRat (196657) 250000), (mkRat (427471) 500000)), ((mkRat (974753) 1000000), 1), ((mkRat (84517) 100000), (mkRat (860593) 1000000)), ((mkRat (368753) 1000000), (mkRat (384079) 1000000))]⟩⟩

def bittt_node_rpmpmmppmpEnd : CoordinateLeaf := ⟨bittt_node_rpmpmmppmpStage0, 42⟩

def bittt_node_rpmpmmppmpStage0Input : Box := [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]

def bittt_node_rpmpmmppmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmppmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmppmpStage0Facts1 : List SFact := bittt_node_rpmpmmppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts0
theorem bittt_node_rpmpmmppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts0 bittt_node_rpmpmmppmpStage0SignData1 = some bittt_node_rpmpmmppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmppmpStage0Facts2 : List SFact := bittt_node_rpmpmmppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts1
theorem bittt_node_rpmpmmppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts1 bittt_node_rpmpmmppmpStage0SignData2 = some bittt_node_rpmpmmppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmppmpStage0Facts3 : List SFact := bittt_node_rpmpmmppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts2
theorem bittt_node_rpmpmmppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts2 bittt_node_rpmpmmppmpStage0SignData3 = some bittt_node_rpmpmmppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmppmpStage0Facts4 : List SFact := bittt_node_rpmpmmppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts3
theorem bittt_node_rpmpmmppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts3 bittt_node_rpmpmmppmpStage0SignData4 = some bittt_node_rpmpmmppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmppmpStage0Facts5 : List SFact := bittt_node_rpmpmmppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts4
theorem bittt_node_rpmpmmppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts4 bittt_node_rpmpmmppmpStage0SignData5 = some bittt_node_rpmpmmppmpStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0SignData6 : List SignStep := (bittt_node_rpmpmmppmpStage0.signs.drop 40).take 4
def bittt_node_rpmpmmppmpStage0Facts6 : List SFact := bittt_node_rpmpmmppmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmpStage0Facts5
theorem bittt_node_rpmpmmppmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts5 bittt_node_rpmpmmppmpStage0SignData6 = some bittt_node_rpmpmmppmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts0 bittt_node_rpmpmmppmpStage0.signs = some bittt_node_rpmpmmppmpStage0Facts6 := by
  let chunks := bittt_node_rpmpmmppmpStage0SignData1 ++ (bittt_node_rpmpmmppmpStage0SignData2 ++ (bittt_node_rpmpmmppmpStage0SignData3 ++ (bittt_node_rpmpmmppmpStage0SignData4 ++ (bittt_node_rpmpmmppmpStage0SignData5 ++ (bittt_node_rpmpmmppmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts0 steps = some bittt_node_rpmpmmppmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmppmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmppmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmppmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmppmpStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmppmpStage0Signs5_checked (bittt_node_rpmpmmppmpStage0Signs6_checked))))))

theorem bittt_node_rpmpmmppmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Seeds_checked : bittt_node_rpmpmmppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmpStage0Seeds0_checked, bittt_node_rpmpmmppmpStage0Seeds1_checked, bittt_node_rpmpmmppmpStage0Seeds2_checked, bittt_node_rpmpmmppmpStage0Seeds3_checked, bittt_node_rpmpmmppmpStage0Seeds4_checked, bittt_node_rpmpmmppmpStage0Seeds5_checked, bittt_node_rpmpmmppmpStage0Seeds6_checked, bittt_node_rpmpmmppmpStage0Seeds7_checked, bittt_node_rpmpmmppmpStage0Seeds8_checked]

def bittt_node_rpmpmmppmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (288149) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (94062495113) 500000000000))⟩,
    ⟨17, true, ((mkRat (238679291531) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (288149) 500000))⟩,
    ⟨25, true, ((mkRat (68561884911) 500000000000))⟩,
    ⟨28, true, ((mkRat (25751011683) 50000000000))⟩,
    ⟨34, true, ((mkRat (186155966063) 200000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (694949474427) 1000000000000))⟩,
    ⟨39, true, ((mkRat (149701738189) 1000000000000))⟩,
    ⟨47, true, ((mkRat (111707456713) 200000000000))⟩,
    ⟨48, true, ((mkRat (370643) 1000000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (164783278569) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (148881689767) 250000000000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (4674444253) 50000000000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (195640039067) 250000000000))⟩,
    ⟨13, false, ((mkRat (223663) 250000))⟩,
    ⟨23, false, ((mkRat (197541656433) 1000000000000))⟩,
    ⟨24, false, ((mkRat (874709) 1000000))⟩,
    ⟨27, false, ((mkRat (769907490583) 1000000000000))⟩,
    ⟨34, false, ((mkRat (247255488891) 250000000000))⟩,
    ⟨37, false, ((mkRat (792518545359) 1000000000000))⟩,
    ⟨38, false, ((mkRat (232082833207) 250000000000))⟩,
    ⟨39, false, ((mkRat (16137242459) 40000000000))⟩,
    ⟨47, false, ((mkRat (45947788561) 50000000000))⟩,
    ⟨48, false, ((mkRat (19680849323) 25000000000))⟩,
    ⟨49, false, ((mkRat (207034663407) 250000000000))⟩,
    ⟨79, false, ((mkRat (59348664213) 125000000000))⟩,
    ⟨137, false, ((mkRat (193587) 250000))⟩,
    ⟨138, false, ((mkRat (837672517411) 1000000000000))⟩,
    ⟨189, false, ((mkRat (114967706793) 200000000000))⟩,
    ⟨248, false, ((mkRat (155241) 200000))⟩,
    ⟨345, false, ((mkRat (513054876279) 1000000000000))⟩,
    ⟨347, false, ((mkRat (43376845503) 62500000000))⟩,
    ⟨348, false, ((mkRat (138810447801) 200000000000))⟩,
    ⟨358, false, ((mkRat (586412386543) 1000000000000))⟩,
    ⟨389, false, ((mkRat (207835292081) 1000000000000))⟩,
    ⟨458, false, ((mkRat (118303111701) 200000000000))⟩,
    ⟨489, false, ((mkRat (508053) 1000000))⟩,
    ⟨368, true, ((mkRat (4367) 15625))⟩,
    ⟨35, true, ((mkRat (165261) 1000000))⟩,
    ⟨45, true, ((mkRat (122671) 500000))⟩,
    ⟨137, true, ((mkRat (72069) 125000))⟩,
    ⟨234, true, ((mkRat (59001) 250000))⟩,
    ⟨348, true, ((mkRat (374767) 1000000))⟩,
    ⟨39, true, ((mkRat (2723) 12500))⟩,
    ⟨139, true, ((mkRat (130377) 1000000))⟩,
    ⟨46, true, ((mkRat (26649) 125000))⟩,
    ⟨468, true, ((mkRat (59253) 500000))⟩,
    ⟨78, true, ((mkRat (1049) 6250))⟩,
    ⟨178, true, ((mkRat (52727) 500000))⟩,
    ⟨489, true, ((mkRat (112149) 500000))⟩,
    ⟨129, true, ((mkRat (200343) 1000000))⟩,
    ⟨58, true, ((mkRat (2569) 20000))⟩,
    ⟨35, true, ((mkRat (171847) 1000000))⟩,
    ⟨356, true, ((mkRat (16279) 125000))⟩,
    ⟨579, true, ((mkRat (63869) 500000))⟩,
    ⟨236, true, ((mkRat (22779) 200000))⟩,
    ⟨689, true, ((mkRat (134867) 1000000))⟩,
    ⟨479, true, ((mkRat (3797) 15625))⟩,
    ⟨36, true, ((mkRat (395079) 1000000))⟩,
    ⟨48, true, ((mkRat (212349) 500000))⟩,
    ⟨79, true, ((mkRat (156869) 500000))⟩,
    ⟨347, true, ((mkRat (26813) 62500))⟩,
    ⟨348, true, ((mkRat (205149) 500000))⟩,
    ⟨357, true, ((mkRat (156869) 500000))⟩,
    ⟨368, true, ((mkRat (320867) 1000000))⟩,
    ⟨458, true, ((mkRat (152253) 500000))⟩,
    ⟨67, true, ((mkRat (18689) 125000))⟩,
    ⟨345, true, ((mkRat (65221) 200000))⟩,
    ⟨356, true, ((mkRat (66961) 500000))⟩,
    ⟨359, true, ((mkRat (22877) 200000))⟩,
    ⟨678, true, ((mkRat (100037) 1000000))⟩,
    ⟨568, true, ((mkRat (24253) 200000))⟩,
    ⟨39, false, ((mkRat (385781) 1000000))⟩,
    ⟨489, true, ((mkRat (128767) 500000))⟩,
    ⟨689, true, ((mkRat (185141) 1000000))⟩,
    ⟨579, true, ((mkRat (33247) 250000))⟩,
    ⟨236, true, ((mkRat (70589) 500000))⟩,
    ⟨678, true, ((mkRat (25351) 250000))⟩,
    ⟨35, true, ((mkRat (178607) 1000000))⟩,
    ⟨345, false, ((mkRat (499321) 1000000))⟩,
    ⟨46, true, ((mkRat (13691) 62500))⟩,
    ⟨368, false, ((mkRat (108947) 200000))⟩,
    ⟨468, true, ((mkRat (66567) 500000))⟩,
    ⟨29, true, ((mkRat (53577) 250000))⟩,
    ⟨479, false, ((mkRat (19823) 40000))⟩,
    ⟨79, false, ((mkRat (467733) 1000000))⟩,
    ⟨139, true, ((mkRat (3359) 25000))⟩,
    ⟨36, true, ((mkRat (103497) 250000))⟩,
    ⟨48, true, ((mkRat (44519) 100000))⟩,
    ⟨79, true, ((mkRat (79747) 250000))⟩,
    ⟨348, true, ((mkRat (221767) 500000))⟩,
    ⟨368, true, ((mkRat (371141) 1000000))⟩,
    ⟨458, true, ((mkRat (347399) 1000000))⟩,
    ⟨35, true, ((mkRat (90651) 500000))⟩,
    ⟨45, true, ((mkRat (249043) 1000000))⟩,
    ⟨234, true, ((mkRat (123401) 500000))⟩,
    ⟨46, true, ((mkRat (43949) 200000))⟩,
    ⟨468, true, ((mkRat (147313) 1000000))⟩,
    ⟨58, true, ((mkRat (65317) 500000))⟩,
    ⟨489, true, ((mkRat (3297) 12500))⟩,
    ⟨67, true, ((mkRat (152407) 1000000))⟩,
    ⟨89, true, ((mkRat (15369) 40000))⟩,
    ⟨579, true, ((mkRat (154263) 1000000))⟩,
    ⟨589, true, ((mkRat (90339) 500000))⟩,
    ⟨689, true, ((mkRat (18817) 100000))⟩,
    ⟨479, true, ((mkRat (36281) 125000))⟩,
    ⟨47, true, ((mkRat (567269) 1000000))⟩,
    ⟨38, true, ((mkRat (139013) 200000))⟩,
    ⟨48, true, ((mkRat (230029) 500000))⟩,
    ⟨79, true, ((mkRat (340263) 1000000))⟩,
    ⟨89, true, ((mkRat (50539) 125000))⟩,
    ⟨347, true, ((mkRat (59531) 125000))⟩,
    ⟨348, true, ((mkRat (2811) 6250))⟩,
    ⟨357, true, ((mkRat (22603) 62500))⟩,
    ⟨368, true, ((mkRat (37417) 100000))⟩,
    ⟨458, true, ((mkRat (180789) 500000))⟩,
    ⟨345, true, ((mkRat (10429) 31250))⟩,
    ⟨356, true, ((mkRat (17841) 125000))⟩,
    ⟨359, true, ((mkRat (115083) 1000000))⟩,
    ⟨568, true, ((mkRat (127917) 1000000))⟩,
    ⟨39, false, ((mkRat (44907) 125000))⟩,
    ⟨489, true, ((mkRat (144623) 500000))⟩,
    ⟨689, true, ((mkRat (54007) 250000))⟩,
    ⟨235, true, ((mkRat (110271) 1000000))⟩,
    ⟨236, true, ((mkRat (28963) 200000))⟩,
    ⟨45, true, ((mkRat (250779) 1000000))⟩,
    ⟨345, false, ((mkRat (482541) 1000000))⟩,
    ⟨358, false, ((mkRat (291001) 500000))⟩,
    ⟨46, true, ((mkRat (227721) 1000000))⟩,
    ⟨356, false, ((mkRat (296541) 1000000))⟩,
    ⟨368, false, ((mkRat (538693) 1000000))⟩,
    ⟨468, true, ((mkRat (9773) 62500))⟩,
    ⟨39, true, ((mkRat (3404) 15625))⟩,
    ⟨79, false, ((mkRat (463591) 1000000))⟩,
    ⟨139, true, ((mkRat (135867) 1000000))⟩,
    ⟨36, true, ((mkRat (212077) 500000))⟩,
    ⟨38, true, ((mkRat (22349) 31250))⟩,
    ⟨48, true, ((mkRat (477089) 1000000))⟩,
    ⟨348, true, ((mkRat (237623) 500000))⟩,
    ⟨368, true, ((mkRat (100507) 250000))⟩,
    ⟨35, true, ((mkRat (7317) 40000))⟩,
    ⟨45, true, ((mkRat (12651) 50000))⟩,
    ⟨234, true, ((mkRat (4141) 15625))⟩,
    ⟨39, true, ((mkRat (220549) 1000000))⟩,
    ⟨389, false, ((mkRat (196429) 1000000))⟩,
    ⟨46, true, ((mkRat (228153) 1000000))⟩,
    ⟨468, true, ((mkRat (166199) 1000000))⟩,
    ⟨78, true, ((mkRat (42577) 250000))⟩,
    ⟨58, true, ((mkRat (26171) 200000))⟩,
    ⟨489, true, ((mkRat (72649) 250000))⟩,
    ⟨569, true, ((mkRat (96181) 1000000))⟩,
    ⟨245, true, ((mkRat (7549) 50000))⟩,
    ⟨257, true, ((mkRat (11761) 50000))⟩,
    ⟨579, true, ((mkRat (168343) 1000000))⟩,
    ⟨589, true, ((mkRat (193421) 1000000))⟩,
    ⟨479, true, ((mkRat (9851) 31250))⟩,
    ⟨27, true, ((mkRat (465343) 1000000))⟩,
    ⟨47, true, ((mkRat (614509) 1000000))⟩,
    ⟨38, true, ((mkRat (717861) 1000000))⟩,
    ⟨48, true, ((mkRat (60919) 125000))⟩,
    ⟨69, true, ((mkRat (282181) 1000000))⟩,
    ⟨79, true, ((mkRat (354343) 1000000))⟩,
    ⟨89, true, ((mkRat (104319) 250000))⟩,
    ⟨347, true, ((mkRat (31327) 62500))⟩,
    ⟨348, true, ((mkRat (119149) 250000))⟩,
    ⟨357, true, ((mkRat (188213) 500000))⟩,
    ⟨458, true, ((mkRat (96779) 250000))⟩,
    ⟨459, true, ((mkRat (282181) 1000000))⟩,
    ⟨67, true, ((mkRat (30861) 200000))⟩,
    ⟨345, true, ((mkRat (346591) 1000000))⟩,
    ⟨356, true, ((mkRat (14481) 100000))⟩,
    ⟨359, true, ((mkRat (115669) 1000000))⟩,
    ⟨568, true, ((mkRat (131203) 1000000))⟩,
    ⟨39, false, ((mkRat (43147) 125000))⟩,
    ⟨489, true, ((mkRat (62157) 200000))⟩,
    ⟨689, true, ((mkRat (58377) 250000))⟩,
    ⟨235, true, ((mkRat (56159) 500000))⟩,
    ⟨236, true, ((mkRat (30323) 200000))⟩,
    ⟨678, true, ((mkRat (101681) 1000000))⟩,
    ⟨35, true, ((mkRat (36693) 200000))⟩,
    ⟨45, true, ((mkRat (262497) 1000000))⟩,
    ⟨345, false, ((mkRat (118251) 250000))⟩,
    ⟨358, false, ((mkRat (576619) 1000000))⟩,
    ⟨46, true, ((mkRat (29327) 125000))⟩,
    ⟨356, false, ((mkRat (71751) 250000))⟩,
    ⟨368, false, ((mkRat (267251) 500000))⟩,
    ⟨468, true, ((mkRat (169819) 1000000))⟩,
    ⟨39, true, ((mkRat (22091) 100000))⟩,
    ⟨79, false, ((mkRat (115063) 250000))⟩,
    ⟨139, true, ((mkRat (136933) 1000000))⟩,
    ⟨36, true, ((mkRat (86649) 200000))⟩,
    ⟨38, true, ((mkRat (365593) 500000))⟩,
    ⟨48, true, ((mkRat (99487) 200000))⟩,
    ⟨348, true, ((mkRat (99357) 200000))⟩,
    ⟨368, true, ((mkRat (104877) 250000))⟩,
    ⟨25, true, ((mkRat (34333) 250000))⟩,
    ⟨35, true, ((mkRat (184869) 1000000))⟩,
    ⟨45, true, ((mkRat (264401) 1000000))⟩,
    ⟨123, true, ((mkRat (48041) 250000))⟩,
    ⟨234, true, ((mkRat (137917) 500000))⟩,
    ⟨39, true, ((mkRat (27837) 125000))⟩,
    ⟨389, false, ((mkRat (18433) 100000))⟩,
    ⟨46, true, ((mkRat (234991) 1000000))⟩,
    ⟨468, true, ((mkRat (3569) 20000))⟩,
    ⟨78, true, ((mkRat (36363) 200000))⟩,
    ⟨58, true, ((mkRat (1639) 12500))⟩,
    ⟨67, true, ((mkRat (156703) 1000000))⟩,
    ⟨135, true, ((mkRat (88341) 500000))⟩,
    ⟨489, true, ((mkRat (78891) 250000))⟩,
    ⟨569, true, ((mkRat (9853) 100000))⟩,
    ⟨89, true, ((mkRat (418941) 1000000))⟩,
    ⟨245, true, ((mkRat (75629) 500000))⟩,
    ⟨257, true, ((mkRat (61381) 250000))⟩,
    ⟨579, true, ((mkRat (45013) 250000))⟩,
    ⟨589, true, ((mkRat (6433) 31250))⟩,
    ⟨156, true, ((mkRat (47021) 500000))⟩,
    ⟨479, true, ((mkRat (3327) 10000))⟩,
    ⟨27, true, ((mkRat (29741) 62500))⟩,
    ⟨47, true, ((mkRat (639493) 1000000))⟩,
    ⟨38, true, ((mkRat (734637) 1000000))⟩,
    ⟨48, true, ((mkRat (506441) 1000000))⟩,
    ⟨69, true, ((mkRat (28453) 100000))⟩,
    ⟨79, true, ((mkRat (91513) 250000))⟩,
    ⟨89, true, ((mkRat (53747) 125000))⟩,
    ⟨158, true, ((mkRat (63649) 200000))⟩,
    ⟨347, true, ((mkRat (5187) 10000))⟩,
    ⟨348, true, ((mkRat (125391) 250000))⟩,
    ⟨357, true, ((mkRat (388721) 1000000))⟩,
    ⟨358, true, ((mkRat (16581) 40000))⟩,
    ⟨458, true, ((mkRat (402653) 1000000))⟩,
    ⟨459, true, ((mkRat (28453) 100000))⟩,
    ⟨345, true, ((mkRat (354223) 1000000))⟩,
    ⟨356, true, ((mkRat (5901) 40000))⟩,
    ⟨359, true, ((mkRat (58061) 500000))⟩,
    ⟨568, true, ((mkRat (133339) 1000000))⟩,
    ⟨39, false, ((mkRat (333467) 1000000))⟩,
    ⟨489, true, ((mkRat (13209) 40000))⟩,
    ⟨689, true, ((mkRat (30781) 125000))⟩,
    ⟨145, true, ((mkRat (119271) 1000000))⟩,
    ⟨235, true, ((mkRat (28383) 250000))⟩,
    ⟨236, true, ((mkRat (155817) 1000000))⟩,
    ⟨678, true, ((mkRat (102973) 1000000))⟩,
    ⟨25, true, ((mkRat (2179) 15625))⟩,
    ⟨35, true, ((mkRat (18523) 100000))⟩,
    ⟨45, true, ((mkRat (269449) 1000000))⟩,
    ⟨345, false, ((mkRat (46573) 100000))⟩,
    ⟨358, false, ((mkRat (571623) 1000000))⟩,
    ⟨46, true, ((mkRat (239669) 1000000))⟩,
    ⟨356, false, ((mkRat (27973) 100000))⟩,
    ⟨368, false, ((mkRat (132753) 250000))⟩,
    ⟨468, true, ((mkRat (180559) 1000000))⟩,
    ⟨39, true, ((mkRat (111579) 500000))⟩,
    ⟨159, true, ((mkRat (2707) 15625))⟩,
    ⟨79, false, ((mkRat (455633) 1000000))⟩,
    ⟨89, false, ((mkRat (586873) 1000000))⟩,
    ⟨139, true, ((mkRat (137833) 1000000))⟩,
    ⟨36, true, ((mkRat (43967) 100000))⟩,
    ⟨19, true, ((mkRat (113593) 250000))⟩,
    ⟨27, true, ((mkRat (23899) 50000))⟩,
    ⟨38, true, ((mkRat (373067) 500000))⟩,
    ⟨48, true, ((mkRat (128307) 250000))⟩,
    ⟨348, true, ((mkRat (20649) 40000))⟩,
    ⟨358, true, ((mkRat (207489) 500000))⟩,
    ⟨368, true, ((mkRat (54031) 125000))⟩,
    ⟨15, true, ((mkRat (190177) 1000000))⟩,
    ⟨25, true, ((mkRat (17663) 125000))⟩,
    ⟨35, true, ((mkRat (93601) 500000))⟩,
    ⟨45, true, ((mkRat (272181) 1000000))⟩,
    ⟨123, true, ((mkRat (99581) 500000))⟩,
    ⟨234, true, ((mkRat (3569) 12500))⟩,
    ⟨379, false, ((mkRat (89653) 500000))⟩,
    ⟨39, true, ((mkRat (224699) 1000000))⟩,
    ⟨389, false, ((mkRat (34821) 200000))⟩,
    ⟨46, true, ((mkRat (48043) 200000))⟩,
    ⟨468, true, ((mkRat (188037) 1000000))⟩,
    ⟨78, true, ((mkRat (188701) 1000000))⟩,
    ⟨379, true, ((mkRat (46807) 500000))⟩,
    ⟨158, true, ((mkRat (10053) 31250))⟩,
    ⟨58, true, ((mkRat (32921) 250000))⟩,
    ⟨67, true, ((mkRat (32121) 200000))⟩,
    ⟨135, true, ((mkRat (4457) 25000))⟩,
    ⟨489, true, ((mkRat (167811) 500000))⟩,
    ⟨569, true, ((mkRat (20517) 200000))⟩,
    ⟨89, true, ((mkRat (53859) 125000))⟩,
    ⟨245, true, ((mkRat (152623) 1000000))⟩,
    ⟨257, true, ((mkRat (63653) 250000))⟩,
    ⟨258, true, ((mkRat (24781) 100000))⟩,
    ⟨579, true, ((mkRat (94311) 500000))⟩,
    ⟨589, true, ((mkRat (215243) 1000000))⟩,
    ⟨479, true, ((mkRat (348553) 1000000))⟩,
    ⟨19, true, ((mkRat (18257) 40000))⟩,
    ⟨27, true, ((mkRat (122229) 250000))⟩,
    ⟨28, true, ((mkRat (260399) 500000))⟩,
    ⟨47, true, ((mkRat (656961) 1000000))⟩,
    ⟨38, true, ((mkRat (748571) 1000000))⟩,
    ⟨48, true, ((mkRat (130313) 250000))⟩,
    ⟨69, true, ((mkRat (57717) 200000))⟩,
    ⟨79, true, ((mkRat (187311) 500000))⟩,
    ⟨89, true, ((mkRat (439927) 1000000))⟩,
    ⟨347, true, ((mkRat (535167) 1000000))⟩,
    ⟨348, true, ((mkRat (260811) 500000))⟩,
    ⟨357, true, ((mkRat (199179) 500000))⟩,
    ⟨358, true, ((mkRat (84873) 200000))⟩,
    ⟨458, true, ((mkRat (51797) 125000))⟩,
    ⟨459, true, ((mkRat (57717) 200000))⟩,
    ⟨345, true, ((mkRat (179021) 500000))⟩,
    ⟨356, true, ((mkRat (18683) 125000))⟩,
    ⟨359, true, ((mkRat (58373) 500000))⟩,
    ⟨58, true, ((mkRat (2069) 15625))⟩,
    ⟨568, true, ((mkRat (27033) 200000))⟩,
    ⟨39, false, ((mkRat (324283) 1000000))⟩,
    ⟨489, true, ((mkRat (173097) 500000))⟩,
    ⟨689, true, ((mkRat (256189) 1000000))⟩,
    ⟨145, true, ((mkRat (11953) 100000))⟩,
    ⟨235, true, ((mkRat (5731) 50000))⟩,
    ⟨236, true, ((mkRat (20011) 125000))⟩,
    ⟨678, true, ((mkRat (103747) 1000000))⟩,
    ⟨15, true, ((mkRat (47649) 250000))⟩,
    ⟨25, true, ((mkRat (8971) 62500))⟩,
    ⟨35, true, ((mkRat (187517) 1000000))⟩,
    ⟨45, true, ((mkRat (137873) 500000))⟩,
    ⟨345, false, ((mkRat (57133) 125000))⟩,
    ⟨357, false, ((mkRat (505593) 1000000))⟩,
    ⟨358, false, ((mkRat (3537) 6250))⟩,
    ⟨256, true, ((mkRat (112587) 1000000))⟩,
    ⟨46, true, ((mkRat (122747) 500000))⟩,
    ⟨356, false, ((mkRat (33883) 125000))⟩,
    ⟨367, false, ((mkRat (64309) 125000))⟩,
    ⟨368, false, ((mkRat (526761) 1000000))⟩,
    ⟨468, true, ((mkRat (190449) 1000000))⟩,
    ⟨29, true, ((mkRat (107541) 500000))⟩,
    ⟨39, true, ((mkRat (9001) 40000))⟩,
    ⟨159, true, ((mkRat (175923) 1000000))⟩,
    ⟨79, false, ((mkRat (45101) 100000))⟩,
    ⟨89, false, ((mkRat (292059) 500000))⟩,
    ⟨139, true, ((mkRat (27789) 200000))⟩,
    ⟨36, true, ((mkRat (445567) 1000000))⟩,
    ⟨19, true, ((mkRat (459519) 1000000))⟩,
    ⟨27, true, ((mkRat (122787) 250000))⟩,
    ⟨38, true, ((mkRat (11843) 15625))⟩,
    ⟨48, true, ((mkRat (528943) 1000000))⟩,
    ⟨89, true, ((mkRat (440659) 1000000))⟩,
    ⟨348, true, ((mkRat (266097) 500000))⟩,
    ⟨358, true, ((mkRat (424989) 1000000))⟩,
    ⟨368, true, ((mkRat (442189) 1000000))⟩,
    ⟨15, true, ((mkRat (193187) 1000000))⟩,
    ⟨25, true, ((mkRat (145627) 1000000))⟩,
    ⟨35, true, ((mkRat (94753) 500000))⟩,
    ⟨45, true, ((mkRat (278573) 1000000))⟩,
    ⟨123, true, ((mkRat (102561) 500000))⟩,
    ⟨234, true, ((mkRat (146803) 500000))⟩,
    ⟨379, false, ((mkRat (86229) 500000))⟩,
    ⟨39, true, ((mkRat (113141) 500000))⟩,
    ⟨389, false, ((mkRat (41519) 250000))⟩,
    ⟨46, true, ((mkRat (24607) 100000))⟩,
    ⟨468, true, ((mkRat (39617) 200000))⟩,
    ⟨78, true, ((mkRat (193587) 1000000))⟩,
    ⟨379, true, ((mkRat (11959) 125000))⟩,
    ⟨158, true, ((mkRat (10337) 31250))⟩,
    ⟨58, true, ((mkRat (1687) 12500))⟩,
    ⟨67, true, ((mkRat (82193) 500000))⟩,
    ⟨135, true, ((mkRat (7187) 40000))⟩,
    ⟨489, true, ((mkRat (21961) 62500))⟩,
    ⟨569, true, ((mkRat (5289) 50000))⟩,
    ⟨245, true, ((mkRat (38521) 250000))⟩,
    ⟨257, true, ((mkRat (263057) 1000000))⟩,
    ⟨258, true, ((mkRat (257747) 1000000))⟩,
    ⟨579, true, ((mkRat (194687) 1000000))⟩,
    ⟨589, true, ((mkRat (222259) 1000000))⟩,
    ⟨156, true, ((mkRat (1181) 12500))⟩,
    ⟨479, true, ((mkRat (9063) 25000))⟩,
    ⟨19, true, ((mkRat (46211) 100000))⟩,
    ⟨24, true, ((mkRat (144571) 250000))⟩,
    ⟨26, true, ((mkRat (175607) 500000))⟩,
    ⟨27, true, ((mkRat (125421) 250000))⟩,
    ⟨28, true, ((mkRat (269167) 500000))⟩,
    ⟨47, true, ((mkRat (168357) 250000))⟩,
    ⟨49, true, ((mkRat (87437) 125000))⟩,
    ⟨37, true, ((mkRat (10884) 15625))⟩,
    ⟨38, true, ((mkRat (759941) 1000000))⟩,
    ⟨48, true, ((mkRat (107431) 200000))⟩,
    ⟨69, true, ((mkRat (14589) 50000))⟩,
    ⟨79, true, ((mkRat (380687) 1000000))⟩,
    ⟨89, true, ((mkRat (450219) 1000000))⟩,
    ⟨347, true, ((mkRat (68899) 125000))⟩,
    ⟨348, true, ((mkRat (16793) 31250))⟩,
    ⟨357, true, ((mkRat (81421) 200000))⟩,
    ⟨458, true, ((mkRat (341) 800))⟩,
    ⟨459, true, ((mkRat (14589) 50000))⟩,
    ⟨13, true, ((mkRat (144571) 250000))⟩,
    ⟨345, true, ((mkRat (360063) 1000000))⟩,
    ⟨356, true, ((mkRat (151461) 1000000))⟩,
    ⟨359, true, ((mkRat (117389) 1000000))⟩,
    ⟨58, true, ((mkRat (135467) 1000000))⟩,
    ⟨568, true, ((mkRat (68273) 500000))⟩,
    ⟨39, false, ((mkRat (988) 3125))⟩,
    ⟨349, false, ((mkRat (164507) 1000000))⟩,
    ⟨489, true, ((mkRat (180037) 500000))⟩,
    ⟨689, true, ((mkRat (263801) 1000000))⟩,
    ⟨235, true, ((mkRat (14441) 125000))⟩,
    ⟨236, true, ((mkRat (163679) 1000000))⟩,
    ⟨678, true, ((mkRat (20859) 200000))⟩,
    ⟨15, true, ((mkRat (96861) 500000))⟩,
    ⟨25, true, ((mkRat (147799) 1000000))⟩,
    ⟨35, true, ((mkRat (23787) 125000))⟩,
    ⟨45, true, ((mkRat (141551) 500000))⟩,
    ⟨56, true, ((mkRat (94063) 1000000))⟩,
    ⟨345, false, ((mkRat (448307) 1000000))⟩,
    ⟨357, false, ((mkRat (12531) 25000))⟩,
    ⟨358, false, ((mkRat (560549) 1000000))⟩,
    ⟨256, true, ((mkRat (113791) 1000000))⟩,
    ⟨46, true, ((mkRat (31477) 125000))⟩,
    ⟨356, false, ((mkRat (262307) 1000000))⟩,
    ⟨367, false, ((mkRat (255031) 500000))⟩,
    ⟨368, false, ((mkRat (522379) 1000000))⟩,
    ⟨468, true, ((mkRat (199901) 1000000))⟩,
    ⟨39, true, ((mkRat (226549) 1000000))⟩,
    ⟨29, true, ((mkRat (218253) 1000000))⟩,
    ⟨79, false, ((mkRat (223301) 500000))⟩,
    ⟨89, false, ((mkRat (58123) 100000))⟩,
    ⟨139, true, ((mkRat (14011) 100000))⟩,
    ⟨159, true, ((mkRat (179573) 1000000))⟩,
    ⟨679, false, ((mkRat (7747) 25000))⟩,
    ⟨36, true, ((mkRat (450791) 1000000))⟩,
    ⟨19, true, ((mkRat (93259) 200000))⟩,
    ⟨27, true, ((mkRat (31491) 62500))⟩,
    ⟨37, true, ((mkRat (175727) 250000))⟩,
    ⟨38, true, ((mkRat (96221) 125000))⟩,
    ⟨48, true, ((mkRat (544717) 1000000))⟩,
    ⟨69, true, ((mkRat (292843) 1000000))⟩,
    ⟨89, true, ((mkRat (225363) 500000))⟩,
    ⟨348, true, ((mkRat (273037) 500000))⟩,
    ⟨358, true, ((mkRat (54081) 125000))⟩,
    ⟨368, true, ((mkRat (449801) 1000000))⟩,
    ⟨15, true, ((mkRat (39301) 200000))⟩,
    ⟨25, true, ((mkRat (150371) 1000000))⟩,
    ⟨35, true, ((mkRat (193549) 1000000))⟩,
    ⟨67, true, ((mkRat (164421) 1000000))⟩,
    ⟨45, true, ((mkRat (35737) 125000))⟩,
    ⟨56, true, ((mkRat (4761) 50000))⟩,
    ⟨123, true, ((mkRat (211319) 1000000))⟩,
    ⟨234, true, ((mkRat (301149) 1000000))⟩,
    ⟨379, false, ((mkRat (165511) 1000000))⟩,
    ⟨39, true, ((mkRat (113933) 500000))⟩,
    ⟨389, false, ((mkRat (79419) 500000))⟩,
    ⟨46, true, ((mkRat (50479) 200000))⟩,
    ⟨468, true, ((mkRat (207887) 1000000))⟩,
    ⟨78, true, ((mkRat (24727) 125000))⟩,
    ⟨379, true, ((mkRat (97371) 1000000))⟩,
    ⟨135, true, ((mkRat (180313) 1000000))⟩,
    ⟨158, true, ((mkRat (170303) 500000))⟩,
    ⟨58, true, ((mkRat (17381) 125000))⟩,
    ⟨67, true, ((mkRat (168081) 1000000))⟩,
    ⟨135, true, ((mkRat (91031) 500000))⟩,
    ⟨489, true, ((mkRat (72909) 200000))⟩,
    ⟨569, true, ((mkRat (27141) 250000))⟩,
    ⟨245, true, ((mkRat (77829) 500000))⟩,
    ⟨257, true, ((mkRat (136547) 500000))⟩,
    ⟨258, true, ((mkRat (66951) 250000))⟩,
    ⟨579, true, ((mkRat (199167) 1000000))⟩,
    ⟨589, true, ((mkRat (114257) 500000))⟩,
    ⟨89, true, ((mkRat (453971) 1000000))⟩,
    ⟨156, true, ((mkRat (2387) 25000))⟩,
    ⟨479, true, ((mkRat (374311) 1000000))⟩,
    ⟨19, true, ((mkRat (234539) 500000))⟩,
    ⟨24, true, ((mkRat (23677) 40000))⟩,
    ⟨26, true, ((mkRat (179691) 500000))⟩,
    ⟨27, true, ((mkRat (103293) 200000))⟩,
    ⟨28, true, ((mkRat (557223) 1000000))⟩,
    ⟨47, true, ((mkRat (689453) 1000000))⟩,
    ⟨49, true, ((mkRat (707619) 1000000))⟩,
    ⟨37, true, ((mkRat (176481) 250000))⟩,
    ⟨38, true, ((mkRat (774837) 1000000))⟩,
    ⟨48, true, ((mkRat (276641) 500000))⟩,
    ⟨69, true, ((mkRat (18549) 62500))⟩,
    ⟨79, true, ((mkRat (385167) 1000000))⟩,
    ⟨89, true, ((mkRat (230281) 500000))⟩,
    ⟨347, true, ((mkRat (282341) 500000))⟩,
    ⟨348, true, ((mkRat (110109) 200000))⟩,
    ⟨357, true, ((mkRat (413927) 1000000))⟩,
    ⟨458, true, ((mkRat (437433) 1000000))⟩,
    ⟨459, true, ((mkRat (73641) 250000))⟩,
    ⟨134, true, ((mkRat (284493) 1000000))⟩,
    ⟨13, true, ((mkRat (23677) 40000))⟩,
    ⟨345, true, ((mkRat (9137) 25000))⟩,
    ⟨356, true, ((mkRat (38317) 250000))⟩,
    ⟨359, true, ((mkRat (118079) 1000000))⟩,
    ⟨578, true, ((mkRat (131733) 1000000))⟩,
    ⟨568, true, ((mkRat (34407) 250000))⟩,
    ⟨39, false, ((mkRat (309981) 1000000))⟩,
    ⟨349, false, ((mkRat (157101) 1000000))⟩,
    ⟨489, true, ((mkRat (4649) 12500))⟩,
    ⟨689, true, ((mkRat (134827) 500000))⟩,
    ⟨235, true, ((mkRat (931) 8000))⟩,
    ⟨236, true, ((mkRat (33519) 200000))⟩,
    ⟨678, true, ((mkRat (10477) 100000))⟩,
    ⟨15, true, ((mkRat (39417) 200000))⟩,
    ⟨25, true, ((mkRat (152997) 1000000))⟩,
    ⟨35, true, ((mkRat (194451) 1000000))⟩,
    ⟨45, true, ((mkRat (11637) 40000))⟩,
    ⟨56, true, ((mkRat (96803) 1000000))⟩,
    ⟨345, false, ((mkRat (440161) 1000000))⟩,
    ⟨357, false, ((mkRat (248459) 500000))⟩,
    ⟨358, false, ((mkRat (138853) 250000))⟩,
    ⟨359, false, ((mkRat (32121) 200000))⟩,
    ⟨457, false, ((mkRat (639429) 1000000))⟩,
    ⟨256, true, ((mkRat (57501) 500000))⟩,
    ⟨46, true, ((mkRat (258129) 1000000))⟩,
    ⟨356, false, ((mkRat (254161) 1000000))⟩,
    ⟨367, false, ((mkRat (31609) 62500))⟩,
    ⟨368, false, ((mkRat (129529) 250000))⟩,
    ⟨468, true, ((mkRat (104373) 500000))⟩,
    ⟨39, true, ((mkRat (45709) 200000))⟩,
    ⟨29, true, ((mkRat (224141) 1000000))⟩,
    ⟨79, false, ((mkRat (442333) 1000000))⟩,
    ⟨89, false, ((mkRat (289187) 500000))⟩,
    ⟨139, true, ((mkRat (141263) 1000000))⟩,
    ⟨159, true, ((mkRat (9227) 50000))⟩,
    ⟨679, false, ((mkRat (15269) 50000))⟩,
    ⟨36, true, ((mkRat (228511) 500000))⟩,
    ⟨467, false, ((mkRat (375499) 1000000))⟩,
    ⟨19, true, ((mkRat (3797) 8000))⟩,
    ⟨27, true, ((mkRat (519091) 1000000))⟩,
    ⟨37, true, ((mkRat (711083) 1000000))⟩,
    ⟨38, true, ((mkRat (782107) 1000000))⟩,
    ⟨48, true, ((mkRat (4479) 8000))⟩,
    ⟨69, true, ((mkRat (298367) 1000000))⟩,
    ⟨348, true, ((mkRat (3487) 6250))⟩,
    ⟨358, true, ((mkRat (439593) 1000000))⟩,
    ⟨368, true, ((mkRat (227827) 500000))⟩,
    ⟨17, true, ((mkRat (479499) 1000000))⟩,
    ⟨15, true, ((mkRat (200603) 1000000))⟩,
    ⟨25, true, ((mkRat (156263) 1000000))⟩,
    ⟨35, true, ((mkRat (39511) 200000))⟩,
    ⟨67, true, ((mkRat (168621) 1000000))⟩,
    ⟨45, true, ((mkRat (73433) 250000))⟩,
    ⟨56, true, ((mkRat (98183) 1000000))⟩,
    ⟨123, true, ((mkRat (219969) 1000000))⟩,
    ⟨234, true, ((mkRat (19197) 62500))⟩,
    ⟨379, false, ((mkRat (160087) 1000000))⟩,
    ⟨39, true, ((mkRat (229519) 1000000))⟩,
    ⟨389, false, ((mkRat (76499) 500000))⟩,
    ⟨46, true, ((mkRat (129361) 500000))⟩,
    ⟨356, true, ((mkRat (3083) 20000))⟩,
    ⟨468, true, ((mkRat (217087) 1000000))⟩,
    ⟨78, true, ((mkRat (3151) 15625))⟩,
    ⟨379, true, ((mkRat (49419) 500000))⟩,
    ⟨135, true, ((mkRat (185201) 1000000))⟩,
    ⟨158, true, ((mkRat (352289) 1000000))⟩,
    ⟨159, true, ((mkRat (185563) 1000000))⟩,
    ⟨58, true, ((mkRat (143927) 1000000))⟩,
    ⟨67, true, ((mkRat (171571) 1000000))⟩,
    ⟨489, true, ((mkRat (375721) 1000000))⟩,
    ⟨569, true, ((mkRat (111393) 1000000))⟩,
    ⟨245, true, ((mkRat (158543) 1000000))⟩,
    ⟨257, true, ((mkRat (71083) 250000))⟩,
    ⟨258, true, ((mkRat (139701) 500000))⟩,
    ⟨579, true, ((mkRat (12761) 62500))⟩,
    ⟨89, true, ((mkRat (468143) 1000000))⟩,
    ⟨589, true, ((mkRat (59131) 250000))⟩,
    ⟨156, true, ((mkRat (98397) 1000000))⟩,
    ⟨479, true, ((mkRat (24021) 62500))⟩,
    ⟨19, true, ((mkRat (239583) 500000))⟩,
    ⟨24, true, ((mkRat (304269) 500000))⟩,
    ⟨26, true, ((mkRat (46181) 125000))⟩,
    ⟨27, true, ((mkRat (106719) 200000))⟩,
    ⟨28, true, ((mkRat (72449) 125000))⟩,
    ⟨47, true, ((mkRat (702943) 1000000))⟩,
    ⟨49, true, ((mkRat (356899) 500000))⟩,
    ⟨37, true, ((mkRat (178381) 250000))⟩,
    ⟨38, true, ((mkRat (395331) 500000))⟩,
    ⟨48, true, ((mkRat (568809) 1000000))⟩,
    ⟨69, true, ((mkRat (18911) 62500))⟩,
    ⟨79, true, ((mkRat (12193) 31250))⟩,
    ⟨89, true, ((mkRat (473451) 1000000))⟩,
    ⟨347, true, ((mkRat (288087) 500000))⟩,
    ⟨348, true, ((mkRat (561721) 1000000))⟩,
    ⟨357, true, ((mkRat (421093) 1000000))⟩,
    ⟨134, true, ((mkRat (291899) 1000000))⟩,
    ⟨459, true, ((mkRat (9449) 31250))⟩,
    ⟨67, true, ((mkRat (34349) 200000))⟩,
    ⟨13, true, ((mkRat (304269) 500000))⟩,
    ⟨345, true, ((mkRat (185867) 500000))⟩,
    ⟨356, true, ((mkRat (77691) 500000))⟩,
    ⟨359, true, ((mkRat (118861) 1000000))⟩,
    ⟨578, true, ((mkRat (66921) 500000))⟩,
    ⟨568, true, ((mkRat (13849) 100000))⟩,
    ⟨39, false, ((mkRat (60701) 200000))⟩,
    ⟨349, false, ((mkRat (74853) 500000))⟩,
    ⟨489, true, ((mkRat (191551) 500000))⟩,
    ⟨689, true, ((mkRat (274951) 1000000))⟩,
    ⟨235, true, ((mkRat (117049) 1000000))⟩,
    ⟨678, true, ((mkRat (52601) 500000))⟩,
    ⟨15, true, ((mkRat (100779) 500000))⟩,
    ⟨25, true, ((mkRat (159313) 1000000))⟩,
    ⟨35, true, ((mkRat (198273) 1000000))⟩,
    ⟨45, true, ((mkRat (74467) 250000))⟩,
    ⟨56, true, ((mkRat (3989) 40000))⟩,
    ⟨345, false, ((mkRat (6757) 15625))⟩,
    ⟨357, false, ((mkRat (19717) 40000))⟩,
    ⟨358, false, ((mkRat (110117) 200000))⟩,
    ⟨359, false, ((mkRat (77551) 500000))⟩,
    ⟨457, false, ((mkRat (159183) 250000))⟩,
    ⟨458, false, ((mkRat (591177) 1000000))⟩,
    ⟨256, true, ((mkRat (29091) 250000))⟩,
    ⟨46, true, ((mkRat (132113) 500000))⟩,
    ⟨356, false, ((mkRat (15403) 62500))⟩,
    ⟨367, false, ((mkRat (501527) 1000000))⟩,
    ⟨368, false, ((mkRat (25697) 50000))⟩,
    ⟨39, true, ((mkRat (46133) 200000))⟩,
    ⟨29, true, ((mkRat (9243) 40000))⟩,
    ⟨79, false, ((mkRat (27383) 62500))⟩,
    ⟨89, false, ((mkRat (575531) 1000000))⟩,
    ⟨139, true, ((mkRat (142411) 1000000))⟩,
    ⟨159, true, ((mkRat (95389) 500000))⟩,
    ⟨389, false, ((mkRat (145989) 1000000))⟩,
    ⟨479, false, ((mkRat (493973) 1000000))⟩,
    ⟨679, false, ((mkRat (300983) 1000000))⟩,
    ⟨36, true, ((mkRat (463061) 1000000))⟩,
    ⟨467, false, ((mkRat (186387) 500000))⟩,
    ⟨468, false, ((mkRat (359687) 1000000))⟩,
    ⟨19, true, ((mkRat (60667) 125000))⟩,
    ⟨27, true, ((mkRat (107329) 200000))⟩,
    ⟨37, true, ((mkRat (719679) 1000000))⟩,
    ⟨38, true, ((mkRat (199279) 250000))⟩,
    ⟨48, true, ((mkRat (574313) 1000000))⟩,
    ⟨69, true, ((mkRat (152059) 500000))⟩,
    ⟨348, true, ((mkRat (284551) 500000))⟩,
    ⟨357, true, ((mkRat (27) 64))⟩,
    ⟨358, true, ((mkRat (89677) 200000))⟩,
    ⟨368, true, ((mkRat (460951) 1000000))⟩,
    ⟨17, true, ((mkRat (125047) 250000))⟩,
    ⟨15, true, ((mkRat (209193) 1000000))⟩,
    ⟨25, true, ((mkRat (162961) 1000000))⟩,
    ⟨35, true, ((mkRat (100863) 500000))⟩,
    ⟨67, true, ((mkRat (172689) 1000000))⟩,
    ⟨45, true, ((mkRat (150363) 500000))⟩,
    ⟨56, true, ((mkRat (10121) 100000))⟩,
    ⟨234, true, ((mkRat (156853) 500000))⟩,
    ⟨238, true, ((mkRat (9327) 62500))⟩,
    ⟨379, false, ((mkRat (154399) 1000000))⟩,
    ⟨39, true, ((mkRat (23153) 100000))⟩,
    ⟨46, true, ((mkRat (264841) 1000000))⟩,
    ⟨356, true, ((mkRat (157619) 1000000))⟩,
    ⟨468, true, ((mkRat (45241) 200000))⟩,
    ⟨78, true, ((mkRat (1029) 5000))⟩,
    ⟨379, true, ((mkRat (100461) 1000000))⟩,
    ⟨58, true, ((mkRat (29747) 200000))⟩,
    ⟨67, true, ((mkRat (8737) 50000))⟩,
    ⟨489, true, ((mkRat (386821) 1000000))⟩,
    ⟨569, true, ((mkRat (717) 6250))⟩,
    ⟨245, true, ((mkRat (40523) 250000))⟩,
    ⟨257, true, ((mkRat (296077) 1000000))⟩,
    ⟨258, true, ((mkRat (14619) 50000))⟩,
    ⟨579, true, ((mkRat (8383) 40000))⟩,
    ⟨89, true, ((mkRat (241319) 500000))⟩,
    ⟨589, true, ((mkRat (123333) 500000))⟩,
    ⟨467, true, ((mkRat (57351) 250000))⟩,
    ⟨356, true, ((mkRat (159167) 1000000))⟩,
    ⟨567, true, ((mkRat (155203) 1000000))⟩,
    ⟨479, true, ((mkRat (98647) 250000))⟩,
    ⟨679, true, ((mkRat (25019) 100000))⟩,
    ⟨24, true, ((mkRat (625779) 1000000))⟩,
    ⟨26, true, ((mkRat (76107) 200000))⟩,
    ⟨27, true, ((mkRat (276019) 500000))⟩,
    ⟨28, true, ((mkRat (151019) 250000))⟩,
    ⟨47, true, ((mkRat (142887) 200000))⟩,
    ⟨49, true, ((mkRat (360137) 500000))⟩,
    ⟨37, true, ((mkRat (722167) 1000000))⟩,
    ⟨38, true, ((mkRat (12612) 15625))⟩,
    ⟨48, true, ((mkRat (292023) 500000))⟩,
    ⟨69, true, ((mkRat (30893) 100000))⟩,
    ⟨79, true, ((mkRat (15823) 40000))⟩,
    ⟨89, true, ((mkRat (488401) 1000000))⟩,
    ⟨347, true, ((mkRat (588049) 1000000))⟩,
    ⟨348, true, ((mkRat (572821) 1000000))⟩,
    ⟨357, true, ((mkRat (428897) 1000000))⟩,
    ⟨457, true, ((mkRat (477607) 1000000))⟩,
    ⟨134, true, ((mkRat (149647) 500000))⟩,
    ⟨459, true, ((mkRat (314341) 1000000))⟩,
    ⟨67, true, ((mkRat (88311) 500000))⟩,
    ⟨13, true, ((mkRat (625779) 1000000))⟩,
    ⟨345, true, ((mkRat (23637) 62500))⟩,
    ⟨359, true, ((mkRat (14969) 125000))⟩,
    ⟨578, true, ((mkRat (136133) 1000000))⟩,
    ⟨568, true, ((mkRat (139283) 1000000))⟩,
    ⟨39, false, ((mkRat (296483) 1000000))⟩,
    ⟨139, false, ((mkRat (210361) 1000000))⟩,
    ⟨349, false, ((mkRat (141651) 1000000))⟩,
    ⟨489, true, ((mkRat (197371) 500000))⟩,
    ⟨689, true, ((mkRat (140111) 500000))⟩,
    ⟨235, true, ((mkRat (23557) 200000))⟩,
    ⟨678, true, ((mkRat (105667) 1000000))⟩,
    ⟨25, true, ((mkRat (41557) 250000))⟩,
    ⟨35, true, ((mkRat (101219) 500000))⟩,
    ⟨45, true, ((mkRat (15227) 50000))⟩,
    ⟨56, true, ((mkRat (51533) 500000))⟩,
    ⟨345, false, ((mkRat (84917) 200000))⟩,
    ⟨357, false, ((mkRat (244421) 500000))⟩,
    ⟨358, false, ((mkRat (8523) 15625))⟩,
    ⟨359, false, ((mkRat (37323) 250000))⟩,
    ⟨458, false, ((mkRat (146969) 250000))⟩,
    ⟨256, true, ((mkRat (117887) 1000000))⟩,
    ⟨46, true, ((mkRat (270581) 1000000))⟩,
    ⟨356, false, ((mkRat (47717) 200000))⟩,
    ⟨367, false, ((mkRat (124267) 250000))⟩,
    ⟨368, false, ((mkRat (101897) 200000))⟩,
    ⟨467, true, ((mkRat (116709) 500000))⟩,
    ⟨39, true, ((mkRat (232877) 1000000))⟩,
    ⟨379, false, ((mkRat (76939) 500000))⟩,
    ⟨29, true, ((mkRat (29847) 125000))⟩,
    ⟨79, false, ((mkRat (54173) 125000))⟩,
    ⟨89, false, ((mkRat (286223) 500000))⟩,
    ⟨389, false, ((mkRat (136263) 1000000))⟩,
    ⟨479, false, ((mkRat (491727) 1000000))⟩,
    ⟨489, false, ((mkRat (63291) 125000))⟩,
    ⟨679, false, ((mkRat (296313) 1000000))⟩,
    ⟨689, false, ((mkRat (64697) 200000))⟩,
    ⟨36, true, ((mkRat (470667) 1000000))⟩,
    ⟨27, true, ((mkRat (111061) 200000))⟩,
    ⟨37, true, ((mkRat (728913) 1000000))⟩,
    ⟨38, true, ((mkRat (407139) 500000))⟩,
    ⟨48, true, ((mkRat (294893) 500000))⟩,
    ⟨69, true, ((mkRat (155393) 500000))⟩,
    ⟨579, false, ((mkRat (30923) 125000))⟩,
    ⟨348, true, ((mkRat (290371) 500000))⟩,
    ⟨357, true, ((mkRat (107447) 250000))⟩,
    ⟨358, true, ((mkRat (229709) 500000))⟩,
    ⟨368, true, ((mkRat (233111) 500000))⟩,
    ⟨457, true, ((mkRat (481621) 1000000))⟩,
    ⟨458, true, ((mkRat (57311) 125000))⟩,
    ⟨25, true, ((mkRat (85201) 500000))⟩,
    ⟨67, true, ((mkRat (177363) 1000000))⟩,
    ⟨45, true, ((mkRat (153937) 500000))⟩,
    ⟨56, true, ((mkRat (6547) 62500))⟩,
    ⟨234, true, ((mkRat (20071) 62500))⟩,
    ⟨237, true, ((mkRat (126117) 1000000))⟩,
    ⟨238, true, ((mkRat (16463) 100000))⟩,
    ⟨39, true, ((mkRat (4691) 20000))⟩,
    ⟨467, true, ((mkRat (234297) 1000000))⟩,
    ⟨35, true, ((mkRat (20659) 100000))⟩,
    ⟨356, true, ((mkRat (162281) 1000000))⟩,
    ⟨468, true, ((mkRat (29503) 125000))⟩,
    ⟨469, true, ((mkRat (47117) 500000))⟩,
    ⟨78, true, ((mkRat (41987) 200000))⟩,
    ⟨379, true, ((mkRat (10237) 100000))⟩,
    ⟨58, true, ((mkRat (18843) 125000))⟩,
    ⟨35, true, ((mkRat (207489) 1000000))⟩,
    ⟨58, true, ((mkRat (153991) 1000000))⟩,
    ⟨489, true, ((mkRat (199171) 500000))⟩,
    ⟨245, true, ((mkRat (33201) 200000))⟩,
    ⟨257, true, ((mkRat (308747) 1000000))⟩,
    ⟨258, true, ((mkRat (306971) 1000000))⟩,
    ⟨579, true, ((mkRat (26913) 125000))⟩,
    ⟨89, true, ((mkRat (99673) 200000))⟩,
    ⟨589, true, ((mkRat (10311) 40000))⟩,
    ⟨248, true, ((mkRat (290123) 500000))⟩,
    ⟨46, true, ((mkRat (54443) 200000))⟩,
    ⟨356, true, ((mkRat (3311) 20000))⟩,
    ⟨479, true, ((mkRat (81149) 200000))⟩,
    ⟨679, true, ((mkRat (25607) 100000))⟩,
    ⟨24, false, ((mkRat (216357) 250000))⟩,
    ⟨24, true, ((mkRat (644281) 1000000))⟩,
    ⟨26, true, ((mkRat (393041) 1000000))⟩,
    ⟨27, true, ((mkRat (572149) 1000000))⟩,
    ⟨47, true, ((mkRat (72631) 100000))⟩,
    ⟨49, true, ((mkRat (11364) 15625))⟩,
    ⟨37, true, ((mkRat (146499) 200000))⟩,
    ⟨38, true, ((mkRat (165183) 200000))⟩,
    ⟨48, true, ((mkRat (601239) 1000000))⟩,
    ⟨79, true, ((mkRat (50163) 125000))⟩,
    ⟨347, true, ((mkRat (120223) 200000))⟩,
    ⟨348, true, ((mkRat (292171) 500000))⟩,
    ⟨357, true, ((mkRat (218713) 500000))⟩,
    ⟨367, true, ((mkRat (5643) 12500))⟩,
    ⟨149, true, ((mkRat (238639) 1000000))⟩,
    ⟨134, true, ((mkRat (307349) 1000000))⟩,
    ⟨459, true, ((mkRat (32647) 100000))⟩,
    ⟨13, true, ((mkRat (644281) 1000000))⟩,
    ⟨35, false, ((mkRat (262093) 1000000))⟩,
    ⟨568, true, ((mkRat (8757) 62500))⟩,
    ⟨39, false, ((mkRat (57769) 200000))⟩,
    ⟨489, true, ((mkRat (50931) 125000))⟩,
    ⟨689, true, ((mkRat (57147) 200000))⟩,
    ⟨235, true, ((mkRat (118619) 1000000))⟩,
    ⟨35, true, ((mkRat (103759) 500000))⟩,
    ⟨45, true, ((mkRat (311929) 1000000))⟩,
    ⟨345, false, ((mkRat (415603) 1000000))⟩,
    ⟨358, false, ((mkRat (269597) 500000))⟩,
    ⟨458, false, ((mkRat (23351) 40000))⟩,
    ⟨256, true, ((mkRat (119599) 1000000))⟩,
    ⟨36, false, ((mkRat (302521) 500000))⟩,
    ⟨46, true, ((mkRat (139041) 500000))⟩,
    ⟨368, false, ((mkRat (504091) 1000000))⟩,
    ⟨389, false, ((mkRat (31339) 250000))⟩,
    ⟨346, false, ((mkRat (31311) 200000))⟩]
theorem bittt_node_rpmpmmppmpStage0Records_eq : bittt_node_rpmpmmppmpStage0Records = bittt_node_rpmpmmppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmppmpStage0Area0_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area1_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area2_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area3_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area4_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area5_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area6_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area7_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area8_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area9_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area10_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area11_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area12_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area13_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area14_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area15_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area16_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area17_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area18_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area19_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area20_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area21_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area22_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area23_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area24_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area25_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area26_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area27_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area28_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area29_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area30_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area31_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area32_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area33_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area34_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area35_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area36_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area37_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area38_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area39_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area40_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area41_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area42_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area43_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area44_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area45_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area46_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area47_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area48_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area49_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area50_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area51_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area52_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area53_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area54_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area55_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area56_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area57_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area58_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area59_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area60_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area61_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area62_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area63_checked :
    bittt_node_rpmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records (756,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Area_checked :
    bittt_node_rpmpmmppmpStage0.area.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 4)] bittt_node_rpmpmmppmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmpStage0Area0_checked, bittt_node_rpmpmmppmpStage0Area1_checked, bittt_node_rpmpmmppmpStage0Area2_checked, bittt_node_rpmpmmppmpStage0Area3_checked, bittt_node_rpmpmmppmpStage0Area4_checked, bittt_node_rpmpmmppmpStage0Area5_checked, bittt_node_rpmpmmppmpStage0Area6_checked, bittt_node_rpmpmmppmpStage0Area7_checked, bittt_node_rpmpmmppmpStage0Area8_checked, bittt_node_rpmpmmppmpStage0Area9_checked, bittt_node_rpmpmmppmpStage0Area10_checked, bittt_node_rpmpmmppmpStage0Area11_checked, bittt_node_rpmpmmppmpStage0Area12_checked, bittt_node_rpmpmmppmpStage0Area13_checked, bittt_node_rpmpmmppmpStage0Area14_checked, bittt_node_rpmpmmppmpStage0Area15_checked, bittt_node_rpmpmmppmpStage0Area16_checked, bittt_node_rpmpmmppmpStage0Area17_checked, bittt_node_rpmpmmppmpStage0Area18_checked, bittt_node_rpmpmmppmpStage0Area19_checked, bittt_node_rpmpmmppmpStage0Area20_checked, bittt_node_rpmpmmppmpStage0Area21_checked, bittt_node_rpmpmmppmpStage0Area22_checked, bittt_node_rpmpmmppmpStage0Area23_checked, bittt_node_rpmpmmppmpStage0Area24_checked, bittt_node_rpmpmmppmpStage0Area25_checked, bittt_node_rpmpmmppmpStage0Area26_checked, bittt_node_rpmpmmppmpStage0Area27_checked, bittt_node_rpmpmmppmpStage0Area28_checked, bittt_node_rpmpmmppmpStage0Area29_checked, bittt_node_rpmpmmppmpStage0Area30_checked, bittt_node_rpmpmmppmpStage0Area31_checked, bittt_node_rpmpmmppmpStage0Area32_checked, bittt_node_rpmpmmppmpStage0Area33_checked, bittt_node_rpmpmmppmpStage0Area34_checked, bittt_node_rpmpmmppmpStage0Area35_checked, bittt_node_rpmpmmppmpStage0Area36_checked, bittt_node_rpmpmmppmpStage0Area37_checked, bittt_node_rpmpmmppmpStage0Area38_checked, bittt_node_rpmpmmppmpStage0Area39_checked, bittt_node_rpmpmmppmpStage0Area40_checked, bittt_node_rpmpmmppmpStage0Area41_checked, bittt_node_rpmpmmppmpStage0Area42_checked, bittt_node_rpmpmmppmpStage0Area43_checked, bittt_node_rpmpmmppmpStage0Area44_checked, bittt_node_rpmpmmppmpStage0Area45_checked, bittt_node_rpmpmmppmpStage0Area46_checked, bittt_node_rpmpmmppmpStage0Area47_checked, bittt_node_rpmpmmppmpStage0Area48_checked, bittt_node_rpmpmmppmpStage0Area49_checked, bittt_node_rpmpmmppmpStage0Area50_checked, bittt_node_rpmpmmppmpStage0Area51_checked, bittt_node_rpmpmmppmpStage0Area52_checked, bittt_node_rpmpmmppmpStage0Area53_checked, bittt_node_rpmpmmppmpStage0Area54_checked, bittt_node_rpmpmmppmpStage0Area55_checked, bittt_node_rpmpmmppmpStage0Area56_checked, bittt_node_rpmpmmppmpStage0Area57_checked, bittt_node_rpmpmmppmpStage0Area58_checked, bittt_node_rpmpmmppmpStage0Area59_checked, bittt_node_rpmpmmppmpStage0Area60_checked, bittt_node_rpmpmmppmpStage0Area61_checked, bittt_node_rpmpmmppmpStage0Area62_checked, bittt_node_rpmpmmppmpStage0Area63_checked]

theorem bittt_node_rpmpmmppmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors5_checked :
    (listSlice bittt_node_rpmpmmppmpStage0.coordinate.factors (40,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Factors_checked : bittt_node_rpmpmmppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmpStage0Factors0_checked, bittt_node_rpmpmmppmpStage0Factors1_checked, bittt_node_rpmpmmppmpStage0Factors2_checked, bittt_node_rpmpmmppmpStage0Factors3_checked, bittt_node_rpmpmmppmpStage0Factors4_checked, bittt_node_rpmpmmppmpStage0Factors5_checked]

def bittt_node_rpmpmmppmpStage0CutData1 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmppmpStage0CutBox1 : Box := [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (650031) 1000000), (mkRat (216357) 250000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (410281) 500000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0CutData1 = some bittt_node_rpmpmmppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData2 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmppmpStage0CutBox2 : Box := [((mkRat (644281) 1000000), (mkRat (223663) 250000)), ((mkRat (650031) 1000000), (mkRat (86393) 100000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (410281) 500000), (mkRat (880187) 1000000)), ((mkRat (694373) 1000000), (mkRat (879929) 1000000)), ((mkRat (89791) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox1 bittt_node_rpmpmmppmpStage0CutData2 = some bittt_node_rpmpmmppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData3 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmppmpStage0CutBox3 : Box := [((mkRat (644281) 1000000), (mkRat (223663) 250000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (880187) 1000000)), ((mkRat (694373) 1000000), (mkRat (35193) 40000)), ((mkRat (89791) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox2 bittt_node_rpmpmmppmpStage0CutData3 = some bittt_node_rpmpmmppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData4 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmppmpStage0CutBox4 : Box := [((mkRat (644281) 1000000), (mkRat (430577) 500000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (326437) 1000000), (mkRat (236791) 500000)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox3 bittt_node_rpmpmmppmpStage0CutData4 = some bittt_node_rpmpmmppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData5 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmppmpStage0CutBox5 : Box := [((mkRat (644281) 1000000), (mkRat (430577) 500000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (326437) 1000000), (mkRat (108679) 250000)), ((mkRat (237939) 1000000), (mkRat (395619) 1000000)), ((mkRat (72717) 250000), (mkRat (83321) 200000)), ((mkRat (489089) 1000000), (mkRat (96127) 125000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox4 bittt_node_rpmpmmppmpStage0CutData5 = some bittt_node_rpmpmmppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData6 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmppmpStage0CutBox6 : Box := [((mkRat (644281) 1000000), (mkRat (106931) 125000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (326437) 1000000), (mkRat (108679) 250000)), ((mkRat (237939) 1000000), (mkRat (395619) 1000000)), ((mkRat (72717) 250000), (mkRat (83321) 200000)), ((mkRat (489089) 1000000), (mkRat (173949) 250000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (172923) 500000), (mkRat (231353) 500000))]
theorem bittt_node_rpmpmmppmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox5 bittt_node_rpmpmmppmpStage0CutData6 = some bittt_node_rpmpmmppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData7 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmppmpStage0CutBox7 : Box := [((mkRat (644281) 1000000), (mkRat (106931) 125000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (326437) 1000000), (mkRat (108679) 250000)), ((mkRat (9689) 40000), (mkRat (67921) 200000)), ((mkRat (314801) 1000000), (mkRat (83321) 200000)), ((mkRat (489089) 1000000), (mkRat (173949) 250000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (745563) 1000000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (231353) 500000))]
theorem bittt_node_rpmpmmppmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox6 bittt_node_rpmpmmppmpStage0CutData7 = some bittt_node_rpmpmmppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData8 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmppmpStage0CutBox8 : Box := [((mkRat (644281) 1000000), (mkRat (106931) 125000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (88113) 250000), (mkRat (108679) 250000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (314801) 1000000), (mkRat (83321) 200000)), ((mkRat (128291) 250000), (mkRat (27173) 40000)), ((mkRat (896711) 1000000), 1), ((mkRat (410281) 500000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (745563) 1000000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (231353) 500000))]
theorem bittt_node_rpmpmmppmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox7 bittt_node_rpmpmmppmpStage0CutData8 = some bittt_node_rpmpmmppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData9 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmppmpStage0CutBox9 : Box := [((mkRat (644281) 1000000), (mkRat (106931) 125000)), ((mkRat (650031) 1000000), (mkRat (401809) 500000)), ((mkRat (106321) 1000000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (88113) 250000), (mkRat (108679) 250000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (83321) 200000)), ((mkRat (128291) 250000), (mkRat (27173) 40000)), ((mkRat (896711) 1000000), 1), ((mkRat (102959) 125000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (161663) 200000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (442851) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox8 bittt_node_rpmpmmppmpStage0CutData9 = some bittt_node_rpmpmmppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData10 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmppmpStage0CutBox10 : Box := [((mkRat (650031) 1000000), (mkRat (815923) 1000000)), ((mkRat (162517) 250000), (mkRat (401809) 500000)), ((mkRat (57863) 500000), (mkRat (2786) 15625)), ((mkRat (103951) 1000000), (mkRat (3488) 15625)), ((mkRat (88113) 250000), (mkRat (108679) 250000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (83321) 200000)), ((mkRat (128291) 250000), (mkRat (27173) 40000)), ((mkRat (896711) 1000000), 1), ((mkRat (102959) 125000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (35193) 40000)), ((mkRat (188339) 200000), 1), ((mkRat (161663) 200000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox9 bittt_node_rpmpmmppmpStage0CutData10 = some bittt_node_rpmpmmppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData11 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmppmpStage0CutBox11 : Box := [((mkRat (650031) 1000000), (mkRat (815923) 1000000)), ((mkRat (162517) 250000), (mkRat (790203) 1000000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (3488) 15625)), ((mkRat (88113) 250000), (mkRat (108679) 250000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (83321) 200000)), ((mkRat (128291) 250000), (mkRat (27173) 40000)), ((mkRat (896711) 1000000), 1), ((mkRat (836267) 1000000), (mkRat (110017) 125000)), ((mkRat (189453) 250000), (mkRat (439169) 500000)), ((mkRat (188339) 200000), 1), ((mkRat (161663) 200000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox10 bittt_node_rpmpmmppmpStage0CutData11 = some bittt_node_rpmpmmppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData12 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmppmpStage0CutBox12 : Box := [((mkRat (650031) 1000000), (mkRat (815923) 1000000)), ((mkRat (162517) 250000), (mkRat (790203) 1000000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (88113) 250000), (mkRat (108679) 250000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (83321) 200000)), ((mkRat (128291) 250000), (mkRat (27173) 40000)), ((mkRat (182773) 200000), 1), ((mkRat (836267) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (439169) 500000)), ((mkRat (479903) 500000), 1), ((mkRat (161663) 200000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox11 bittt_node_rpmpmmppmpStage0CutData12 = some bittt_node_rpmpmmppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData13 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmppmpStage0CutBox13 : Box := [((mkRat (132313) 200000), (mkRat (815923) 1000000)), ((mkRat (671057) 1000000), (mkRat (790203) 1000000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (88113) 250000), (mkRat (85281) 200000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (408029) 1000000)), ((mkRat (521277) 1000000), (mkRat (27173) 40000)), ((mkRat (182773) 200000), 1), ((mkRat (836267) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (439169) 500000)), ((mkRat (479903) 500000), 1), ((mkRat (161663) 200000), (mkRat (863727) 1000000)), ((mkRat (172923) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox12 bittt_node_rpmpmmppmpStage0CutData13 = some bittt_node_rpmpmmppmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData14 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmppmpStage0CutBox14 : Box := [((mkRat (132313) 200000), (mkRat (815923) 1000000)), ((mkRat (671057) 1000000), (mkRat (149259) 200000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (88113) 250000), (mkRat (85281) 200000)), ((mkRat (124399) 500000), (mkRat (322969) 1000000)), ((mkRat (13257) 40000), (mkRat (408029) 1000000)), ((mkRat (521277) 1000000), (mkRat (27173) 40000)), ((mkRat (461599) 500000), 1), ((mkRat (836267) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (218591) 250000)), ((mkRat (479903) 500000), 1), ((mkRat (410051) 500000), (mkRat (863727) 1000000)), ((mkRat (178347) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox13 bittt_node_rpmpmmppmpStage0CutData14 = some bittt_node_rpmpmmppmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData15 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmppmpStage0CutBox15 : Box := [((mkRat (132313) 200000), (mkRat (815923) 1000000)), ((mkRat (671057) 1000000), (mkRat (149259) 200000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (36739) 100000), (mkRat (85281) 200000)), ((mkRat (130169) 500000), (mkRat (60989) 200000)), ((mkRat (339581) 1000000), (mkRat (408029) 1000000)), ((mkRat (521277) 1000000), (mkRat (27173) 40000)), ((mkRat (461599) 500000), 1), ((mkRat (836267) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (218591) 250000)), ((mkRat (479903) 500000), 1), ((mkRat (410051) 500000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox14 bittt_node_rpmpmmppmpStage0CutData15 = some bittt_node_rpmpmmppmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData16 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmppmpStage0CutBox16 : Box := [((mkRat (132313) 200000), (mkRat (815923) 1000000)), ((mkRat (671057) 1000000), (mkRat (149259) 200000)), ((mkRat (57863) 500000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (36739) 100000), (mkRat (85281) 200000)), ((mkRat (130169) 500000), (mkRat (60989) 200000)), ((mkRat (339581) 1000000), (mkRat (408029) 1000000)), ((mkRat (265923) 500000), (mkRat (21007) 31250)), ((mkRat (461599) 500000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (218591) 250000)), ((mkRat (479903) 500000), 1), ((mkRat (831809) 1000000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (400233) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox15 bittt_node_rpmpmmppmpStage0CutData16 = some bittt_node_rpmpmmppmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData17 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmppmpStage0CutBox17 : Box := [((mkRat (671057) 1000000), (mkRat (195209) 250000)), ((mkRat (671057) 1000000), (mkRat (149259) 200000)), ((mkRat (24923) 200000), (mkRat (20581) 125000)), ((mkRat (113981) 1000000), (mkRat (213623) 1000000)), ((mkRat (36739) 100000), (mkRat (85281) 200000)), ((mkRat (130169) 500000), (mkRat (60989) 200000)), ((mkRat (339581) 1000000), (mkRat (408029) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (461599) 500000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (218591) 250000)), ((mkRat (479903) 500000), 1), ((mkRat (831809) 1000000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (384079) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox16 bittt_node_rpmpmmppmpStage0CutData17 = some bittt_node_rpmpmmppmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData18 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmppmpStage0CutBox18 : Box := [((mkRat (671057) 1000000), (mkRat (195209) 250000)), ((mkRat (671057) 1000000), (mkRat (149259) 200000)), ((mkRat (24923) 200000), (mkRat (9873) 62500)), ((mkRat (119103) 1000000), (mkRat (3056) 15625)), ((mkRat (36739) 100000), (mkRat (85281) 200000)), ((mkRat (130169) 500000), (mkRat (60989) 200000)), ((mkRat (339581) 1000000), (mkRat (408029) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (37129) 40000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (87833) 100000)), ((mkRat (193699) 250000), (mkRat (870047) 1000000)), ((mkRat (479903) 500000), 1), ((mkRat (831809) 1000000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (384079) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox17 bittt_node_rpmpmmppmpStage0CutData18 = some bittt_node_rpmpmmppmpStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData19 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmppmpStage0CutBox19 : Box := [((mkRat (11847) 15625), (mkRat (195209) 250000)), ((mkRat (364911) 500000), (mkRat (149259) 200000)), ((mkRat (24923) 200000), (mkRat (9873) 62500)), ((mkRat (119103) 1000000), (mkRat (3056) 15625)), ((mkRat (36739) 100000), (mkRat (85281) 200000)), ((mkRat (130169) 500000), (mkRat (60989) 200000)), ((mkRat (339581) 1000000), (mkRat (408029) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (37129) 40000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (219039) 250000)), ((mkRat (196657) 250000), (mkRat (870047) 1000000)), ((mkRat (974753) 1000000), 1), ((mkRat (831809) 1000000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (384079) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut19_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox18 bittt_node_rpmpmmppmpStage0CutData19 = some bittt_node_rpmpmmppmpStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData20 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmpmmppmpStage0CutBox20 : Box := [((mkRat (11847) 15625), (mkRat (195209) 250000)), ((mkRat (364911) 500000), (mkRat (149259) 200000)), ((mkRat (2493) 20000), (mkRat (9873) 62500)), ((mkRat (119103) 1000000), (mkRat (3056) 15625)), ((mkRat (36739) 100000), (mkRat (378371) 1000000)), ((mkRat (130169) 500000), (mkRat (271827) 1000000)), ((mkRat (339581) 1000000), (mkRat (395949) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (939891) 1000000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (219039) 250000)), ((mkRat (196657) 250000), (mkRat (870047) 1000000)), ((mkRat (974753) 1000000), 1), ((mkRat (831809) 1000000), (mkRat (860593) 1000000)), ((mkRat (178347) 500000), (mkRat (384079) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut20_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox19 bittt_node_rpmpmmppmpStage0CutData20 = some bittt_node_rpmpmmppmpStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmpmmppmpStage0CutData21 : List Cut := (bittt_node_rpmpmmppmpStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmpmmppmpStage0CutBox21 : Box := [((mkRat (11847) 15625), (mkRat (195209) 250000)), ((mkRat (364911) 500000), (mkRat (149259) 200000)), ((mkRat (2493) 20000), (mkRat (71429) 500000)), ((mkRat (119103) 1000000), (mkRat (85571) 500000)), ((mkRat (36739) 100000), (mkRat (378371) 1000000)), ((mkRat (130169) 500000), (mkRat (271827) 1000000)), ((mkRat (339581) 1000000), (mkRat (395949) 1000000)), ((mkRat (548059) 1000000), (mkRat (21007) 31250)), ((mkRat (939891) 1000000), (mkRat (248519) 250000)), ((mkRat (848953) 1000000), (mkRat (219039) 250000)), ((mkRat (196657) 250000), (mkRat (427471) 500000)), ((mkRat (974753) 1000000), 1), ((mkRat (84517) 100000), (mkRat (860593) 1000000)), ((mkRat (368753) 1000000), (mkRat (384079) 1000000))]
theorem bittt_node_rpmpmmppmpStage0Cut21_checked : fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0CutBox20 bittt_node_rpmpmmppmpStage0CutData21 = some bittt_node_rpmpmmppmpStage0CutBox21 := by
  decide +kernel

theorem bittt_node_rpmpmmppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0.coordinate.updates = some bittt_node_rpmpmmppmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmppmpStage0CutData1 ++ (bittt_node_rpmpmmppmpStage0CutData2 ++ (bittt_node_rpmpmmppmpStage0CutData3 ++ (bittt_node_rpmpmmppmpStage0CutData4 ++ (bittt_node_rpmpmmppmpStage0CutData5 ++ (bittt_node_rpmpmmppmpStage0CutData6 ++ (bittt_node_rpmpmmppmpStage0CutData7 ++ (bittt_node_rpmpmmppmpStage0CutData8 ++ (bittt_node_rpmpmmppmpStage0CutData9 ++ (bittt_node_rpmpmmppmpStage0CutData10 ++ (bittt_node_rpmpmmppmpStage0CutData11 ++ (bittt_node_rpmpmmppmpStage0CutData12 ++ (bittt_node_rpmpmmppmpStage0CutData13 ++ (bittt_node_rpmpmmppmpStage0CutData14 ++ (bittt_node_rpmpmmppmpStage0CutData15 ++ (bittt_node_rpmpmmppmpStage0CutData16 ++ (bittt_node_rpmpmmppmpStage0CutData17 ++ (bittt_node_rpmpmmppmpStage0CutData18 ++ (bittt_node_rpmpmmppmpStage0CutData19 ++ (bittt_node_rpmpmmppmpStage0CutData20 ++ (bittt_node_rpmpmmppmpStage0CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmppmpStage0CutBox21 = bittt_node_rpmpmmppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0Input updates = some bittt_node_rpmpmmppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmpmmppmpStage0Cut20_checked (bittt_node_rpmpmmppmpStage0Cut21_checked))))))))))))))))))))))

theorem bittt_node_rpmpmmppmpStage0Coordinate_checked :
    bittt_node_rpmpmmppmpStage0.coordinate.check .bittt bittt_node_rpmpmmppmpStage0Input bittt_node_rpmpmmppmpStage0Facts6 bittt_node_rpmpmmppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmppmpStage0Factors_checked bittt_node_rpmpmmppmpStage0Cuts_checked

theorem bittt_node_rpmpmmppmpStage0_checked : bittt_node_rpmpmmppmpStage0.check .bittt bittt_node_rpmpmmppmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmppmpStage0Signs_checked bittt_node_rpmpmmppmpStage0Area_checked (bittt_node_rpmpmmppmpStage0Records_eq ▸ bittt_node_rpmpmmppmpStage0Coordinate_checked)

theorem bittt_node_rpmpmmppmpEnd_checked : bittt_node_rpmpmmppmpEnd.check .bittt [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmmppmpStage0_checked
  decide +kernel

def bittt_node_rpmpmmppmp : Branch :=
  .coordinateEnd bittt_node_rpmpmmppmpEnd

theorem bittt_node_rpmpmmppmp_checked : bittt_node_rpmpmmppmp.check .bittt [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmppmpEnd.check .bittt [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
