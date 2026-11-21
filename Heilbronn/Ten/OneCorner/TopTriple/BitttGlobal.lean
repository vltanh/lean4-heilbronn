module

public import Heilbronn.Ten.OneCorner.TopTriple.Stages

/-! Two unconditional coordinate contractions before the sign tree. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates)
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 32768

def bitttGlobalFirst : Stage :=
  ⟨[.support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 3, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨0, 4, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
   ⟨[(.cost (0, 2, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 8) true .box, ((mkRat (890506357) 907000000)))], #[⟨.relation (.affine (0, 3, 4, 8)), [5, 1, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (67621) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [1, 3, 5, 0, 12, 2, 11], ⟨areaIndex (2, 4, 7), true, ((mkRat (5931) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 13 (2, 4, 7) false, [((mkRat (-5931) 50000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 4 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 5 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 9 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 7 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 8 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 6 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 8, true, ((mkRat (10581) 50000))⟩,
    ⟨1, 8, true, ((mkRat (400607) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (400607) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (400607) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (400607) 1000000))⟩,
    ⟨3, 9, false, ((mkRat (179493) 200000))⟩,
    ⟨4, 8, true, ((mkRat (294019) 500000))⟩,
    ⟨4, 11, true, ((mkRat (294019) 500000))⟩,
    ⟨5, 10, false, ((mkRat (221099) 250000))⟩,
    ⟨3, 9, false, ((mkRat (882487) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (983813) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (983877) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (105829) 500000))⟩,
    ⟨8, 13, true, ((mkRat (105861) 500000))⟩,
    ⟨4, 8, true, ((mkRat (75377) 125000))⟩,
    ⟨4, 11, true, ((mkRat (75377) 125000))⟩,
    ⟨5, 10, false, ((mkRat (441101) 500000))⟩,
    ⟨3, 9, false, ((mkRat (11027) 12500))⟩,
    ⟨6, 12, false, ((mkRat (963949) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (192801) 200000))⟩,
    ⟨8, 12, true, ((mkRat (23153) 100000))⟩,
    ⟨8, 13, true, ((mkRat (115793) 500000))⟩,
    ⟨4, 8, true, ((mkRat (603343) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (603343) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (441077) 500000))⟩,
    ⟨6, 12, false, ((mkRat (189479) 200000))⟩,
    ⟨7, 13, false, ((mkRat (11843) 12500))⟩,
    ⟨8, 12, true, ((mkRat (49619) 200000))⟩,
    ⟨8, 13, true, ((mkRat (12407) 50000))⟩],
    [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (49619) 200000), (mkRat (189479) 200000)), ((mkRat (12407) 50000), (mkRat (11843) 12500))]⟩⟩

def bitttGlobalSecond : Stage :=
  ⟨[.support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 3, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨0, 4, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
   ⟨[(.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 1 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 2 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 0 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 12, false, ((mkRat (233427) 250000))⟩,
    ⟨1, 13, false, ((mkRat (58359) 62500))⟩,
    ⟨2, 12, true, ((mkRat (261791) 1000000))⟩,
    ⟨2, 13, true, ((mkRat (261827) 1000000))⟩,
    ⟨0, 12, false, ((mkRat (922391) 1000000))⟩,
    ⟨1, 13, false, ((mkRat (46121) 50000))⟩,
    ⟨2, 12, true, ((mkRat (54623) 200000))⟩,
    ⟨2, 13, true, ((mkRat (34143) 125000))⟩,
    ⟨0, 12, false, ((mkRat (456517) 500000))⟩,
    ⟨1, 13, false, ((mkRat (913057) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (141239) 500000))⟩,
    ⟨2, 13, true, ((mkRat (282501) 1000000))⟩,
    ⟨0, 12, false, ((mkRat (905297) 1000000))⟩,
    ⟨1, 13, false, ((mkRat (181063) 200000))⟩,
    ⟨2, 12, true, ((mkRat (14511) 50000))⟩,
    ⟨2, 13, true, ((mkRat (145119) 500000))⟩],
    [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]⟩⟩

theorem bitttGlobalFirst_checked :
    bitttGlobalFirst.check .bittt (coarseBox Scope.bittt.chamber Scope.bittt.hasLower) (initial .bittt) = true := by
  decide +kernel

theorem bitttGlobalSecond_checked :
    bitttGlobalSecond.check .bittt bitttGlobalFirst.coordinate.final (initial .bittt) = true := by
  decide +kernel
theorem bitttGlobal_box {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R) :
    bitttGlobalSecond.coordinate.final.Holds (tableCoordinates Scope.bittt.hasLower (coordinates h c d f Y Z P Q R)) := by
  have box := S.toFrame.coarse_box S.word Scope.bittt.hasLower (fun _ => S.lower rfl)
  have first := Stage.sound S box S.initial_signs bitttGlobalFirst_checked
  exact Stage.sound S first S.initial_signs bitttGlobalSecond_checked

end Heilbronn.Ten.OneCorner.TopTriple
