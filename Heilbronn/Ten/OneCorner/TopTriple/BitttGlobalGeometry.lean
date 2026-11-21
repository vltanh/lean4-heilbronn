module

public import Heilbronn.Ten.OneCorner.TopTriple.BitttGlobal

/-! Direct geometric exclusions on the global box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def bittt_rppPath : List SFact := [((0, 5, 6), true), ((3, 5, 6), true)]

def bittt_rpp : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true (16795979453/226750000000),
    .box (0, 4, 9) false (3360340687/45350000000),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 1, 2, 5, 6⟩ ((1, 3, 6), false),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), false),
    .plucker ⟨5, 0, 1, 3, 7⟩ ((0, 5, 7), true),
    .plucker ⟨5, 0, 1, 3, 8⟩ ((0, 5, 8), true),
    .plucker ⟨5, 0, 1, 3, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 0, 1, 4, 7⟩ ((0, 4, 5), false),
    .plucker ⟨5, 0, 3, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 3, 5⟩ ((0, 3, 6), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 0, 3, 4, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 4, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 4, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 3, 4, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 3, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 3, 4, 9⟩ ((1, 6, 9), true)],
   .capacity (0, 2, 3) true [5, 6] (91249/226750)⟩

theorem bittt_rpp_checked :
    bittt_rpp.check .bittt bitttGlobalSecond.coordinate.final (initial .bittt ++ bittt_rppPath) = true := by
  decide +kernel

theorem bittt_rpp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) bittt_rppPath) : False :=
  GeometricLeaf.sound S (bitttGlobal_box S) (S.initial_signs.append ht) bittt_rpp_checked

def bittt_rmmmPath : List SFact := [((0, 5, 6), false), ((3, 5, 6), false), ((4, 5, 6), false)]

def bittt_rmmm : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true (16795979453/226750000000),
    .box (0, 4, 9) false (3360340687/45350000000),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 1, 2, 5, 6⟩ ((2, 4, 6), true),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), true),
    .plucker ⟨5, 0, 1, 4, 7⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 1, 4, 8⟩ ((0, 5, 8), false),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), true),
    .plucker ⟨6, 0, 2, 3, 4⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 4, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 4, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 4, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 4, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 4, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 4, 9⟩ ((2, 6, 9), false)],
   .capacity (0, 1, 4) false [5, 6] (91249/226750)⟩

theorem bittt_rmmm_checked :
    bittt_rmmm.check .bittt bitttGlobalSecond.coordinate.final (initial .bittt ++ bittt_rmmmPath) = true := by
  decide +kernel

theorem bittt_rmmm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) bittt_rmmmPath) : False :=
  GeometricLeaf.sound S (bitttGlobal_box S) (S.initial_signs.append ht) bittt_rmmm_checked

def bittt_rmpmPath : List SFact := [((0, 5, 6), false), ((3, 5, 6), true), ((0, 3, 5), false)]

def bittt_rmpm : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true (16795979453/226750000000),
    .box (0, 4, 9) false (3360340687/45350000000),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 3), [5], 6, ((0, 3, 6), true)⟩ true (91249/226750)],
   .plucker ⟨0, 1, 3, 5, 6⟩⟩

theorem bittt_rmpm_checked :
    bittt_rmpm.check .bittt bitttGlobalSecond.coordinate.final (initial .bittt ++ bittt_rmpmPath) = true := by
  decide +kernel

theorem bittt_rmpm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) bittt_rmpmPath) : False :=
  GeometricLeaf.sound S (bitttGlobal_box S) (S.initial_signs.append ht) bittt_rmpm_checked

def bittt_rpmmppPath : List SFact := [((0, 5, 6), true), ((3, 5, 6), false), ((4, 5, 6), false), ((0, 3, 5), true), ((0, 4, 5), true)]

def bittt_rpmmpp : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true (16795979453/226750000000),
    .box (0, 4, 9) false (3360340687/45350000000),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 4), [5], 6, ((0, 4, 6), false)⟩ false (91249/226750),
    .plucker ⟨0, 1, 3, 5, 6⟩ ((0, 3, 6), true)],
   .plucker ⟨0, 1, 4, 5, 6⟩⟩

theorem bittt_rpmmpp_checked :
    bittt_rpmmpp.check .bittt bitttGlobalSecond.coordinate.final (initial .bittt ++ bittt_rpmmppPath) = true := by
  decide +kernel

theorem bittt_rpmmpp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) bittt_rpmmppPath) : False :=
  GeometricLeaf.sound S (bitttGlobal_box S) (S.initial_signs.append ht) bittt_rpmmpp_checked

end Heilbronn.Ten.OneCorner.TopTriple
