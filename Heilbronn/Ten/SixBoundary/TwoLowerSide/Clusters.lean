module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData

/-! Geometric verification of the two-lower side-cap leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert.Expr Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0030 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0030) : False :=
  p.cluster_false 9 1 0 6 7 8 (by decide)
    (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0035 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0035) : False :=
  p.cluster_false 9 1 0 6 7 8 (by decide)
    (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 1) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0066 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0066) : False :=
  p.cluster_false 3 4 0 6 7 8 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0077 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0077) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0078 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0078) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0084 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0084) : False :=
  p.cluster_false 9 0 4 8 6 7 (by decide)
    (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryX0085 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0085) : False :=
  p.cluster_false 9 0 4 8 6 7 (by decide)
    (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryX0102 {u : Side} (p : Placement a h b c e f X u)
    (hs : AllHold (SFact.Holds W) signsX0102) : False :=
  p.cluster_false 0 5 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
