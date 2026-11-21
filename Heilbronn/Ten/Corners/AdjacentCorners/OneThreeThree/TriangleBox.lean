module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleInitial
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CertificateBox

/-!
# The rational boxes used by the triangular-right certificates
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cert Cert.Expr Cover
open OneTwoFour.CertificateBox (scale scale_mem)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((933 : ℝ) / 125)
local notation "γ" => ((4427 : ℝ) / 500)

inductive TriangleBox
  | global
  | e1
  | e2
  | e3
  deriving DecidableEq

def TriangleBox.eligible (box : TriangleBox) (ec : ECCut) : Bool :=
  box == .global || (box == .e1 && ec == .one) || (box == .e2 && ec == .two) || (box == .e3 && ec == .three)

def TriangleBox.bottomLower (box : TriangleBox) : ℚ :=
  if box == .e1 then 21 / 100 else 1 / 10

def TriangleBox.lambdaLow (box : TriangleBox) : ℚ :=
  if box == .e1 then 559 / 1000 else 72 / 1000

def TriangleBox.lambdaHigh : TriangleBox → ℚ
  | .global | .e1 => 696 / 1000
  | .e2 => 1 - (933 / 125) * (93 / 1000)
  | .e3 => 1 - (4427 / 500) * (93 / 1000)

/-- The last two coordinates record the extra actual point. No printed product uses them. -/
def TriangleBox.bounds (box : TriangleBox) : Fin 14 → ℚ × ℚ :=
  let h := box == .e1
  ![(box.bottomLower, 1 - (933 / 125) * (93 / 1000)), (box.lambdaLow, box.lambdaHigh),
    (if h then 904 / 1000 else 794 / 1000, 1), (0, if h then 122 / 1000 else 229 / 1000),
    (if h then 337 / 1000 else 306 / 1000, 714 / 1000), (372 / 1000, 721 / 1000),
    (if h then 298 / 1000 else 288 / 1000, 657 / 1000), (730 / 1000, 907 / 1000),
    (if h then 151 / 1000 else 120 / 1000, 528 / 1000), (372 / 1000, 721 / 1000),
    (if h then 396 / 1000 else 286 / 1000, 907 / 1000),
    (if h then 117 / 1000 else 103 / 1000, if h then 679 / 1000 else 718 / 1000),
    (0, 1), (0, 1)]

theorem TriangleBox.width (box : TriangleBox) (i : Fin 14) : (box.bounds i).1 < (box.bounds i).2 := by
  cases box <;> fin_cases i <;> norm_num [TriangleBox.bounds, TriangleBox.bottomLower, TriangleBox.lambdaLow,
    TriangleBox.lambdaHigh, BEq.beq]

def triangleRaw (F : Frame) : Fin 14 → ℝ :=
  ![F.b, F.l, F.H.1, F.H.2, F.X.1, F.X.2, F.Y.1, F.Y.2, F.Z.1, F.Z.2,
    F.R.1, F.R.2, F.G.1, F.G.2]

set_option maxHeartbeats 2500000 in
theorem triangleBox_sound {F : Frame} (T : TriangleRight F) (ec : ECCut) (h : ec.holds F)
    (box : TriangleBox) (hbox : box.eligible ec = true) :
    ∀ i : Fin 14, (box.bounds i).1 ≤ triangleRaw F i ∧ triangleRaw F i ≤ (box.bounds i).2 := by
  have basic : (box.bottomLower : ℝ) ≤ F.b ∧ (box.lambdaLow : ℝ) ≤ F.l ∧ F.l ≤ (box.lambdaHigh : ℝ) := by
    have a := triangular_l_b_floor T
    have b := triangular_l_cap T
    cases box <;> cases ec <;> norm_num [TriangleBox.eligible, BEq.beq] at hbox
    all_goals norm_num [TriangleBox.bottomLower, TriangleBox.lambdaLow, TriangleBox.lambdaHigh, BEq.beq]
    all_goals first
      | exact ⟨by linarith only [a.2], by linarith only [a.1], by linarith only [b]⟩
      | (exact ⟨by linarith only [(triangle_E1_contact T h).2], by linarith only [(triangle_E1_contact T h).1], by linarith only [b]⟩)
      | (exact ⟨by linarith only [a.2], by linarith only [a.1], by linarith only [triangle_E2_contact F h]⟩)
      | (exact ⟨by linarith only [a.2], by linarith only [a.1], by linarith only [triangle_E3_contact F h]⟩)
  have m := central_bounds F
  have H0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have H2 : F.H.2 ≤ 1 := (F.right_mem 0).2.2.2
  have R0 : 0 ≤ F.R.2 := (F.right_mem 2).2.2.1
  have R1 : F.R.2 ≤ 1 := (F.right_mem 2).2.2.2
  have Gx : 0 ≤ F.G.1 ∧ F.G.1 ≤ 1 := ⟨(F.right_mem 1).1, (F.right_mem 1).2.1⟩
  have Gy : 0 ≤ F.G.2 ∧ F.G.2 ≤ 1 := ⟨(F.right_mem 1).2.2.1, (F.right_mem 1).2.2.2⟩
  have hbx := triangle_h_x T
  have hb := triangular_b_cap T
  have r := triangle_r_x T
  have wf := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ 1 - (box.bottomLower : ℝ) by linarith only [basic.1])
    (sub_nonneg.mpr H2)
  have wr := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ 1 - (box.bottomLower : ℝ) by linarith only [basic.1]) R0
  have wc := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ 1 - (box.bottomLower : ℝ) by linarith only [basic.1])
    (sub_nonneg.mpr R1)
  intro i
  cases box <;> fin_cases i <;>
    norm_num [TriangleBox.bounds, TriangleBox.bottomLower, TriangleBox.lambdaLow, TriangleBox.lambdaHigh,
      triangleRaw, BEq.beq] at basic wf wr wc ⊢
  all_goals
    first
    | exact Gx
    | exact Gy
    | exact ⟨H0, by linarith only [triangle_h_height T, wf]⟩
    | (constructor <;> linarith only [basic.1,basic.2.1,basic.2.2,hb,hbx,H1,r.1,r.2,
        m.x_x.1,m.x_x.2,m.x_y.1,m.x_y.2,m.y_x.1,m.y_x.2,m.y_y.1,m.y_y.2,
        m.z_x.1,m.z_x.2,m.z_y.1,m.z_y.2,wr,wc,triangle_r_height T,smaller_height T])

def triangleCoord (box : TriangleBox) : Fin 14 → Expr := OneTwoFour.CertificateBox.coord box.bounds

def TriangleBox.pointFin (box : TriangleBox) : Fin 10 → Expr × Expr :=
  ![(0, 1), (0, triangleCoord box 1), (triangleCoord box 0, 0),
      (triangleCoord box 2, triangleCoord box 3), (triangleCoord box 12, triangleCoord box 13), (1, 1),
      (triangleCoord box 4, triangleCoord box 5), (triangleCoord box 6, triangleCoord box 7),
    (triangleCoord box 8, triangleCoord box 9), (triangleCoord box 10, triangleCoord box 11)]

def TriangleBox.point (box : TriangleBox) (i : ℕ) : Expr × Expr := box.pointFin (Fin.ofNat 10 i)

def TriangleBox.z (box : TriangleBox) (F : Frame) : ℕ → ℝ := scale box.bounds (triangleRaw F)

theorem triangleCoord_eval (box : TriangleBox) (F : Frame) (i : Fin 14) :
    (triangleCoord box i).eval (box.z F) = triangleRaw F i :=
  OneTwoFour.CertificateBox.eval_coord box.bounds (triangleRaw F) box.width i

private theorem TriangleBox.pointFin_eval (box : TriangleBox) (F : Frame) (j : Fin 10) :
    ((box.pointFin j).1.eval (box.z F), (box.pointFin j).2.eval (box.z F)) = F.proofConfig j := by
  fin_cases j <;> ext <;> norm_num [pointFin, triangleCoord_eval, triangleRaw,
    Frame.proofConfig, proofOrder, Frame.vertices, configuration, Frame.D, Frame.E, Frame.B, Frame.C,
    Frame.H, Frame.G, Frame.R, Frame.X, Frame.Y, Frame.Z,
    Nine.TypeII.ptD, Nine.TypeII.ptE, Nine.TypeII.ptB, Nine.TypeII.ptC] <;> rfl

theorem TriangleBox.point_eval (box : TriangleBox) (F : Frame) (i : ℕ) :
    ptEval (box.z F) box.point i = F.cloud i :=
  box.pointFin_eval F (Fin.ofNat 10 i)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
