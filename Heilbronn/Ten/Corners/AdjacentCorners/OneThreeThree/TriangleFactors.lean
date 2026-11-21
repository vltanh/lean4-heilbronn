module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleBox
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MetricGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Determinants

/-!
# The named factors of the triangular-right rows
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Cert Cert.Expr

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((933 : ℝ) / 125)
local notation "γ" => ((4427 : ℝ) / 500)

def TriangleBox.area (box : TriangleBox) (t : Bracket) : Expr :=
  esarea (box.point t.1) (box.point t.2.1) (box.point t.2.2)

theorem TriangleBox.area_eval (box : TriangleBox) (F : Frame) (t : Bracket) :
    (box.area t).eval (box.z F) = t.eval F.cloud := by
  rw [area, eval_esarea]
  change sarea (ptEval (box.z F) box.point t.1) (ptEval (box.z F) box.point t.2.1)
    (ptEval (box.z F) box.point t.2.2) = t.eval F.cloud
  simp only [box.point_eval, Bracket.eval]

def TriangleBox.affine (box : TriangleBox) (i : ℕ) : Expr :=
  if h : i < 24 then
    let j : Fin 14 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then triangleCoord box j - k (box.bounds j).1 else k (box.bounds j).2 - triangleCoord box j
  else if i = 24 then triangleCoord box 7 - triangleCoord box 5 - k (186 / 1000)
  else triangleCoord box 7 - triangleCoord box 9 - k (186 / 1000)

def TriangleBox.ebhCap : TriangleBox → ℚ
  | .global => 0
  | .e1 => 578 / 1000
  | .e2 => 304 / 1000
  | .e3 => 187 / 1000

inductive TriangleFactor
  | affine (i : ℕ)
  | triangle (vertices : Bracket) (positive : Bool) (inside : InteriorLabels)
  | rightHull
  | quad (vertices : Quad) (inside : InteriorLabels)
  | ear (outer inner : Bracket) (i : Fin 3)
  | connector (outer inner : Bracket)
  | center (outer inner : Bracket)
  | ebhCap

def TriangleFactor.expression (box : TriangleBox) : TriangleFactor → Expr
  | .affine i => box.affine i
  | .triangle t sg xs => (if sg then box.area t else 0 - box.area t) - k xs.triangleCost
  | .rightHull => box.area (2,3,5) - k ((933 / 125) * (93 / 1000))
  | .quad (a,b,c,d) xs => box.area (a,b,c) + box.area (a,c,d) - k xs.quadCost
  | .ear outer inner i => box.area outer - box.area (earBracket outer inner i) - k ((3927 / 500) * (93 / 1000))
  | .connector outer inner =>
    let (a,b,c) := connectors outer inner
    box.area a + box.area b + box.area c - k ((2427 / 500) * (93 / 1000))
  | .center _ inner => k ((8 / 5) * (93 / 1000)) - box.area (middleFace inner)
  | .ebhCap => k box.ebhCap - box.area (1,2,3)

def TriangleFactor.ready (box : TriangleBox) (tb : List SFact) : TriangleFactor → Bool
  | .affine i => i ≤ 25
  | .triangle t sg xs => triangleMetricReady tb t sg xs
  | .rightHull => true
  | .quad t xs => quadMetricReady tb t xs
  | .ear outer inner _ | .connector outer inner | .center outer inner => meshBudgetReady tb outer inner
  | .ebhCap => !(box == .global)

variable {F : Frame}

theorem ebh_cap_sound (T : TriangleRight F) (ec : ECCut) (hec : ec.holds F)
    (box : TriangleBox) (he : box.eligible ec = true) (hg : !(box == .global) = true) :
    sarea F.E F.B F.H ≤ (box.ebhCap : ℝ) := by
  rw [eb_area]
  have hb := triangular_bk_cap T
  have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have a := mul_le_mul_of_nonneg_left (show F.H.1 - F.b ≤ 1 - F.b by linarith only [H1]) F.left_pos.le
  have b₀ := (triangular_l_b_floor T).2
  cases box <;> cases ec <;> norm_num [TriangleBox.eligible, BEq.beq] at he
  all_goals try (norm_num [BEq.beq] at hg)
  all_goals norm_num [TriangleBox.ebhCap]
  · have b := (triangle_E1_contact T hec).2
    have xl := mul_le_mul_of_nonneg_right (triangular_l_cap T).le (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [hb, a, xl, b]
  · have xl := mul_le_mul_of_nonneg_right (triangle_E2_contact F hec) (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [hb, a, xl, b₀]
  · have xl := mul_le_mul_of_nonneg_right (triangle_E3_contact F hec) (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [hb, a, xl, b₀]

theorem affine_factor_sound (T : TriangleRight F) (ec : ECCut) (hec : ec.holds F)
    (box : TriangleBox) (he : box.eligible ec = true) (i : ℕ) (hi : i ≤ 25) :
    0 ≤ (box.affine i).eval (box.z F) := by
  by_cases h : i < 24
  · by_cases even : i % 2 = 0
    · simp only [TriangleBox.affine, dite_eq_left h, ite_eq_left even, eval_minus, eval_k, triangleCoord_eval]
      exact sub_nonneg.mpr (triangleBox_sound T ec hec box he _).1
    · simp only [TriangleBox.affine, dite_eq_left h, ite_eq_right even, eval_minus, eval_k, triangleCoord_eval]
      exact sub_nonneg.mpr (triangleBox_sound T ec hec box he _).2
  · have cases : i = 24 ∨ i = 25 := by omega
    rcases cases with rfl | rfl <;> norm_num [TriangleBox.affine, triangleCoord_eval, triangleRaw]
    · linarith only [(central_bounds F).y_minus_x]
    · linarith only [(central_bounds F).y_minus_z]

theorem triangleFactor_sound (T : TriangleRight F) (ec : ECCut) (hec : ec.holds F)
    (box : TriangleBox) (he : box.eligible ec = true) {tb : List SFact}
    (h : AllHold (SFact.Holds F.cloud) tb) (f : TriangleFactor) (hf : f.ready box tb = true) :
    0 ≤ (f.expression box).eval (box.z F) := by
  cases f with
  | affine i =>
    exact affine_factor_sound T ec hec box he i (decide_eq_true_eq.mp hf)
  | triangle t sg xs =>
    have cost := triangleMetricReady_sound F h hf
    cases sg <;> simp only [TriangleFactor.expression, eval_minus, eval_zero, eval_k, box.area_eval,
      Bool.false_eq_true, ite_false, ite_true, sgArea, zero_sub] at cost ⊢ <;> linarith only [cost]
  | rightHull =>
    norm_num [TriangleFactor.expression, box.area_eval, Bracket.eval]
    have e : sarea F.B F.H F.C = rightTriangleArea F := sarea_cycle F.C F.B F.H
    have floor := right_triangle_cost T.hull
    change 86769 / 125000 ≤ sarea F.B F.H F.C
    linarith only [e,floor]
  | quad t xs =>
    rcases t with ⟨a,b,c,d⟩
    have cost := quadMetricReady_sound F h hf
    simp only [TriangleFactor.expression, eval_plus, eval_minus, eval_k, box.area_eval, Bracket.eval]
    linarith only [cost]
  | ear outer inner i =>
    have m := meshBudgetReady_sound F h hf
    simp only [TriangleFactor.expression, eval_minus, eval_k, box.area_eval, Bracket.eval]
    fin_cases i
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.1) (F.cloud outer.2.1) (F.cloud inner.2.2) - _
      linarith only [m.earAB]
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.2.1) (F.cloud outer.2.2) (F.cloud inner.1) - _
      linarith only [m.earBC]
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.2.2) (F.cloud outer.1) (F.cloud inner.2.1) - _
      linarith only [m.earCA]
  | connector outer inner =>
    have m := meshBudgetReady_sound F h hf
    simp only [TriangleFactor.expression, connectors, eval_plus, eval_minus, eval_k, box.area_eval, Bracket.eval]
    linarith only [m.connectors]
  | center outer inner =>
    have m := meshBudgetReady_sound F h hf
    simp only [TriangleFactor.expression, middleFace, eval_minus, eval_k, box.area_eval, Bracket.eval]
    linarith only [m.center]
  | ebhCap =>
    simp only [TriangleFactor.expression, eval_minus, eval_k, box.area_eval, Bracket.eval]
    exact sub_nonneg.mpr (ebh_cap_sound T ec hec box he hf)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
