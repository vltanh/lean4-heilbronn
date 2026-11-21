module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.RightHull
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportCells

/-!
# Choosing the right interior point in the triangular hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)
local notation "κ" => ((933 : ℝ) / 125)

variable {F : Frame}

/-- R has the smaller barycentric coordinate at C of the two interior right points. -/
structure TriangleRight (F : Frame) : Prop where
  hull : RightTriangle F
  smaller : sarea F.B F.H F.R ≤ sarea F.B F.H F.G

theorem choose_right (h : RightTriangle F) : ∃ G : Frame, TriangleRight G := by
  rcases le_total (sarea F.B F.H F.R) (sarea F.B F.H F.G) with lower | upper
  · exact ⟨F, h, lower⟩
  · let G := F.reorder ![0, 2, 1] (by decide)
    exact ⟨G, ⟨h.r_inside,h.g_inside⟩, upper⟩

def rightTriangleArea (F : Frame) : ℝ := sarea F.C F.B F.H

theorem right_triangle_cost (h : RightTriangle F) : κ * σ < rightTriangleArea F := by
  have f : τ ≤ minTriangleArea ![F.C,F.B,F.H,F.G,F.R] :=
    min_sub F.floor _ ![3,2,7,8,9] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hb := two_ccw (by norm_num : 0 < τ) h.g_inside h.r_inside f
  have k := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
  unfold Ktwo at k
  unfold rightTriangleArea
  linarith only [hb,k]

theorem right_triangle_wall (F : Frame) :
    rightTriangleArea F ≤ (1 - F.b) * (1 - F.H.2) := by
  unfold rightTriangleArea
  rw [F.right_area]
  have r : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  linarith only [r]

theorem smaller_height (T : TriangleRight F) : (273 / 100 : ℝ) * σ ≤ (1 - F.b) * (1 - F.R.2) := by
  let Ω := rightTriangleArea F
  obtain ⟨a,b,c,a0,b0,c0,abc,eg⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle T.hull.g_inside)
  obtain ⟨d,e,f,d0,e0,f0,def₀,er⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle T.hull.r_inside)
  have Ω0 : 0 < Ω := F.right_ccw 0
  have lhs : sarea F.B F.H F.R = d * Ω := by
    rw [er, show e = 1-d-f by linarith only [def₀]]
    unfold Ω rightTriangleArea sarea
    ring
  have rhs : sarea F.B F.H F.G = a * Ω := by
    rw [eg, show b = 1-a-c by linarith only [abc]]
    unfold Ω rightTriangleArea sarea
    ring
  have n := T.smaller
  rw [lhs,rhs] at n
  have ad := le_of_mul_le_mul_right n Ω0
  have hg : 0 ≤ b ∧ 0 ≤ c ∧ b ≤ 1-d ∧ c ≤ 1-d := ⟨b0,c0,by linarith only [abc,ad,c0],
    by linarith only [abc,ad,b0]⟩
  have hr : e ≤ 1-d ∧ f ≤ 1-d := ⟨by linarith only [def₀,f0],by linarith only [def₀,e0]⟩
  have sd : 0 ≤ 1 - d := by linarith only [def₀,e0,f0]
  have area : sarea F.C F.G F.R = (b*f-c*e)*Ω := by
    rw [eg, er, show a = 1-b-c by linarith only [abc], show d = 1-e-f by linarith only [def₀]]
    unfold Ω rightTriangleArea sarea
    ring
  have am := two_le_abs (area_of_le_min F.floor (3 : Fin 10) 8 9)
  change 2 * τ ≤ |sarea F.C F.G F.R| at am
  rw [area, abs_mul, abs_of_pos Ω0] at am
  have q := mul_le_mul hg.2.2.1 hr.2 f0 sd
  have q' := mul_le_mul hg.2.2.2 hr.1 e0 sd
  have al : |b*f-c*e| ≤ (1-d)^2 :=
    abs_le.mpr ⟨by linarith only [q',mul_nonneg b0 f0],by linarith only [q,mul_nonneg c0 e0]⟩
  have w := mul_le_mul_of_nonneg_right al Ω0.le
  have w0 : 0 ≤ (1 - F.b) * (1 - F.H.2) := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le)
    (sub_nonneg.mpr (F.right_mem 0).2.2.2)
  have ww := mul_le_mul_of_nonneg_left (right_triangle_wall F) (sq_nonneg (1-d))
  change (1-d)^2 * Ω ≤ (1-d)^2 * ((1 - F.b) * (1 - F.H.2)) at ww
  have weq : σ ≤ (1-d)^2 * ((1 - F.b) * (1 - F.H.2)) := by linarith only [am,w,ww]
  have m := mul_le_mul_of_nonneg_right weq w0
  have cap := right_triangle_cost T.hull
  have h : (273 / 100 * σ)^2 ≤ (((1 - F.b) * (1 - F.H.2)) * (1-d))^2 := by
    have hh := mul_le_mul_of_nonneg_left (right_triangle_wall F) (by norm_num : 0 ≤ σ)
    change κ * σ < Ω at cap
    change σ * Ω ≤ _ at hh
    linarith only [cap,m,hh]
  have big := le_of_sq_le_sq h (mul_nonneg w0 sd)
  have hy : F.R.2 = d + f * F.H.2 := by
    have h := congrArg Prod.snd er
    simpa [Frame.C,Frame.B,ptC,ptB] using h
  have capr : F.R.2 ≤ d + (1 - d) * F.H.2 := by
    have h := mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1)
    linarith only [hy,h]
  have h := mul_le_mul_of_nonneg_left capr (sub_nonneg.mpr F.bottom_lt.le)
  linarith only [big,h]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
