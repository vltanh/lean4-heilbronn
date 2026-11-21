module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.ContactBounds
public import Heilbronn.Ten.SixBoundary.LowerCoordinateBounds

/-! The virtual lower container and the sharper cost of an occupied ear. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "A" => ((0,a) : Point)
local notation "B" => ((b,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "O" => ((0,0) : Point)
local notation "P" => X 0
local notation "s" => (93/1000 : ℝ)

theorem Setting.lower_cost (S : Setting a h b c e f X) : (1457/250)*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have ht : 0 < sarea C H O := by
    unfold sarea
    nlinarith only [mul_pos hh hc]
  have hA : A ∈ convexHull ℝ ({C,H,O} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea]) (by simp [sarea]; positivity)
      (by unfold sarea; nlinarith only [mul_pos hc (sub_pos.mpr hah)])
  have hB : B ∈ convexHull ℝ ({C,H,O} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea]; positivity) (by simp [sarea])
      (by unfold sarea; nlinarith only [mul_pos hh (sub_pos.mpr hbc)])
  have hP : P ∈ convexHull ℝ ({C,H,O} : Set Point) :=
    mem_convexHull_of_sarea ht
      (by unfold sarea; nlinarith only [mul_nonneg hh.le (S.free_open 0).1.le])
      (by unfold sarea; nlinarith only [mul_nonneg hc.le (S.free_open 0).2.2.1.le]) S.lower.2.2.2.le
  have hm : 93/2000 ≤ minTriangleArea ![C,H,A,B,P] :=
    min_sub S.cloud_clearance _ ![2,5,0,1,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hbound := Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ hA hB hP
  rw [triangleArea_eq,abs_of_pos ht] at hbound
  unfold sarea at hbound
  have hcost : s ≤ Nine.TypeII.kEnd*(h*c) := by nlinarith only [hm,hbound]
  have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hinv : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsq]
  have hscale := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hinv,one_mul] at hscale
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hscale,hroot]

theorem Setting.ear_cost (S : Setting a h b c e f X)
    (hEar : sarea A C P < 0 ∨ sarea H B P < 0) : (149/20)*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  obtain ⟨hABC,hABH⟩ := lower_ear_bounds S.anchors S.clearance
  have hA : 0 ≤ a*(c-b) := mul_nonneg ha.le (sub_nonneg.mpr hbc.le)
  have hB : 0 ≤ b*(h-a) := mul_nonneg hb.le (sub_nonneg.mpr hah.le)
  have hcost : 4*s ≤ a*(c-b)+b*(h-a) ∧ 3*s^2 ≤ (a*(c-b))*(b*(h-a)) := by
    rcases hEar with hEar | hEar
    · have hinside : InTriangle P A B C := ⟨S.lower.2.1,S.lower.2.2.1,by
        rw [sarea_swap₁₂]; exact neg_pos.mpr hEar⟩
      have ht := S.domain.triangle_cost (a := 0) (b := 1) (c := 2) (ps := [6])
        (by decide) (by decide) (by decide) (fun j hj => by
          simp only [List.mem_singleton] at hj
          subst j
          exact Or.inl hinside)
      change (↑(OneCorner.Pentagon.triangleCost 1) : ℝ) ≤ |sarea A B C| at ht
      norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at ht
      rw [abs_of_pos (inTri_pos hinside)] at ht
      unfold sarea at ht
      have ht' : 3*s ≤ a*(c-b) := by linarith only [ht]
      exact ⟨by linarith only [ht',hABH],by nlinarith only [mul_le_mul ht' hABH (by norm_num : 0 ≤ s) hA]⟩
    · have hinside : InTriangle P H A B := ⟨S.lower.1,S.lower.2.1,by
        rw [sarea_swap₁₂]; exact neg_pos.mpr hEar⟩
      have ht := S.domain.triangle_cost (a := 5) (b := 0) (c := 1) (ps := [6])
        (by decide) (by decide) (by decide) (fun j hj => by
          simp only [List.mem_singleton] at hj
          subst j
          exact Or.inl hinside)
      change (↑(OneCorner.Pentagon.triangleCost 1) : ℝ) ≤ |sarea H A B| at ht
      norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at ht
      rw [abs_of_pos (inTri_pos hinside)] at ht
      unfold sarea at ht
      have ht' : 3*s ≤ b*(h-a) := by linarith only [ht]
      exact ⟨by linarith only [hABC,ht'],by nlinarith only [mul_le_mul hABC ht' (by norm_num : 0 ≤ 3*s) hA]⟩
  have hpos : 0 ≤ a*b+(h-a)*(c-b) :=
    add_nonneg (mul_nonneg ha.le hb.le) (mul_nonneg (sub_nonneg.mpr hah.le) (sub_nonneg.mpr hbc.le))
  have hsquare : ((69/20)*s)^2 ≤ (a*b+(h-a)*(c-b))^2 := by
    nlinarith only [hcost.2,sq_nonneg (a*b-(h-a)*(c-b))]
  nlinarith only [hcost.1,le_of_sq_le_sq hsquare hpos]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
