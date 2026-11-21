module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OneArc
public import Heilbronn.Ten.Hulls.EndpointCapacity

/-! Endpoint triangle exclusions for the lower-left and upper-left two-vertex arcs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open Nine.RadialCatalogue (InPolygon)
open EightBoundary (lineWord lineWord_true lineWord_false)

local notation "s" => (93 / 1000 : ℝ)

def twoCap (W : Fin 8 → Point) (i : Fin 8) : Set Point :=
  convexHull ℝ ({W (i-1),W i,W (i+1),W (i+2)} : Set Point)

private theorem neighbours_two : ∀ i,
    arcWord i 1 (i-1) = false ∧ arcWord i 1 i = true ∧
    arcWord i 1 (i+1) = true ∧ arcWord i 1 (i+2) = false := by decide +kernel

private theorem contain_of_two {W : Fin 8 → Point} {X Y : Point}
    (hX : InPolygon W X) (hY : InPolygon W Y) (i : Fin 8)
    (h : ∀ j, lineWord W X Y j = arcWord i 1 j)
    (hn : ∀ j, sarea X Y (W j) ≠ 0) : X ∈ twoCap W i ∧ Y ∈ twoCap W i := by
  obtain ⟨hprev,hi,hnext,hafter⟩ := neighbours_two i
  have h₁ := (lineWord_false (hn (i-1))).mp ((h (i-1)).trans hprev)
  have h₂ := lineWord_true.mp ((h i).trans hi)
  have h₃ := lineWord_true.mp ((h (i+1)).trans hnext)
  have h₄ := (lineWord_false (hn (i+2))).mp ((h (i+2)).trans hafter)
  have hafter := hX (i+1)
  have hprev := hY (i-1)
  rw [finRotate_apply,show i+1+1 = i+2 by abel] at hafter
  rw [finRotate_apply,sub_add_cancel] at hprev
  unfold twoCap
  exact EightBoundary.cap_contains_of_crossing_edges (A := W (i+1)) (B := W (i+2)) (C := W (i-1)) (D := W i)
    (by simp) (by simp) (by simp) (by simp) hafter hprev h₃ h₄ h₁ h₂

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G
local notation "Q" => sevenConfig a h b c d e f G O P

/-- The two points lie in the actual quadrilateral cut out by the short arc. -/
theorem Setting.in_two_cap (S : Setting a h b c d e f G O P) (i : Fin 8) (reverse : Bool)
    (hs : ∀ j, xor reverse (lineWord V O P j) = arcWord i 1 j) : O ∈ twoCap V i ∧ P ∈ twoCap V i := by
  have hO : InPolygon V O := S.in_octagon 8 (by decide) S.O_in
  have hP : InPolygon V P := S.in_octagon 9 (by decide) S.P_in
  have hn := S.nonzero_line
  cases reverse
  · exact contain_of_two hO hP i (fun j => by simpa using hs j) hn
  · have hw (j : Fin 8) : lineWord V P O j = arcWord i 1 j := by
      rw [swap_word hn]
      simpa using hs j
    exact (contain_of_two hP hO i hw (fun j => by rw [sarea_swap₁₂,neg_ne_zero]; exact hn j)).symm

private theorem lower_endpoint (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 0) (hP : P ∈ twoCap V 0) : False := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  let T := convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point)
  have hdet : sarea (c,0) (0,h) (0,0) = h*c := by simp [sarea]
  have hpos : 0 < sarea (c,0) (0,h) (0,0) := by
    rw [hdet]; exact mul_pos (ha.trans hah) (hb.trans hbc)
  have hA : (0,a) ∈ T := by
    apply mem_convexHull_of_sarea hpos
    · simp [sarea]
    · simpa [sarea] using mul_nonneg (hb.trans hbc).le ha.le
    · simp [sarea]
      nlinarith only [mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hah.le)]
  have hB : (b,0) ∈ T := by
    apply mem_convexHull_of_sarea hpos
    · simpa [sarea] using mul_nonneg (ha.trans hah).le hb.le
    · simp [sarea]
    · simp [sarea]
      nlinarith only [mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hbc.le)]
  have hsub : twoCap V 0 ⊆ T := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    change ({(0,h),(0,a),(b,0),(c,0)} : Set Point) ⊆ T
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨subset_convexHull ℝ _ (by simp),hA,hB,subset_convexHull ℝ _ (by simp)⟩
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  simp [capHull,sarea] at hFGH hCDE
  have hh' : h ≤ 1-s := by
    nlinarith only [hFGH,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le),
      mul_nonneg (hb.le.trans hbf) (sub_nonneg.mpr S.G_open.2.2.2.le),
      mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr hh.le)]
  have hc' : c ≤ 1-s := by
    nlinarith only [hCDE,mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ 1-e+d by linarith only [hd,he])]
  have harea : sarea (c,0) (0,h) (0,0) ≤ (1-s)^2 := by
    rw [hdet,pow_two]
    exact mul_le_mul hh' hc' (hb.trans hbc).le (by norm_num)
  let sel : Fin 6 → Fin 10 := ![3,1,0,2,8,9]
  have hm : 93/2000 ≤ minTriangleArea ![(c,0),(0,h),(0,a),(b,0),O,P] :=
    min_sub (threshold_lt_Astar.le.trans S.clearance) _ sel (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [sel,sevenConfig])
  exact endpoint_six_small hpos harea hA hB (hsub hO) (hsub hP) hm

private theorem upper_endpoint (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 6) (hP : P ∈ twoCap V 6) : False := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  let T := convexHull ℝ ({(0,a),(f,1),(0,1)} : Set Point)
  have hf := hb.trans_le hbf
  have hdet : sarea (0,a) (f,1) (0,1) = f*(1-a) := by simp [sarea]
  have hpos : 0 < sarea (0,a) (f,1) (0,1) := by
    rw [hdet]; exact mul_pos hf (sub_pos.mpr (hah.trans hh))
  have hH : (0,h) ∈ T := by
    apply mem_convexHull_of_sarea hpos
    · simp [sarea]
      nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hh.le)]
    · simp [sarea]
    · simp [sarea]
      exact mul_nonneg hf.le (sub_nonneg.mpr hah.le)
  have hG : G ∈ T := by
    apply mem_convexHull_of_sarea hpos
    · simp [sarea]
      nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr S.G_open.2.2.2.le)]
    · simp [sarea]
      nlinarith only [mul_nonneg (show 0 ≤ 1-a by linarith only [hah,hh]) S.G_open.1.le]
    · exact (S.hull_convex 0 5 6 (by decide) (by decide)).le
  have hsub : twoCap V 6 ⊆ T := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    change ({(f,1),G,(0,h),(0,a)} : Set Point) ⊆ T
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨subset_convexHull ℝ _ (by simp),hG,hH,subset_convexHull ℝ _ (by simp)⟩
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  simp [capHull,sarea] at hABC hCDE
  have ha' : s ≤ a := by nlinarith only [hABC,mul_nonneg ha.le (show 0 ≤ 1-c+b by linarith only [hb,hc])]
  have hf' : f ≤ 1-s := by
    nlinarith only [hfc,hCDE,mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ 1-e+d by linarith only [hd,he])]
  have harea : sarea (0,a) (f,1) (0,1) ≤ (1-s)^2 := by
    rw [hdet,pow_two]
    exact mul_le_mul hf' (by linarith only [ha']) (by linarith only [hah,hh]) (by norm_num)
  let sel : Fin 6 → Fin 10 := ![0,6,1,7,8,9]
  have hm : 93/2000 ≤ minTriangleArea ![(0,a),(f,1),(0,h),G,O,P] :=
    min_sub (threshold_lt_Astar.le.trans S.clearance) _ sel (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [sel,sevenConfig])
  exact endpoint_six_small hpos harea hH hG (hsub hO) (hsub hP) hm

/-- The corner arcs AB and GH are excluded by their endpoint containers. -/
theorem Setting.no_two_in_left_caps (S : Setting a h b c d e f G O P) (i : Fin 8)
    (hO : O ∈ twoCap V i) (hP : P ∈ twoCap V i) (hi : i = 0 ∨ i = 6) : False := by
  rcases hi with rfl | rfl
  · exact lower_endpoint S hO hP
  · exact upper_endpoint S hO hP

theorem Setting.no_two_arc_left_corners (S : Setting a h b c d e f G O P) (i : Fin 8) (reverse : Bool)
    (hs : ∀ j, xor reverse (lineWord V O P j) = arcWord i 1 j) (hi : i = 0 ∨ i = 6) : False := by
  obtain ⟨hO,hP⟩ := S.in_two_cap i reverse hs
  exact S.no_two_in_left_caps i hO hP hi

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
