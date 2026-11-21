module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Bounds
public import Heilbronn.Ten.Hulls.EndpointCapacity
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry

/-! The lower central strip and the upper wedge of the side-pair placement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "A" => ((0,a) : Point)
local notation "B" => ((b,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "E" => ((1,e) : Point)
local notation "F" => ((f,1) : Point)
local notation "Q" => X 1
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

theorem Setting.lower_central (S : Setting a h b c e f X) :
    0 < sarea A C P ∧ 0 < sarea H B P := by
  obtain ⟨_,_,hh,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hhc : h*c ≤ 77/125 := (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le : h*c ≤ c).trans
      S.bottom_ceiling
  have hno : ¬ (sarea A C P < 0 ∨ sarea H B P < 0) := fun he => by
    have hbad := S.ear_cost he
    linarith only [hhc,hbad]
  have hAC : sarea A C P ≠ 0 := S.domain.nonzero (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHB : sarea H B P ≠ 0 := S.domain.nonzero (a := 5) (b := 1) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨lt_of_le_of_ne (not_lt.mp (fun hn => hno (Or.inl hn))) hAC.symm,
    lt_of_le_of_ne (not_lt.mp (fun hn => hno (Or.inr hn))) hHB.symm⟩

theorem Setting.lower_in_HAC (S : Setting a h b c e f X) : InTriangle P H A C :=
  ⟨S.lower.1,S.lower_central.1,S.lower.2.2.2⟩

theorem Setting.e_floor (S : Setting a h b c e f X) : 6940/8963 ≤ e := by
  have hb := (lower_contacts_gt S.anchors S.clearance).2
  obtain ⟨ha,_,_,_,_,_,hae,_,_,_⟩ := S.anchors
  nlinarith only [S.side_support,mul_nonneg (ha.trans_le hae).le (sub_nonneg.mpr hb.le)]

theorem Setting.upper_in_HCE (S : Setting a h b c e f X) : InTriangle Q H C E := by
  have hn : sarea H E Q ≠ 0 := S.domain.nonzero (a := 5) (b := 3) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨S.upper.1,S.upper.2.1,?_⟩
  rw [sarea_swap₁₂]
  apply neg_pos.mpr
  refine hn.lt_or_gt.resolve_right ?_
  intro hh
  have hi : InTriangle Q H E F := ⟨hh,S.upper.2.2.1,S.upper.2.2.2⟩
  have ht := S.domain.triangle_cost (a := 5) (b := 3) (c := 4) (ps := [7])
    (by decide) (by decide) (by decide) (fun j hj => by
      simp only [List.mem_singleton] at hj
      subst j
      exact Or.inl hi)
  change (↑(OneCorner.Pentagon.triangleCost 1) : ℝ) ≤ |sarea H E F| at ht
  rw [abs_of_pos (inTri_pos hi)] at ht
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at ht
  obtain ⟨_,_,_,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  unfold sarea at ht
  nlinarith only [ht,S.e_floor,mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr heh)]

theorem Setting.BE_positive (S : Setting a h b c e f X) (i : Fin 2) :
    0 < sarea B E (X (i.castLE (by decide))) := by
  let j := i.castLE (by decide : 2 ≤ 4)
  open LowerUpperPairSide in
  have hj : pointAt a h b c e f X (6+i.val) = X j := by fin_cases i <;> rfl
  have hn := S.domain.nonzero (a := 1) (b := 3) (c := 6+i.val)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by omega)
  rw [hj] at hn
  change sarea B E (X j) ≠ 0 at hn
  change 0 < sarea B E (X j)
  refine hn.lt_or_gt.resolve_left ?_
  intro hp
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  have hb₁ := hbc.trans hc
  have h₀ : 0 < sarea E B (1,0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr hb₁)]
  have inside {Y : Point} (hY : Y ∈ unitSquare) (ht : sarea B E Y < 0) :
      Y ∈ convexHull ℝ ({E,B,(1,0)} : Set Point) := by
    refine mem_convexHull_of_sarea h₀ ?_ ?_ ?_
    · unfold sarea
      simpa only [sub_zero,zero_mul] using mul_nonneg (sub_nonneg.mpr hb₁.le) hY.2.2.1
    · unfold sarea
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hY.2.1)]
    · rw [sarea_swap₁₂]
      exact (neg_pos.mpr ht).le
  have hC := inside (Y := C) ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
    (by unfold sarea; nlinarith only [mul_pos he (sub_pos.mpr hbc)])
  have hR := inside (S.square 2)
    (UpperSidePairTop.right_diagonal_signs S.anchors (S.square 2) S.outerR).2.2.1
  have hS := inside (S.square 3)
    (UpperSidePairTop.right_diagonal_signs S.anchors (S.square 3) S.rightS).2.2.1
  have hP := inside (S.square j) hp
  have ha' : sarea E B (1,0) ≤ (1-s)^2 := by
    unfold sarea
    have hl := (lower_contacts_gt S.anchors S.clearance).2
    nlinarith only [mul_le_mul S.right_ceiling (sub_le_sub_left hl.le 1)
      (sub_nonneg.mpr hb₁.le) (by norm_num : (0:ℝ) ≤ 907/1000)]
  have hm : 93/2000 ≤ minTriangleArea ![E,B,C,X j,X 2,X 3] := by
    refine min_sub S.cloud_clearance _ ![3,1,2,⟨6+i.val,by omega⟩,8,9] (by decide) ?_ ?_
    · fin_cases i <;> decide
    · intro k
      fin_cases i <;> fin_cases k <;> rfl
  exact endpoint_six_small h₀ ha' hC hP hR hS hm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
