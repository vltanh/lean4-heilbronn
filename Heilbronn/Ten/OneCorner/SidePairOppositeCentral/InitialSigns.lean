module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! Common and case-specific signs preceding the central alternatives' sign traces. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Cover SignTrace
open Nine.SixBoundary (transpose)
open EightBoundary (sarea_nonneg_of_hull)

section
variable {x : ℕ → ℝ} {lowerPoint : Bool}

local notation "O" => cloud x 0
local notation "H" => cloud x 1
local notation "C" => cloud x 2
local notation "D" => cloud x 3
local notation "F" => cloud x 4
local notation "Y" => cloud x 5
local notation "Z" => cloud x 6
local notation "P" => cloud x 7
local notation "Q" => cloud x 8
local notation "R" => cloud x 9

theorem Placement.ohoc (p : Placement lowerPoint x) {i : Fin 10} (hi : 5 ≤ i.val) :
    sarea O H (cloud x i) < 0 ∧ 0 < sarea O C (cloud x i) := by
  have ⟨h₁, h₂⟩ := p.coordinate_clearance hi
  change sarea (0,0) (0,x 0) (cloud x i) < 0 ∧ 0 < sarea (0,0) (x 1,0) (cloud x i)
  simp only [sarea, sub_zero, zero_mul, zero_sub]
  constructor <;> linarith only [h₁, h₂]

theorem Placement.above_od (p : Placement lowerPoint x) (hx : Box lowerPoint x)
    {i : Fin 10} (hi : i = 5 ∨ i = 6) : 0 < sarea O D (cloud x i) := by
  by_contra! hd
  have hD := p.anchors.1
  have hP := (rightSigns p.anchors (p.inSquare 7) p.pCell).od
  have hQ := (rightSigns p.anchors (p.inSquare 8) p.qCell).od
  let W : Point := (1, 0)
  have e : sarea D O W = x 2 := by simp [cloud, physicalPoint, sarea, W]
  have hmemC : C ∈ unitSquare := p.inSquare 2
  have hCD : sarea O D C ≤ 0 := by
    change sarea (0,0) (1,x 2) (x 1,0) ≤ 0
    simp [sarea]
    exact mul_nonneg hD.le hmemC.1
  have hmin : 93 / 2000 ≤ minTriangleArea ![D, O, C, P, Q, cloud x i] := by
    rcases hi with rfl | rfl
    · exact min_sub p.minArea _ ![3, 0, 2, 7, 8, 5] (by decide) (by decide)
        (by intro j; fin_cases j <;> rfl)
    · exact min_sub p.minArea _ ![3, 0, 2, 7, 8, 6] (by decide) (by decide)
        (by intro j; fin_cases j <;> rfl)
  have hu : sarea D O W ≤ (1 - 93 / 1000) ^ 2 := by
    rw [e]
    exact (hx 2).2.trans (by norm_num [high])
  exact endpoint_six_small (by rwa [e]) hu (virtual_right hD hmemC hCD)
    (virtual_right hD (p.inSquare 7) hP.le) (virtual_right hD (p.inSquare 8) hQ.le)
    (virtual_right hD (p.inSquare i) hd) hmin

theorem Placement.left_coordinates (p : Placement lowerPoint x) : x 12 < x 3 ∧ x 0 < x 13 := by
  have hcap := p.left_cap_factors
  constructor <;> linarith only [hcap.1, hcap.2]

theorem Placement.right_coordinates (p : Placement lowerPoint x) {i : Fin 10}
    (hi : 5 ≤ i.val) (hI : InCell (x 0) (x 1) (x 2) (x 3) (cloud x i) .right) :
    x 1 < (cloud x i).1 ∧ (cloud x i).2 < x 2 := by
  have hcap := p.right_caps_factors hi hI
  constructor <;> linarith only [hcap.1, hcap.2]

theorem Placement.hr_nonpos (p : Placement lowerPoint x) {V : Point}
    (hm : V ∈ convexHull ℝ ({O,H,C,D,F} : Set Point)) : sarea H R V ≤ 0 := by
  have l := p.left_coordinates
  have hRF := (leftSigns p.anchors (p.inSquare 9) p.rCell).hf
  have hh := p.anchors.1.trans_le p.anchors.2.1
  have hc := p.anchors.2.2.2.1.trans_le p.anchors.2.2.2.2.1
  have hr : 0 ≤ x 12 := (p.inSquare 9).1
  have negative (A : Point) (hA : A = O ∨ A = H ∨ A = C ∨ A = D ∨ A = F) :
      0 ≤ sarea R H A := by
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · simp [cloud, physicalPoint, sarea]
      nlinarith only [mul_nonneg hh.le hr]
    · simp [sarea_self₂₃]
    · simp [cloud, physicalPoint, sarea]
      nlinarith only [mul_nonneg hh.le hr, mul_nonneg (sub_nonneg.mpr l.2.le) hc.le]
    · simp [cloud, physicalPoint, sarea]
      nlinarith only [mul_nonneg (sub_nonneg.mpr p.anchors.2.1) hr, l.2]
    · rw [← sarea_cycle R H F]
      exact hRF.le
  have hn := sarea_nonneg_of_hull hm (fun A hA => negative A (by simpa only
    [Set.mem_insert_iff, Set.mem_singleton_iff] using hA))
  rw [sarea_swap₁₂]
  exact neg_nonpos.mpr hn

theorem Placement.below_or (p : Placement lowerPoint x) (hx : Box lowerPoint x) {i : Fin 10}
    (hi : i = 5 ∨ i = 6) (hm : cloud x i ∈ convexHull ℝ ({O,H,C,D,F} : Set Point)) :
    0 < sarea O (cloud x i) R := by
  have ne0 : (0 : Fin 10) ≠ i := by rcases hi with rfl | rfl <;> decide
  have ne1 : (1 : Fin 10) ≠ i := by rcases hi with rfl | rfl <;> decide
  have ne9 : (9 : Fin 10) ≠ i := by rcases hi with rfl | rfl <;> decide
  have hor := p.nonzero (a := 0) (b := 9) (c := i) (by decide) ne9 ne0
  have hoh := (p.ohoc (i := i) (by rcases hi with rfl | rfl <;> decide)).1
  have hrh := p.hr_nonpos hm
  have hrh' : 0 < sarea R H (cloud x i) := by
    rw [sarea_swap₁₂, neg_pos]
    exact lt_of_le_of_ne hrh (p.nonzero (by decide : (1 : Fin 10) ≠ 9) ne9 ne1)
  rcases lt_or_gt_of_ne hor with hn | hp
  · rw [sarea_swap₂₃, neg_pos]
    exact hn
  have hHO : 0 < sarea H O (cloud x i) := by rw [sarea_swap₁₂, neg_pos]; exact hoh
  have hcost := occupied_triangle_cost p (a := 0) (b := 9) (c := 1)
    (by decide) (by decide) (by decide) ne0 ne9 ne1 ⟨hp, hrh', hHO⟩
  have e : sarea O R H = x 12 * x 0 := by simp [cloud, physicalPoint, sarea]
  rw [e] at hcost
  have hbound := mul_le_mul (hx 12).2 (hx 0).2 (p.inSquare 1).2.2.1
    (by norm_num [high] : 0 ≤ (high lowerPoint 12 : ℝ))
  norm_num [high] at hbound
  linarith only [hbound, hcost]

theorem Placement.below_of_y (p : Placement false x) (hx : Box false x)
    (hYZ : 0 < sarea O Y Z) : sarea O F Y < 0 := by
  by_contra! hy
  have hf := p.anchors.2.2.2.1
  have hH : 0 ≤ sarea O F H := by
    change 0 ≤ sarea (0,0) (x 3,1) (0,x 0)
    have hH0 : 0 ≤ x 0 := (p.inSquare 1).2.2.1
    simpa [sarea] using mul_nonneg hf.le hH0
  have hR := (leftSigns p.anchors (p.inSquare 9) p.rCell).of_
  have hZ : 0 < sarea O F Z := by
    have e : x 4 * sarea O F Z = x 6 * sarea O F Y + x 3 * sarea O Y Z := by
      change x 4 * sarea (0,0) (x 3,1) (x 6,x 7) =
        x 6 * sarea (0,0) (x 3,1) (x 4,x 5) + x 3 * sarea (0,0) (x 4,x 5) (x 6,x 7)
      simp only [sarea]
      ring
    have hu : 0 ≤ x 4 := (p.inSquare 5).1
    apply pos_of_mul_pos_right _ hu
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (p.inSquare 6).1 hy) (mul_pos hf hYZ)
  have hm : 93 / 2000 ≤ minTriangleArea ![O, F, H, R, Y, Z] :=
    min_sub p.minArea _ ![0,4,1,9,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  let W : Point := (0, 1)
  have e : sarea O F W = x 3 := by simp [cloud, physicalPoint, sarea, W]
  have hu : sarea O F W ≤ (1 - 93 / 1000) ^ 2 := by
    rw [e]
    exact (hx 3).2.trans (by norm_num [high])
  exact endpoint_six_small (by rwa [e]) hu
    (virtual_left hf (p.inSquare 1) hH) (virtual_left hf (p.inSquare 9) hR.le)
    (virtual_left hf (p.inSquare 5) hy) (virtual_left hf (p.inSquare 6) hZ.le) hm

theorem Placement.cap_pair_signs (p : Placement lowerPoint x) {i : Fin 10}
    (hi : 5 ≤ i.val) (hr : InCell (x 0) (x 1) (x 2) (x 3) (cloud x i) .right) :
    let V := cloud x i
    0 < sarea O V R ∧ 0 < sarea H V R ∧ 0 < sarea C V R ∧
      sarea D V R < 0 ∧ sarea F V R < 0 := by
  dsimp only
  let V := cloud x i
  have hV := p.inSquare i
  have right := p.right_coordinates hi hr
  have left := p.left_coordinates
  have hh := p.anchors.2.1
  have hc := p.anchors.2.2.2.2.1
  have x₀ : 0 < V.1 := (p.anchors.2.2.2.1.trans_le hc).trans right.1
  have xlt : x 12 < V.1 := (left.1.trans_le hc).trans right.1
  have ylt : V.2 < x 13 := (right.2.trans_le hh).trans left.2
  have r₀ : 0 ≤ x 12 := (p.inSquare 9).1
  have t₀ : 0 < x 13 := (p.anchors.1.trans_le hh).trans left.2
  have r₁ : x 12 < 1 := (left.1.trans_le hc).trans p.anchors.2.2.2.2.2
  have t₁ : x 13 ≤ 1 := (p.inSquare 9).2.2.2
  change (0 < sarea (0,0) V (x 12,x 13)) ∧ (0 < sarea (0,x 0) V (x 12,x 13)) ∧
    (0 < sarea (x 1,0) V (x 12,x 13)) ∧ (sarea (1,x 2) V (x 12,x 13) < 0) ∧
    (sarea (x 3,1) V (x 12,x 13) < 0)
  constructor
  · simp only [sarea]
    nlinarith only [mul_pos x₀ (sub_pos.mpr ylt),
      mul_nonneg hV.2.2.1 (sub_nonneg.mpr xlt.le)]
  constructor
  · simp only [sarea]
    nlinarith only [mul_pos x₀ (sub_pos.mpr left.2),
      mul_nonneg (sub_nonneg.mpr (right.2.le.trans hh)) r₀]
  constructor
  · simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr right.1) t₀,
      mul_nonneg hV.2.2.1 (sub_nonneg.mpr (left.1.le.trans hc))]
  constructor
  · simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hV.2.1) (sub_nonneg.mpr (hh.trans left.2.le)),
      mul_pos (sub_pos.mpr right.2) (sub_pos.mpr r₁)]
  · simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hc.trans right.1.le)) (sub_nonneg.mpr t₁),
      mul_pos (sub_pos.mpr (right.2.trans (hh.trans_lt p.anchors.2.2.1))) (sub_pos.mpr left.1)]

theorem Placement.cv_right_sign (p : Placement lowerPoint x) {i j : Fin 10}
    (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hn : i ≠ j)
    (hjR : InCell (x 0) (x 1) (x 2) (x 3) (cloud x j) .right)
    (hm : cloud x i ∈ convexHull ℝ ({O,H,C,D,F} : Set Point)) :
    sarea C (cloud x i) (cloud x j) < 0 := by
  have e := rightSigns p.anchors (p.inSquare j) hjR
  have v (A : Point) (hA : A = O ∨ A = H ∨ A = C ∨ A = D ∨ A = F) :
      0 ≤ sarea C (cloud x j) A := by
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · rw [sarea_cycle]; exact (p.ohoc hj).2.le
    · rw [sarea_cycle]; exact e.hc.le
    · simp [sarea_self₁₃]
    · rw [sarea_swap₂₃]; exact neg_nonneg.mpr e.cd.le
    · rw [sarea_swap₂₃]; exact neg_nonneg.mpr e.cf.le
  have hp := sarea_nonneg_of_hull hm (fun A hA => v A (by simpa only
    [Set.mem_insert_iff, Set.mem_singleton_iff] using hA))
  have neC (k : Fin 10) (hk : 5 ≤ k.val) : (2 : Fin 10) ≠ k := by rintro rfl; omega
  rw [sarea_swap₂₃, neg_lt_zero]
  exact lt_of_le_of_ne hp (p.nonzero (neC j hj) hn.symm (neC i hi)).symm

theorem Placement.dv_right_sign (p : Placement lowerPoint x) {i j : Fin 10}
    (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hn : i ≠ j)
    (ho : 0 < sarea O D (cloud x i))
    (hjR : InCell (x 0) (x 1) (x 2) (x 3) (cloud x j) .right) :
    0 < sarea D (cloud x i) (cloud x j) := by
  let V := cloud x i
  let T := cloud x j
  have e := rightSigns p.anchors (p.inSquare j) hjR
  have ep : sarea D V T = (1-V.1)*(-sarea O D T) + (1-T.1)*sarea O D V := by
    change sarea (1,x 2) V T =
      (1-V.1)*(-sarea (0,0) (1,x 2) T) + (1-T.1)*sarea (0,0) (1,x 2) V
    simp only [sarea]
    ring
  have neD (k : Fin 10) (hk : 5 ≤ k.val) : (3 : Fin 10) ≠ k := by rintro rfl; omega
  refine lt_of_le_of_ne ?_ (p.nonzero (neD i hi) hn (neD j hj)).symm
  change 0 ≤ sarea D V T
  rw [ep]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (p.inSquare i).2.1) (neg_nonneg.mpr e.od.le))
    (mul_nonneg (sub_nonneg.mpr (p.inSquare j).2.1) ho.le)

theorem Placement.hvr_sign (p : Placement lowerPoint x) {i : Fin 10}
    (hi : i = 5 ∨ i = 6) (hm : cloud x i ∈ convexHull ℝ ({O,H,C,D,F} : Set Point)) :
    0 < sarea H (cloud x i) R := by
  have hn1 : (1 : Fin 10) ≠ i := by rcases hi with rfl | rfl <;> decide
  have hn9 : i ≠ (9 : Fin 10) := by rcases hi with rfl | rfl <;> decide
  rw [sarea_swap₂₃, neg_pos]
  exact lt_of_le_of_ne (p.hr_nonpos hm) (p.nonzero (by decide : (1 : Fin 10) ≠ 9) hn9.symm hn1)

theorem Placement.lower_separation (p : Placement true x) (hx : Box true x)
    {i : Fin 10} (hT : 0 < sarea H C (cloud x i)) :
    0 < sarea H Y (cloud x i) ∧ sarea C Y (cloud x i) < 0 := by
  let T := cloud x i
  have hY : sarea H C Y < 0 := (lower_extra_signs p.anchors p.yCell).1
  have u : 0 < x 4 := by have h := (hx 4).1; norm_num [low] at h; linarith only [h]
  have v : 0 < x 5 := by have h := (hx 5).1; norm_num [low] at h; linarith only [h]
  have h := p.anchors.1.trans_le p.anchors.2.1
  have c := p.anchors.2.2.2.1.trans_le p.anchors.2.2.2.2.1
  have eH : x 1 * sarea H Y T = x 4 * sarea H C T - T.1 * sarea H C Y := by
    change x 1 * sarea (0,x 0) (x 4,x 5) T =
      x 4 * sarea (0,x 0) (x 1,0) T - T.1 * sarea (0,x 0) (x 1,0) (x 4,x 5)
    simp only [sarea]
    ring
  have eC : x 0 * sarea C Y T = T.2 * sarea H C Y - x 5 * sarea H C T := by
    change x 0 * sarea (x 1,0) (x 4,x 5) T =
      T.2 * sarea (0,x 0) (x 1,0) (x 4,x 5) - x 5 * sarea (0,x 0) (x 1,0) T
    simp only [sarea]
    ring
  constructor
  · apply pos_of_mul_pos_right _ c.le
    rw [eH]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (p.inSquare i).1 hY.le).trans_lt (mul_pos u hT))
  · apply neg_of_mul_neg_right _ h.le
    rw [eC]
    exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (p.inSquare i).2.2.1 hY.le).trans_lt (mul_pos v hT))

theorem Placement.lower_cross_sign (p : Placement true x) {i : Fin 10} (hi : i = 7 ∨ i = 8)
    (hT : InCell (x 0) (x 1) (x 2) (x 3) (cloud x i) .right) :
    0 < sarea Y (cloud x i) R := by
  have hif : 5 ≤ i.val := by rcases hi with rfl | rfl <;> decide
  obtain ⟨hO, hH, hC, -, -⟩ := p.cap_pair_signs hif hT
  have hm : Y ∈ convexHull ℝ ({O,C,H} : Set Point) := mem_convexHull_of_inTriangle p.yCell
  have hp := sarea_nonneg_of_hull (A := cloud x i) (B := R) hm (by
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> rw [sarea_cycle]
    · exact hO.le
    · exact hC.le
    · exact hH.le)
  rw [← sarea_cycle]
  refine lt_of_le_of_ne hp ?_
  rcases hi with rfl | rfl
  · exact (p.nonzero (a := 7) (b := 9) (c := 5) (by decide) (by decide) (by decide)).symm
  · exact (p.nonzero (a := 8) (b := 9) (c := 5) (by decide) (by decide) (by decide)).symm

end

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
