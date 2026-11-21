module

public import Heilbronn.Ten.Hulls.EndpointCapacity

public import Heilbronn.Ten.OneCorner.SidePairs
public import Heilbronn.Ten.Hulls.EndpointSubset
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-! One-corner placements, anchor bounds and the first occupancy restrictions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "P" => config h c d f X
local notation "N" => cellCount h c d f X
local notation "s" => (93 / 1000 : ℝ)

/-- The five C1 cells account for all five free points. -/
theorem count_sum (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) :
    N .lower + N .central + N .right + N .top + N .left = 5 := by
  classical
  choose u hu huniq using fun i => placement hA hX hm i
  have hf (k : Cell) : Finset.univ.filter (fun i : Fin 5 => u i = k) = cellLabels h c d f X k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cellLabels]
    exact ⟨fun h => h ▸ hu i, fun h => (huniq i k h).symm⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin 5))
    (Finset.univ : Finset Cell) u
  simp only [hf, Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hsum
  rw [show (Finset.univ : Finset Cell) = {.lower, .central, .right, .top, .left} from rfl] at hsum
  simpa [Finset.sum_insert, Cell.lower, Cell.central, Cell.right, Cell.top, Cell.left, add_assoc] using hsum

/-- The actual corner triangles and the two top-right ears bound the contact coordinates. -/
theorem anchor_bounds (hA : C1Anchors h c d f) (hm : 93 / 2000 ≤ minTriangleArea P) :
    s ≤ h*f ∧ s ≤ c*d ∧ s ≤ d ∧ d ≤ 1-s ∧ s ≤ f ∧ f ≤ 1-s := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have h₀ := hd.trans_le hdh
  have c₀ := hf.trans_le hfc
  have hdf := hdh.trans_lt hh
  have hf' := hfc.trans_lt hc
  have hHF := doubled_clearance hm 0 3 4 (by decide) (by decide) (by decide)
  have hCD := doubled_clearance hm 0 1 2 (by decide) (by decide) (by decide)
  have hCF := doubled_clearance hm 1 2 3 (by decide) (by decide) (by decide)
  have hHD := doubled_clearance hm 4 2 3 (by decide) (by decide) (by decide)
  change s ≤ |sarea (0,0) (f,1) (0,h)| at hHF
  change s ≤ |sarea (0,0) (c,0) (1,d)| at hCD
  change s ≤ |sarea (c,0) (1,d) (f,1)| at hCF
  change s ≤ |sarea (0,h) (1,d) (f,1)| at hHD
  rw [show sarea (0,0) (f,1) (0,h) = h*f by simp [sarea]; ring, abs_of_pos (mul_pos h₀ hf)] at hHF
  rw [show sarea (0,0) (c,0) (1,d) = c*d by simp [sarea], abs_of_pos (mul_pos c₀ hd)] at hCD
  rw [show sarea (c,0) (1,d) (f,1) = 1-c+d*(c-f) by simp [sarea]; ring,
    abs_of_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hc) (mul_nonneg hd.le (sub_nonneg.mpr hfc)))] at hCF
  rw [show sarea (0,h) (1,d) (f,1) = 1-h+f*(h-d) by simp [sarea]; ring,
    abs_of_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (mul_nonneg hf.le (sub_nonneg.mpr hdh)))] at hHD
  have hD₁ := mul_le_mul_of_nonneg_right hc.le hd.le
  have hF₁ := mul_le_mul_of_nonneg_right hh.le hf.le
  have hC₁ := mul_le_mul_of_nonneg_right hdf.le (sub_nonneg.mpr hfc)
  have hH₁ := mul_le_mul_of_nonneg_right hf'.le (sub_nonneg.mpr hdh)
  exact ⟨hHF,hCD,by linarith only [hCD,hD₁], by linarith only [hHD,hH₁],
    by linarith only [hHF,hF₁], by linarith only [hCF,hC₁]⟩

/-- There are at most three free points in the lower anchor triangle. -/
theorem lower_capacity (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) : N .lower ≤ 3 := by
  classical
  have hi : 0 < sarea (P 0) (P 1) (P 4) := by
    obtain ⟨hd, hdh, _, hf, hfc, _⟩ := hA
    change 0 < sarea (0,0) (c,0) (0,h)
    simpa [sarea] using mul_pos (hf.trans_le hfc) (hd.trans_le hdh)
  have hcap := TriangleOccupancy.ncard_inside_le_three (config_mem hA hX) hm hi
  let e : Fin 5 ↪ Fin 10 := ⟨freeIndex, Fin.natAdd_injective 5 5⟩
  let T := (cellLabels h c d f X .lower).map e
  have hsub : (T : Set (Fin 10)) ⊆ {j | InTriangle (P j) (P 0) (P 1) (P 4)} := by
    intro j hj
    change j ∈ (cellLabels h c d f X .lower).map e at hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    change InTriangle (P (freeIndex k)) (0,0) (c,0) (0,h)
    rw [config_freeIndex]
    exact mem_cellLabels.mp hk
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, show T.card = N .lower by simp [T]] at hcard
  exact hcard.trans hcap

/-- The upper anchors enclose a convex quadrilateral of doubled area at most one. -/
theorem central_quad (hA : C1Anchors h c d f) :
    ConvexQuad (0,h) (c,0) (1,d) (f,1) ∧ 2 * quadArea (0,h) (c,0) (1,d) (f,1) ≤ 1 := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := hA
  have h₀ := hd.trans_le hdh
  have c₀ := hf.trans_le hfc
  have d₁ := hdh.trans_lt hh
  have f₁ := hfc.trans_lt hc
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show sarea (0,h) (c,0) (1,d) = (1-c)*h+c*d by unfold sarea; ring]
    positivity
  · rw [show sarea (c,0) (1,d) (f,1) = (1-c)*(1-d)+(1-f)*d by unfold sarea; ring]
    positivity
  · rw [show sarea (1,d) (f,1) (0,h) = (1-f)*(1-h)+f*(1-d) by unfold sarea; ring]
    positivity
  · rw [show sarea (f,1) (0,h) (c,0) = f*h+c*(1-h) by unfold sarea; ring]
    positivity
  · rw [show 2*quadArea (0,h) (c,0) (1,d) (f,1) = 1-(h-d)*(c-f) by unfold quadArea sarea; ring]
    linarith only [mul_nonneg (sub_nonneg.mpr hdh) (sub_nonneg.mpr hfc)]

/-- The central convex quadrilateral has capacity two. -/
theorem central_capacity (hA : C1Anchors h c d f) (hm : 93 / 2000 ≤ minTriangleArea P) :
    N .central ≤ 2 := by
  classical
  by_contra! ht
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp ht
  have hinj : ∀ (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
      Function.Injective (![4,1,2,3,freeIndex i,freeIndex j,freeIndex k] : Fin 7 → Fin 10) := by decide +kernel
  have hs : 93 / 2000 ≤ minTriangleArea ![(0,h),(c,0),(1,d),(f,1),X i,X j,X k] := by
    apply min_sub hm _ ![4,1,2,3,freeIndex i,freeIndex j,freeIndex k] (by decide) (hinj i j k hij hik hjk)
    intro u
    fin_cases u
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (config_freeIndex h c d f X i).symm
    · exact (config_freeIndex h c d f X j).symm
    · exact (config_freeIndex h c d f X k).symm
  have hlt := QuadrilateralThree.minTriangleArea_lt_threshold (central_quad hA).1
    (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk) (central_quad hA).2
  exact (not_lt_of_ge hs) hlt

private theorem top_mem_triangle (hA : C1Anchors h c d f) {Y : Point} (hY : Y ∈ unitSquare)
    (hT : InCell h c d f Y .top) : Y ∈ convexHull ℝ ({(f,1),(1,d),(1,1)} : Set Point) := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  apply mem_convexHull_of_sarea
  · unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (hfc.trans_lt hc)) (sub_pos.mpr (hdh.trans_lt hh))]
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hY.2.1)]
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr hY.2.2.2)]
  · rw [sarea_swap₁₂]
    linarith only [show sarea (1,d) (f,1) Y < 0 from hT]

private theorem top_subset (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare) {k : ℕ}
    (hk : 1 ≤ k) (hcard : k ≤ N .top) :
    ∃ Y : Fin k → Point, (∀ i, Y i ∈ convexHull ℝ ({(f,1),(1,d),(1,1)} : Set Point)) ∧
      minTriangleArea P ≤ minTriangleArea (Fin.append ![(f,1),(1,d)] Y) := by
  classical
  let e : Fin 5 ↪ Fin 10 := ⟨freeIndex, Fin.natAdd_injective 5 5⟩
  let T := (cellLabels h c d f X .top).map e
  have ht (j : Fin 10) (hj : j.val < 5) : j ∉ T := by
    intro hm
    change j ∈ (cellLabels h c d f X .top).map e at hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
    change 5+i.val < 5 at hj
    omega
  refine exists_endpoint_subset (a := 3) (b := 2) (by decide) (by rfl) (by rfl)
    (ht 3 (by decide)) (ht 2 (by decide)) ?_ hk (by simpa [T] using hcard)
  intro j hj
  change j ∈ (cellLabels h c d f X .top).map e at hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  change P (freeIndex i) ∈ _
  rw [config_freeIndex]
  exact top_mem_triangle hA (hX i) (mem_cellLabels.mp hi)

/-- The six-point endpoint estimate excludes four free points in the top cap. -/
theorem top_capacity (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) : N .top ≤ 3 := by
  by_contra! ht
  obtain ⟨Y,hY,hsub⟩ := top_subset hA hX (by decide : 1 ≤ 4) ht
  obtain ⟨-, -, hd, hd', hf, hf'⟩ := anchor_bounds hA hm
  have hdet : sarea (f,1) (1,d) (1,1) = (1-f)*(1-d) := by unfold sarea; ring
  have hpos : 0 < sarea (f,1) (1,d) (1,1) := by
    rw [hdet]
    exact mul_pos (by linarith only [hf']) (by linarith only [hd'])
  have ha : sarea (f,1) (1,d) (1,1) ≤ (1-s)^2 := by
    rw [hdet, pow_two]
    exact mul_le_mul (show 1-f ≤ 1-s by linarith only [hf])
      (show 1-d ≤ 1-s by linarith only [hd]) (by linarith only [hd']) (by norm_num)
  have hYeq : Fin.append ![(f,1),(1,d)] Y = ![(f,1),(1,d),Y 0,Y 1,Y 2,Y 3] := by
    funext i; fin_cases i <;> rfl
  rw [hYeq] at hsub
  exact endpoint_six_small hpos ha (hY 0) (hY 1) (hY 2) (hY 3) (hm.trans hsub)

/-- Three top-cap points and two occupied side caps are impossible. -/
theorem three_top_not_both_sides (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P)
    (ht : 3 ≤ N .top) (hr : 0 < N .right) (hl : 0 < N .left) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hr
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hl
  have hd := (right_cap_support hA hX hm i (mem_cellLabels.mp hi)).2.2
  have hf := (left_cap_support hA hX hm j (mem_cellLabels.mp hj)).2.2
  have hAnchors := hA
  obtain ⟨_, hdh, hh, _, hfc, hc⟩ := hAnchors
  obtain ⟨Y,hY,hsub⟩ := top_subset hA hX (by decide : 1 ≤ 3) ht
  have hYeq : Fin.append ![(f,1),(1,d)] Y = ![(f,1),(1,d),Y 0,Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have htop := Heilbronn.Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ (hY 0) (hY 1) (hY 2)
  rw [← hYeq] at htop
  have ha : triangleArea (f,1) (1,d) (1,1) = (1-f)*(1-d)/2 := by
    rw [triangleArea_eq, show sarea (f,1) (1,d) (1,1) = (1-f)*(1-d) by unfold sarea; ring,
      abs_of_pos (mul_pos (sub_pos.mpr (hfc.trans_lt hc)) (sub_pos.mpr (hdh.trans_lt hh)))]
  rw [ha] at htop
  have harea : (1-f)*(1-d)/2 ≤ (1-4*s)^2 / 2 := by
    have ht := mul_le_mul (show 1-f ≤ 1-4*s by linarith only [hf])
      (show 1-d ≤ 1-4*s by linarith only [hd]) (sub_nonneg.mpr (hdh.trans hh.le))
      (by norm_num : 0 ≤ 1-4*s)
    linarith only [ht, pow_two (1-4*s)]
  have hkt := mul_le_mul_of_nonneg_left harea Heilbronn.Nine.TypeII.kEnd_pos.le
  have hk := Heilbronn.Nine.TypeII.kEnd_lt
  linarith only [hm, hsub, htop, hkt,
    mul_lt_mul_of_pos_right hk (by norm_num : 0 < (1-4*s)^2/2)]

/-- Three lower points and two occupied side caps are impossible. -/
theorem three_lower_not_both_sides (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P)
    (ht : 3 ≤ N .lower) (hr : 0 < N .right) (hl : 0 < N .left) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hr
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hl
  have hdr := (right_cap_support hA hX hm i (mem_cellLabels.mp hi)).2.1
  have hfl := (left_cap_support hA hX hm j (mem_cellLabels.mp hj)).2.1
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp ht
  have hinj : ∀ (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
      Function.Injective (![0,1,4,freeIndex i,freeIndex j,freeIndex k] : Fin 6 → Fin 10) := by decide +kernel
  have hs : 93 / 2000 ≤ minTriangleArea ![(0,0),(c,0),(0,h),X i,X j,X k] := by
    apply min_sub hm _ ![0,1,4,freeIndex i,freeIndex j,freeIndex k] (by decide) (hinj i j k hij hik hjk)
    intro n
    fin_cases n
    · rfl
    · rfl
    · rfl
    · exact (config_freeIndex h c d f X i).symm
    · exact (config_freeIndex h c d f X j).symm
    · exact (config_freeIndex h c d f X k).symm
  have hcost := Heilbronn.Nine.CornerFamilies.sixPointTriangularHullTheorem _ _ _ _ _ _
    (Or.inl (mem_cellLabels.mp hi)) (Or.inl (mem_cellLabels.mp hj)) (Or.inl (mem_cellLabels.mp hk)) _ hs
  let z := h*c
  have hz : (823/1000 : ℝ) < z := by
    rw [triangleArea_eq, show sarea (0,0) (c,0) (0,h) = h*c by unfold sarea; ring,
      abs_of_pos (mul_pos hh₀ hc₀)] at hcost
    have hfive : (559/250 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp [z]
    linarith only [hcost, hfive]
  have h1c : s ≤ h*(1-c) := by
    have hc' := mul_le_mul_of_nonneg_left hc.le hd.le
    have e := mul_le_mul_of_nonneg_right (show d*c ≤ h by linarith only [hc',hdh]) (sub_nonneg.mpr hc.le)
    linarith only [hdr,e]
  have h1h : s ≤ c*(1-h) := by
    have hh' := mul_le_mul_of_nonneg_left hh.le hf.le
    have e := mul_le_mul_of_nonneg_right (show f*h ≤ c by linarith only [hh',hfc]) (sub_nonneg.mpr hh.le)
    linarith only [hfl,e]
  have hlo : z+s ≤ h := by change h*c+s ≤ h; linarith only [h1c]
  have clo : z+s ≤ c := by change h*c+s ≤ c; linarith only [h1h]
  have hz0 : 0 ≤ z+s := by linarith only [hz]
  have hpoly : (z+s)^2 ≤ z := by
    have hmul := mul_le_mul hlo clo hz0 hh₀.le
    change (z+s)*(z+s) ≤ z at hmul
    simpa only [pow_two] using hmul
  have hmon := mul_nonneg (show 0 ≤ z-823/1000 by linarith only [hz])
    (show 0 ≤ z+823/1000-(1-2*s) by linarith only [hz])
  linarith only [hpoly,hmon]

end
end Heilbronn.Ten.OneCorner
