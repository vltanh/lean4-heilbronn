module

public import Heilbronn.Ten.OneCorner.SidePairs

/-!
# Geometry for a top pair between two occupied side caps

The top contacts are exposed by the horizontal and vertical support
lines through them. Thus the triangular alternative has one outer
free point and one strictly interior free point.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopPair

open Nine.TypeII (TriangularHull fourPointEndpointLemma)
open Nine.SixBoundary (transpose)
local notation "s" => (93 / 1000 : ℝ)

theorem top_position {h c d f : ℝ} {T : Point}
    (hA : C1Anchors h c d f) (hT : T ∈ unitSquare) (ht : InCell h c d f T .top) :
    f < T.1 ∧ d < T.2 := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hd1 := hdh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  change sarea (1,d) (f,1) T < 0 at ht
  have hx : (1-f)*(1-T.2) < (1-d)*(T.1-f) := by unfold sarea at ht; nlinarith only [ht]
  have hy : (1-d)*(1-T.1) < (1-f)*(T.2-d) := by unfold sarea at ht; nlinarith only [ht]
  exact ⟨sub_pos.mp (pos_of_mul_pos_right ((mul_nonneg (sub_nonneg.mpr hf1.le)
      (sub_nonneg.mpr hT.2.2.2)).trans_lt hx) (sub_nonneg.mpr hd1.le)),
    sub_pos.mp (pos_of_mul_pos_right ((mul_nonneg (sub_nonneg.mpr hd1.le)
      (sub_nonneg.mpr hT.2.1)).trans_lt hy) (sub_nonneg.mpr hf1.le))⟩

/-- The right and left side points make nonnegative triangles with every top point. -/
theorem competing_nonneg {d f : ℝ} {P T R : Point}
    (hP : P ∈ unitSquare) (hT : T ∈ unitSquare) (hR : R ∈ unitSquare)
    (hPd : P.2 ≤ d) (hRf : R.1 ≤ f) (hTx : f ≤ T.1) (hTy : d ≤ T.2) :
    0 ≤ sarea P (1,d) T ∧ 0 ≤ sarea T (f,1) R := by
  unfold sarea
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hP.2.1) (sub_nonneg.mpr hTy),
    mul_nonneg (sub_nonneg.mpr hPd) (sub_nonneg.mpr hT.2.1)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hR.2.2.2) (sub_nonneg.mpr hTx),
      mul_nonneg (sub_nonneg.mpr hRf) (sub_nonneg.mpr hT.2.2.2)]⟩

section
variable {h c d f : ℝ} {X : Fin 5 → Point}

theorem different_cells (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} {u v : Cell} (hn : u ≠ v)
    (hi : InCell h c d f (X i) u) (hj : InCell h c d f (X j) v) : i ≠ j := by
  intro he
  subst j
  obtain ⟨w, _, hw⟩ := placement hA hX hmin i
  exact hn ((hw u hi).trans (hw v hj).symm)

theorem competing_triangles (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {p t r : Fin 5} (hp : InCell h c d f (X p) .right)
    (ht : InCell h c d f (X t) .top) (hr : InCell h c d f (X r) .left) :
    s ≤ sarea (X p) (1,d) (X t) ∧ s ≤ sarea (X t) (f,1) (X r) ∧
      s ≤ sarea (1,d) (X t) (f,1) := by
  obtain ⟨hTx,hTy⟩ := top_position hA (hX t) ht
  have hpY := (right_point_coordinates hA (hX p) hp).1
  have hrX : (X r).1 < f :=
    (right_point_coordinates (anchors_transpose hA) (unitSquare_transpose (hX r))
      (inCell_transpose hr)).1
  have hpt := different_cells hA hX hmin (by decide : Cell.right ≠ Cell.top) hp ht
  have htr := different_cells hA hX hmin (by decide : Cell.top ≠ Cell.left) ht hr
  have hpos := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin
  have nP := sarea_ne_zero_of_min_pos hpos (freeIndex p) 2 (freeIndex t)
    (anchor_ne_free 2 (by decide) p).symm (anchor_ne_free 2 (by decide) t) (freeIndex_ne hpt)
  have nR := sarea_ne_zero_of_min_pos hpos (freeIndex t) 3 (freeIndex r)
    (anchor_ne_free 3 (by decide) t).symm (anchor_ne_free 3 (by decide) r) (freeIndex_ne htr)
  rw [config_freeIndex, config_freeIndex] at nP nR
  change sarea (X p) (1,d) (X t) ≠ 0 at nP
  change sarea (X t) (f,1) (X r) ≠ 0 at nR
  obtain ⟨hp0,hr0⟩ := competing_nonneg (hX p) (hX t) (hX r)
    hpY.le hrX.le hTx.le hTy.le
  have ht0 : 0 < sarea (1,d) (X t) (f,1) := by
    rw [sarea_swap₂₃ (1,d) (f,1)]
    exact neg_pos.mpr ht
  have hP := signed_clearance hmin (freeIndex p) 2 (freeIndex t)
    (anchor_ne_free 2 (by decide) p).symm (anchor_ne_free 2 (by decide) t) (freeIndex_ne hpt) (by
      rw [config_freeIndex, config_freeIndex]
      exact lt_of_le_of_ne hp0 nP.symm)
  have hR := signed_clearance hmin (freeIndex t) 3 (freeIndex r)
    (anchor_ne_free 3 (by decide) t).symm (anchor_ne_free 3 (by decide) r) (freeIndex_ne htr) (by
      rw [config_freeIndex, config_freeIndex]
      exact lt_of_le_of_ne hr0 nR.symm)
  have hT := signed_clearance hmin 2 (freeIndex t) 3
    (anchor_ne_free 2 (by decide) t) (anchor_ne_free 3 (by decide) t).symm (by decide) (by
      rw [config_freeIndex]
      exact ht0)
  rw [config_freeIndex, config_freeIndex] at hP hR
  rw [config_freeIndex] at hT
  exact ⟨hP,hR,hT⟩

theorem end_triangles (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {p r : Fin 5} (hp : InCell h c d f (X p) .right) (hr : InCell h c d f (X r) .left) :
    s ≤ sarea (0,0) (c,0) (X p) ∧ s ≤ sarea (0,0) (X r) (0,h) ∧
      s ≤ sarea (c,0) (X p) (1,d) ∧ s ≤ sarea (f,1) (X r) (0,h) ∧
      s ≤ sarea (0,0) (c,0) (f,1) ∧ s ≤ sarea (0,0) (1,d) (0,h) := by
  have hp0 : 0 < sarea (c,0) (X p) (1,d) := by
    rw [sarea_swap₂₃ (c,0) (1,d)]
    exact neg_pos.mpr hp
  have hr0 : 0 < sarea (f,1) (X r) (0,h) := by
    rw [sarea_swap₂₃ (f,1) (0,h)]
    exact neg_pos.mpr hr
  have hp' := signed_clearance hmin 1 (freeIndex p) 2 (anchor_ne_free 1 (by decide) p)
    (anchor_ne_free 2 (by decide) p).symm (by decide) (by rw [config_freeIndex]; exact hp0)
  have hr' := signed_clearance hmin 3 (freeIndex r) 4 (anchor_ne_free 3 (by decide) r)
    (anchor_ne_free 4 (by decide) r).symm (by decide) (by rw [config_freeIndex]; exact hr0)
  rw [config_freeIndex] at hp' hr'
  obtain ⟨hd,hf,_,_⟩ := exterior_anchor_bounds hA hmin
  have hh := hd.trans hA.2.1
  have hc := hf.trans hA.2.2.2.2.1
  refine ⟨?_,?_,hp',hr',?_,?_⟩
  · unfold sarea
    nlinarith only [(coord_clearance hA hX hmin p).2]
  · unfold sarea
    nlinarith only [(coord_clearance hA hX hmin r).1]
  · simpa [sarea] using hc
  · simpa [sarea] using hh

end

private theorem inside_of_hull {P : Fin 4 → Point}
    (hm : 0 < minTriangleArea P) (i j k l : Fin 4)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l)
    (hΔ : 0 < sarea (P i) (P j) (P k))
    (hp : P l ∈ convexHull ℝ ({P i, P j, P k} : Set Point)) :
    InTriangle (P l) (P i) (P j) (P k) := by
  obtain ⟨hs₁,hs₂,hs₃,_⟩ := sarea_nonneg_of_mem_convexHull hΔ.le hp
  exact ⟨lt_of_le_of_ne hs₃ (sarea_ne_zero_of_min_pos hm i j l hij hjl hil).symm,
    lt_of_le_of_ne hs₁ (sarea_ne_zero_of_min_pos hm j k l hjk hkl hjl).symm,
    lt_of_le_of_ne hs₂ (sarea_ne_zero_of_min_pos hm k i l hki hil hkl).symm⟩

private theorem top_hull_contains_anchors {d f : ℝ} {U V : Point}
    (hd : d < 1) (hf : f < 1)
    (hu : f < U.1 ∧ d < U.2) (hv : f < V.1 ∧ d < V.2)
    (i j k : Fin 4)
    (hm : ∀ l : Fin 4, (![(1,d), (f,1), U, V] : Fin 4 → Point) l ∈
      convexHull ℝ ({![(1,d), (f,1), U, V] i, ![(1,d), (f,1), U, V] j,
        ![(1,d), (f,1), U, V] k} : Set Point)) :
    (i = 0 ∨ j = 0 ∨ k = 0) ∧ (i = 1 ∨ j = 1 ∨ k = 1) := by
  let P : Fin 4 → Point := ![(1,d), (f,1), U, V]
  have ht₁ (l : Fin 4) (hl : l ≠ 0) : d < (P l).2 := by
    fin_cases l
    · exact (hl rfl).elim
    · exact hd
    · exact hu.2
    · exact hv.2
  have ht₂ (l : Fin 4) (hl : l ≠ 1) : f < (P l).1 := by
    fin_cases l
    · exact hf
    · exact (hl rfl).elim
    · exact hu.1
    · exact hv.1
  constructor
  · by_contra! hn
    have hc : Convex ℝ {W : Point | d < W.2} :=
      convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear d
    have hsub : ({P i, P j, P k} : Set Point) ⊆ {W : Point | d < W.2} := by
      intro W hW
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hW
      rcases hW with rfl | rfl | rfl
      · exact ht₁ i hn.1
      · exact ht₁ j hn.2.1
      · exact ht₁ k hn.2.2
    have habs : d < d := convexHull_min hsub hc (hm 0)
    exact (lt_irrefl d) habs
  · by_contra! hn
    have hc : Convex ℝ {W : Point | f < W.1} :=
      convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear f
    have hsub : ({P i, P j, P k} : Set Point) ⊆ {W : Point | f < W.1} := by
      intro W hW
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hW
      rcases hW with rfl | rfl | rfl
      · exact ht₂ i hn.1
      · exact ht₂ j hn.2.1
      · exact ht₂ k hn.2.2
    have habs : f < f := convexHull_min hsub hc (hm 1)
    exact (lt_irrefl f) habs

theorem top_hull_nested {d f : ℝ} {U V : Point}
    (hd : d < 1) (hf : f < 1)
    (hu : f < U.1 ∧ d < U.2) (hv : f < V.1 ∧ d < V.2)
    (hU : 0 < sarea (1,d) U (f,1)) (hV : 0 < sarea (1,d) V (f,1))
    (hm : 0 < minTriangleArea ![(1,d), (f,1), U, V])
    (h : TriangularHull ![(1,d), (f,1), U, V]) :
    InTriangle V (1,d) U (f,1) ∨ InTriangle U (1,d) V (f,1) := by
  obtain ⟨i,j,k,hull⟩ := h
  obtain ⟨hD,hF⟩ := top_hull_contains_anchors hd hf hu hv i j k hull
  have choose_top : ∀ i j k : Fin 4, (i = 0 ∨ j = 0 ∨ k = 0) →
      (i = 1 ∨ j = 1 ∨ k = 1) → ∃ t : Fin 4, (t = 2 ∨ t = 3) ∧
        ∀ l : Fin 4, l = i ∨ l = j ∨ l = k → l = 0 ∨ l = 1 ∨ l = t := by decide
  obtain ⟨t,ht,hsub⟩ := choose_top i j k hD hF
  let P : Fin 4 → Point := ![(1,d), (f,1), U, V]
  have hnew (l : Fin 4) : P l ∈ convexHull ℝ ({P 0, P t, P 1} : Set Point) := by
    refine convexHull_mono ?_ (hull l)
    have hmem (w : Fin 4) (hw : w = i ∨ w = j ∨ w = k) : P w ∈ ({P 0, P t, P 1} : Set Point) := by
      rcases hsub w hw with rfl | rfl | rfl <;> simp
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem i (Or.inl rfl)
    · exact hmem j (Or.inr (Or.inl rfl))
    · exact hmem k (Or.inr (Or.inr rfl))
  rcases ht with rfl | rfl
  · exact Or.inl (inside_of_hull hm 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hU (hnew 3))
  · exact Or.inr (inside_of_hull hm 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hV (hnew 2))

/-- The geometry of a pair in the closed top cap, for an arbitrary four-point subconfiguration. -/
theorem top_pair_geometry {h c d f : ℝ} {U V : Point}
    (hA : C1Anchors h c d f) (hU_mem : U ∈ unitSquare) (hV_mem : V ∈ unitSquare)
    (hu : InCell h c d f U .top) (hv : InCell h c d f V .top)
    (hmin : 93 / 2000 ≤ minTriangleArea ![(1,d), (f,1), U, V]) :
    (3*s ≤ (1-d)*(1-f)) ∧
      (4*s ≤ (1-d)*(1-f) ∨ 3*s ≤ sarea (1,d) U (f,1) ∨ 3*s ≤ sarea (1,d) V (f,1)) := by
  classical
  let Q : Fin 4 → Point := ![(1,d), (f,1), U, V]
  have hm : 93 / 2000 ≤ minTriangleArea Q := hmin
  have hd := hA.2.1.trans_lt hA.2.2.1
  have hf := hA.2.2.2.2.1.trans_lt hA.2.2.2.2.2
  have hU : 0 < sarea (1,d) U (f,1) := by
    rw [sarea_swap₂₃ (1,d) (f,1)]
    exact neg_pos.mpr hu
  have hV : 0 < sarea (1,d) V (f,1) := by
    rw [sarea_swap₂₃ (1,d) (f,1)]
    exact neg_pos.mpr hv
  have hcost := fourPointEndpointLemma (1,d) (f,1) (1,1) U V
    (top_cap_mem hA hU_mem hu) (top_cap_mem hA hV_mem hv)
  have harea : triangleArea (1,d) (f,1) (1,1) = (1-d)*(1-f)/2 := by
    rw [triangleArea_eq, show sarea (1,d) (f,1) (1,1) = -((1-d)*(1-f)) by unfold sarea; ring,
      abs_neg, abs_of_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hf))]
  refine ⟨by linarith only [hmin,hcost.1,harea], ?_⟩
  by_cases hh : TriangularHull Q
  · rcases top_hull_nested hd hf (top_position hA hU_mem hu)
      (top_position hA hV_mem hv) hU hV ((by norm_num : (0:ℝ)<93/2000).trans_le hm) hh with h | h
    · right; left
      have h₁ := signed_clearance hm 0 2 3 (by decide) (by decide) (by decide) h.1
      have h₂ := signed_clearance hm 2 1 3 (by decide) (by decide) (by decide) h.2.1
      have h₃ := signed_clearance hm 1 0 3 (by decide) (by decide) (by decide) h.2.2
      have hsum : sarea (Q 0) (Q 2) (Q 1) =
          sarea (Q 0) (Q 2) (Q 3) + sarea (Q 2) (Q 1) (Q 3) + sarea (Q 1) (Q 0) (Q 3) := by
        unfold sarea
        ring
      change 3*s ≤ sarea (Q 0) (Q 2) (Q 1)
      linarith only [hsum,h₁,h₂,h₃]
    · right; right
      have h₁ := signed_clearance hm 0 3 2 (by decide) (by decide) (by decide) h.1
      have h₂ := signed_clearance hm 3 1 2 (by decide) (by decide) (by decide) h.2.1
      have h₃ := signed_clearance hm 1 0 2 (by decide) (by decide) (by decide) h.2.2
      have hsum : sarea (Q 0) (Q 3) (Q 1) =
          sarea (Q 0) (Q 3) (Q 2) + sarea (Q 3) (Q 1) (Q 2) + sarea (Q 1) (Q 0) (Q 2) := by
        unfold sarea
        ring
      change 3*s ≤ sarea (Q 0) (Q 3) (Q 1)
      linarith only [hsum,h₁,h₂,h₃]
  · left
    linarith only [hmin,hcost.2 hh,harea]

/-- The top-pair alternative in the normalized one-corner configuration. -/
theorem top_pair_bounds {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j) (hi : InCell h c d f (X i) .top)
    (hj : InCell h c d f (X j) .top) :
    (3*s ≤ (1-d)*(1-f)) ∧
      (4*s ≤ (1-d)*(1-f) ∨ 3*s ≤ sarea (1,d) (X i) (f,1) ∨
        3*s ≤ sarea (1,d) (X j) (f,1)) := by
  let Q : Fin 4 → Point := ![(1,d), (f,1), X i, X j]
  have hm : 93 / 2000 ≤ minTriangleArea Q :=
    min_selected (m := 2) (n := 2) (by decide) hmin ![2,3] ![i,j]
      (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, config_freeIndex]
          fin_cases l <;> rfl)
  exact top_pair_geometry hA (hX i) (hX j) hi hj hm

end Heilbronn.Ten.OneCorner.TopPair
