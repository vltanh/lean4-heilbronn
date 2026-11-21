module

public import Heilbronn.Ten.EightBoundary.SideLinePlacement

/-!
# The contained same-side 4/4 placements

This is the geometry of the two diagonal quadrilaterals from
`N8_SIDE_CONTAINED.md`, §1. In the representative ABEF, both
diagonals separate the two points because their four triangles
have capacity one.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue
open Heilbronn.Nine.QuadrilateralHull (InQuad)

/-- The first diagonal quadrilateral contains both points exactly when its
two potentially failing oblique edge tests hold. -/
theorem abef_of_tests {a b c d e f g h : ℝ} {O P : Point}
    (B : SideLinePlacement a b c d e f g h O P)
    (hafo : sarea (0, a) (f, 1) O < 0) (hbep : 0 < sarea (b, 0) (1, e) P) :
    InQuad O (0, a) (b, 0) (1, e) (f, 1) ∧ InQuad P (0, a) (b, 0) (1, e) (f, 1) := by
  have neg_swap {U V W : Point} (h : sarea U V W < 0) : 0 < sarea V U W := by
    rw [sarea_swap₁₂]; exact neg_pos.mpr h
  exact ⟨⟨B.arcO 0 1 (by decide) (Or.inl (by decide)), B.beo,
      B.arcO 4 5 (by decide) (Or.inr (by decide)), neg_swap hafo⟩,
    ⟨B.arcP 0 1 (by decide) (Or.inl (by decide)), hbep,
      B.arcP 4 5 (by decide) (Or.inr (by decide)), neg_swap B.afp⟩⟩

/-- The other diagonal quadrilateral has the corresponding two oblique tests. -/
theorem cdgh_of_tests {a b c d e f g h : ℝ} {O P : Point}
    (B : SideLinePlacement a b c d e f g h O P)
    (hcho : sarea (c, 0) (0, h) O < 0) (hdgp : 0 < sarea (1, d) (g, 1) P) :
    InQuad O (c, 0) (1, d) (g, 1) (0, h) ∧ InQuad P (c, 0) (1, d) (g, 1) (0, h) := by
  have neg_swap {U V W : Point} (h : sarea U V W < 0) : 0 < sarea V U W := by
    rw [sarea_swap₁₂]; exact neg_pos.mpr h
  exact ⟨⟨B.arcO 2 3 (by decide) (Or.inl (by decide)), B.dgo,
      B.arcO 6 7 (by decide) (Or.inr (by decide)), neg_swap hcho⟩,
    ⟨B.arcP 2 3 (by decide) (Or.inl (by decide)), hdgp,
      B.arcP 6 7 (by decide) (Or.inr (by decide)), neg_swap B.chp⟩⟩

private theorem capacity_of_cap {A B C O P : Point}
    (hcap : sarea A B C < 69 / 100)
    (hO : InTriangle O A B C) (hP : InTriangle P A B C)
    (hmin : 93 / 2000 ≤ minTriangleArea ![A, B, C, O, P]) : False := by
  have hγ := two_ccw (by norm_num) hO hP hmin
  have hg : (69 / 40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hγ, hg, hcap]

/-- The contained representative has the listed orientation on each
diagonal of ABEF, and the other signs following from its edge tests. -/
structure SideContainedPlacement (a b c d e f g h : ℝ) (O P : Point) : Prop where
  o_abef : InQuad O (0, a) (b, 0) (1, e) (f, 1)
  p_abef : InQuad P (0, a) (b, 0) (1, e) (f, 1)
  aeo : 0 < sarea (0, a) (1, e) O
  aep : sarea (0, a) (1, e) P < 0
  bfo : 0 < sarea (b, 0) (f, 1) O
  bfp : sarea (b, 0) (f, 1) P < 0
  afo : sarea (0, a) (f, 1) O < 0
  bep : 0 < sarea (b, 0) (1, e) P
  ago : sarea (0, a) (g, 1) O < 0
  cep : 0 < sarea (c, 0) (1, e) P

theorem sideContainedPlacement {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (B : SideLinePlacement a b c d e f g h O P)
    (hOq : InQuad O (0, a) (b, 0) (1, e) (f, 1))
    (hPq : InQuad P (0, a) (b, 0) (1, e) (f, 1)) :
    SideContainedPlacement a b c d e f g h O P := by
  let V := octagon a b c d e f g h
  let Q := eightConfig a b c d e f g h O P
  let A := V 0
  let B₀ := V 1
  let E := V 4
  let F := V 5
  have h1 : sarea A E F < 69 / 100 := sarea_AEF_lt hA hmin
  obtain ⟨_, _, h2, h3, _, _, h4⟩ := sarea_symmetry_caps hA hmin
  have hAEF : 93 / 2000 ≤ minTriangleArea ![A, E, F, O, P] :=
    min_sub hmin _ ![0, 4, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hABE : 93 / 2000 ≤ minTriangleArea ![A, B₀, E, O, P] :=
    min_sub hmin _ ![0, 1, 4, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hBEF : 93 / 2000 ≤ minTriangleArea ![B₀, E, F, O, P] :=
    min_sub hmin _ ![1, 4, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hABF : 93 / 2000 ≤ minTriangleArea ![A, B₀, F, O, P] :=
    min_sub hmin _ ![0, 1, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have neg_swap {U V W : Point} (h : sarea U V W < 0) : 0 < sarea V U W := by
    rw [sarea_swap₁₂]; exact neg_pos.mpr h
  have pos_swap {U V W : Point} (h : 0 < sarea U V W) : sarea V U W < 0 := by
    rw [sarea_swap₁₂]; exact neg_neg_of_pos h
  have nz_AE := point_edge_ne_zero hmin (i := 0) (j := 4) (by decide)
  have nz_BF := point_edge_ne_zero hmin (i := 1) (j := 5) (by decide)
  have aeo : 0 < sarea A E O := by
    by_contra! h
    have h' := (B.chord_lt 0 4 (by decide) (by decide)).trans_le h
    exact capacity_of_cap h2 ⟨hOq.1, hOq.2.1, neg_swap (lt_of_le_of_ne h nz_AE.1)⟩
      ⟨hPq.1, hPq.2.1, neg_swap h'⟩ hABE
  have aep : sarea A E P < 0 := by
    by_contra! h
    exact capacity_of_cap h1 ⟨aeo, hOq.2.2.1, hOq.2.2.2⟩
      ⟨lt_of_le_of_ne h nz_AE.2.symm, hPq.2.2.1, hPq.2.2.2⟩ hAEF
  have bfo : 0 < sarea B₀ F O := by
    by_contra! h
    have h' := (B.chord_lt 1 5 (by decide) (by decide)).trans_le h
    exact capacity_of_cap h3 ⟨hOq.2.1, hOq.2.2.1, neg_swap (lt_of_le_of_ne h nz_BF.1)⟩
      ⟨hPq.2.1, hPq.2.2.1, neg_swap h'⟩ hBEF
  have bfp : sarea B₀ F P < 0 := by
    by_contra! h
    exact capacity_of_cap h4 ⟨hOq.1, bfo, hOq.2.2.2⟩
      ⟨hPq.1, lt_of_le_of_ne h nz_BF.2.symm, hPq.2.2.2⟩ hABF
  have afo : sarea A F O < 0 := pos_swap hOq.2.2.2
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := hA
  exact ⟨hOq, hPq, aeo, aep, bfo, bfp, afo, hPq.2.1,
    sarea_AG_neg_of_AF_nonpos (hah.trans hh) hg hgf hO afo.le,
    sarea_CE_pos_of_BE_nonneg hbc hc (hd.trans hde) hP hPq.2.1.le⟩

/-- A positive BH clearance puts the first point in the ear ABH. In
particular, the oriented chords CH and DH have positive clearance. -/
theorem above_CH_DH_of_BHO {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hbho : 0 < sarea (b, 0) (0, h) O) :
    InTriangle O (0, a) (b, 0) (0, h) ∧
      0 < sarea (c, 0) (0, h) O ∧ 0 < sarea (1, d) (0, h) O := by
  let V := octagon a b c d e f g h
  have hV := octagon_convex hA
  have hOi : InPolygon V O := eightConfig_first_inPolygon hA hO hmin
  have hin : InTriangle O (V 0) (V 1) (V 7) := ⟨hOi 0, hbho, hOi 7⟩
  have hk (k : Fin 8) (hk₁ : (1 : Fin 8) ≤ k) (hk₇ : k < 7) :
      0 < sarea (V k) (V 7) O := by
    apply positive_of_hull (mem_convexHull_of_inTriangle hin) ?_
      (point_edge_ne_zero hmin hk₇.ne).1
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact outside_arc_nonneg hV hk₇ (Or.inl (Fin.zero_le _))
    · exact outside_arc_nonneg hV hk₇ (Or.inl hk₁)
    · exact outside_arc_nonneg hV hk₇ (Or.inr le_rfl)
  exact ⟨hin, hk 2 (by decide) (by decide), hk 3 (by decide) (by decide)⟩

end Heilbronn.Ten.EightBoundary
