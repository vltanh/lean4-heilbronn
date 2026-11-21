module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Radial
public import Heilbronn.Ten.SevenBoundary.SameUpperCap.TableGeometry

/-! Every factor of the five upper cap rows follows from its placement and signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rowR1_geometry {a h b c d e f : ℝ} {G X : Point}
    (B : Setting a h b c d e f G X)
    (hV : IsConvexPolygon (capHull a h b c d e f G))
    (hRadial : RadialSigns (capHull a h b c d e f G) X 0) : False := by
  let V := capNine a h b c d e f G X
  apply rowR1_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)
  simp only [factorsR1, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 2 (by decide) (by decide) (by decide) (hV 0 1 2 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 4 6 (by decide) (by decide) (by decide) (hV 0 4 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 6 7 (by decide) (by decide) (by decide) (hV 0 6 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 0 6 8 (by decide) (by decide) (by decide) (by change sarea (V 0) (V 6) (V 8) < 0; rw [sarea_swap₁₂ (V 6) (V 0), neg_lt_zero]; exact B.X_afg.2.2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 0 7 8 (by decide) (by decide) (by decide) (by
      change sarea (V 0) (V 7) (V 8) < 0
      rw [sarea_swap₁₂ (V 7) (V 0), neg_lt_zero]
      exact lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 7) (M := V 0)
        B.X_fgh
        (by change 0 ≤ sarea (V 7) (V 0) (V 5); rw [show sarea (V 7) (V 0) (V 5) = sarea (V 0) (V 5) (V 7) by unfold sarea; ring]; exact (hV 0 5 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 0) (V 6); rw [show sarea (V 7) (V 0) (V 6) = sarea (V 0) (V 6) (V 7) by unfold sarea; ring]; exact (hV 0 6 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 0) (V 7); rw [sarea_self₁₃])) (B.area_ne 7 0 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 3 (by decide) (by decide) (by decide) (hV 1 2 3 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 6 8 (by decide) (by decide) (by decide) (hRadial 0)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 4 (by decide) (by decide) (by decide) (hV 2 3 4 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 6 8 (by decide) (by decide) (by decide) (hRadial 1)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 5 (by decide) (by decide) (by decide) (hV 3 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 5 6 (by decide) (by decide) (by decide) (hV 4 5 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 4 7 8 (by decide) (by decide) (by decide) (by
      change sarea (V 4) (V 7) (V 8) < 0
      rw [sarea_swap₁₂ (V 7) (V 4), neg_lt_zero]
      exact lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 7) (M := V 4)
        B.X_fgh
        (by change 0 ≤ sarea (V 7) (V 4) (V 5); rw [show sarea (V 7) (V 4) (V 5) = sarea (V 4) (V 5) (V 7) by unfold sarea; ring]; exact (hV 4 5 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 6); rw [show sarea (V 7) (V 4) (V 6) = sarea (V 4) (V 6) (V 7) by unfold sarea; ring]; exact (hV 4 6 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 7); rw [sarea_self₁₃])) (B.area_ne 7 4 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.left_ear_factor
  refine ⟨?_, ?_⟩
  · exact B.endpoint_factor
  refine ⟨?_, ?_⟩
  · exact B.right_ear_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 5 6 8 (by decide) (by decide) (by decide) B.X_fgh.1
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 5 7 8 (by decide) (by decide) (by decide) (by change sarea (V 5) (V 7) (V 8) < 0; rw [sarea_swap₁₂ (V 7) (V 5), neg_lt_zero]; exact B.X_fgh.2.2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 6 7 8 (by decide) (by decide) (by decide) B.X_fgh.2.1
  refine ⟨?_, ?_⟩
  · exact B.box_factor 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 23 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 24 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 25 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 26 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 27 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 28 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 29 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 30 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 33 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 34 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 9 (by decide)
  exact List.forall_mem_nil _

theorem rowR2_geometry {a h b c d e f : ℝ} {G X : Point}
    (B : Setting a h b c d e f G X)
    (hV : IsConvexPolygon (capHull a h b c d e f G))
    (hRadial : RadialSigns (capHull a h b c d e f G) X 1) : False := by
  let V := capNine a h b c d e f G X
  apply rowR2_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)
  simp only [factorsR2, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 2 (by decide) (by decide) (by decide) (hV 0 1 2 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 7 (by decide) (by decide) (by decide) (hV 0 1 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 2 5 (by decide) (by decide) (by decide) (hV 0 2 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 2 7 (by decide) (by decide) (by decide) (hV 0 2 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 3 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 0) (M := V 3)
      B.X_fgh
      ((hV 0 3 5 (by decide) (by decide)).le)
      ((hV 0 3 6 (by decide) (by decide)).le)
      ((hV 0 3 7 (by decide) (by decide)).le)) (B.area_ne 0 3 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 0) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 0) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 0 5 6 (by decide) (by decide)).le)
      ((hV 0 5 7 (by decide) (by decide)).le)) (B.area_ne 0 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 6 7 (by decide) (by decide) (by decide) (hV 0 6 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 0 6 8 (by decide) (by decide) (by decide) (by change sarea (V 0) (V 6) (V 8) < 0; rw [sarea_swap₁₂ (V 6) (V 0), neg_lt_zero]; exact B.X_afg.2.2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 3 (by decide) (by decide) (by decide) (hV 1 2 3 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 5 (by decide) (by decide) (by decide) (hV 1 2 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 7 (by decide) (by decide) (by decide) (hV 1 2 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 1) (M := V 2)
      B.X_fgh
      ((hV 1 2 5 (by decide) (by decide)).le)
      ((hV 1 2 6 (by decide) (by decide)).le)
      ((hV 1 2 7 (by decide) (by decide)).le)) (B.area_ne 1 2 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 1 6 8 (by decide) (by decide) (by decide) (hRadial 0)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 4 (by decide) (by decide) (by decide) (hV 2 3 4 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 6 8 (by decide) (by decide) (by decide) (hRadial 1)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 5 (by decide) (by decide) (by decide) (hV 3 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 5 6 (by decide) (by decide) (by decide) (hV 4 5 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 4 7 8 (by decide) (by decide) (by decide) (by
      change sarea (V 4) (V 7) (V 8) < 0
      rw [sarea_swap₁₂ (V 7) (V 4), neg_lt_zero]
      exact lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 7) (M := V 4)
        B.X_fgh
        (by change 0 ≤ sarea (V 7) (V 4) (V 5); rw [show sarea (V 7) (V 4) (V 5) = sarea (V 4) (V 5) (V 7) by unfold sarea; ring]; exact (hV 4 5 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 6); rw [show sarea (V 7) (V 4) (V 6) = sarea (V 4) (V 6) (V 7) by unfold sarea; ring]; exact (hV 4 6 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 7); rw [sarea_self₁₃])) (B.area_ne 7 4 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.endpoint_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 5 7 8 (by decide) (by decide) (by decide) (by change sarea (V 5) (V 7) (V 8) < 0; rw [sarea_swap₁₂ (V 7) (V 5), neg_lt_zero]; exact B.X_fgh.2.2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 6 7 8 (by decide) (by decide) (by decide) B.X_fgh.2.1
  refine ⟨?_, ?_⟩
  · exact B.box_factor 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 22 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 23 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 25 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 26 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 27 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 28 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 29 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 30 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 31 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 32 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 33 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 34 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 9 (by decide)
  exact List.forall_mem_nil _

theorem rowR3_geometry {a h b c d e f : ℝ} {G X : Point}
    (B : Setting a h b c d e f G X)
    (hV : IsConvexPolygon (capHull a h b c d e f G))
    (hRadial : RadialSigns (capHull a h b c d e f G) X 2) : False := by
  let V := capNine a h b c d e f G X
  apply rowR3_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)
  simp only [factorsR3, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 2 (by decide) (by decide) (by decide) (hV 0 1 2 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 7 (by decide) (by decide) (by decide) (hV 0 1 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 0) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 0) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 0 5 6 (by decide) (by decide)).le)
      ((hV 0 5 7 (by decide) (by decide)).le)) (B.area_ne 0 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 6 7 (by decide) (by decide) (by decide) (hV 0 6 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 4 (by decide) (by decide) (by decide) (hV 2 3 4 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 2) (M := V 3)
      B.X_fgh
      ((hV 2 3 5 (by decide) (by decide)).le)
      ((hV 2 3 6 (by decide) (by decide)).le)
      ((hV 2 3 7 (by decide) (by decide)).le)) (B.area_ne 2 3 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 2) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 2) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 2 5 6 (by decide) (by decide)).le)
      ((hV 2 5 7 (by decide) (by decide)).le)) (B.area_ne 2 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 2 6 8 (by decide) (by decide) (by decide) (hRadial 1)
  refine ⟨?_, ?_⟩
  · exact B.cap_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 5 (by decide) (by decide) (by decide) (hV 3 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 6 (by decide) (by decide) (by decide) (hV 3 4 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 3) (M := V 4)
      B.X_fgh
      ((hV 3 4 5 (by decide) (by decide)).le)
      ((hV 3 4 6 (by decide) (by decide)).le)
      ((hV 3 4 7 (by decide) (by decide)).le)) (B.area_ne 3 4 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 6 8 (by decide) (by decide) (by decide) (hRadial 2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 5 6 (by decide) (by decide) (by decide) (hV 4 5 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 6 8 (by decide) (by decide) (by decide) (hRadial 3)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 4 7 8 (by decide) (by decide) (by decide) (by
      change sarea (V 4) (V 7) (V 8) < 0
      rw [sarea_swap₁₂ (V 7) (V 4), neg_lt_zero]
      exact lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 7) (M := V 4)
        B.X_fgh
        (by change 0 ≤ sarea (V 7) (V 4) (V 5); rw [show sarea (V 7) (V 4) (V 5) = sarea (V 4) (V 5) (V 7) by unfold sarea; ring]; exact (hV 4 5 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 6); rw [show sarea (V 7) (V 4) (V 6) = sarea (V 4) (V 6) (V 7) by unfold sarea; ring]; exact (hV 4 6 7 (by decide) (by decide)).le)
        (by change 0 ≤ sarea (V 7) (V 4) (V 7); rw [sarea_self₁₃])) (B.area_ne 7 4 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.endpoint_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 5 6 8 (by decide) (by decide) (by decide) B.X_fgh.1
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 5 7 8 (by decide) (by decide) (by decide) (by change sarea (V 5) (V 7) (V 8) < 0; rw [sarea_swap₁₂ (V 7) (V 5), neg_lt_zero]; exact B.X_fgh.2.2)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 22 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 23 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 24 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 25 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 27 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 29 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 30 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 31 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 32 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 33 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 34 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 35 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 9 (by decide)
  exact List.forall_mem_nil _

theorem rowR4_geometry {a h b c d e f : ℝ} {G X : Point}
    (B : Setting a h b c d e f G X)
    (hV : IsConvexPolygon (capHull a h b c d e f G))
    (hRadial : RadialSigns (capHull a h b c d e f G) X 3) : False := by
  let V := capNine a h b c d e f G X
  apply rowR4_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)
  simp only [factorsR4, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 2 (by decide) (by decide) (by decide) (hV 0 1 2 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 7 (by decide) (by decide) (by decide) (hV 0 1 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 6 7 (by decide) (by decide) (by decide) (hV 0 6 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 2 3 (by decide) (by decide) (by decide) (hV 1 2 3 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 4 7 (by decide) (by decide) (by decide) (hV 1 4 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 4 (by decide) (by decide) (by decide) (hV 2 3 4 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 2) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 2) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 2 5 6 (by decide) (by decide)).le)
      ((hV 2 5 7 (by decide) (by decide)).le)) (B.area_ne 2 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.cap_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 5 (by decide) (by decide) (by decide) (hV 3 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 3) (M := V 4)
      B.X_fgh
      ((hV 3 4 5 (by decide) (by decide)).le)
      ((hV 3 4 6 (by decide) (by decide)).le)
      ((hV 3 4 7 (by decide) (by decide)).le)) (B.area_ne 3 4 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 3 6 8 (by decide) (by decide) (by decide) (hRadial 2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 5 6 (by decide) (by decide) (by decide) (hV 4 5 6 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 4) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 4) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 4 5 6 (by decide) (by decide)).le)
      ((hV 4 5 7 (by decide) (by decide)).le)) (B.area_ne 4 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 4 6 8 (by decide) (by decide) (by decide) (hRadial 3)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 5 6 8 (by decide) (by decide) (by decide) B.X_fgh.1
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 5 7 8 (by decide) (by decide) (by decide) (by change sarea (V 5) (V 7) (V 8) < 0; rw [sarea_swap₁₂ (V 7) (V 5), neg_lt_zero]; exact B.X_fgh.2.2)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 22 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 23 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 24 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 25 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 26 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 27 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 29 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 30 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 31 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 32 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 33 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 34 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 35 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 9 (by decide)
  exact List.forall_mem_nil _

theorem rowR5_geometry {a h b c d e f : ℝ} {G X : Point}
    (B : Setting a h b c d e f G X)
    (hV : IsConvexPolygon (capHull a h b c d e f G))
    (hRadial : RadialSigns (capHull a h b c d e f G) X 4) : False := by
  let V := capNine a h b c d e f G X
  apply rowR5_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)
  simp only [factorsR5, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 2 (by decide) (by decide) (by decide) (hV 0 1 2 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 1 7 (by decide) (by decide) (by decide) (hV 0 1 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 0) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 0) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 0 5 6 (by decide) (by decide)).le)
      ((hV 0 5 7 (by decide) (by decide)).le)) (B.area_ne 0 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 0 6 7 (by decide) (by decide) (by decide) (hV 0 6 7 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 1 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 1) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 1) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 1 5 6 (by decide) (by decide)).le)
      ((hV 1 5 7 (by decide) (by decide)).le)) (B.area_ne 1 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 3 4 (by decide) (by decide) (by decide) (hV 2 3 4 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 4 5 (by decide) (by decide) (by decide) (hV 2 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 2 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 2) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 2) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 2 5 6 (by decide) (by decide)).le)
      ((hV 2 5 7 (by decide) (by decide)).le)) (B.area_ne 2 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 2 6 8 (by decide) (by decide) (by decide) (hRadial 1)
  refine ⟨?_, ?_⟩
  · exact B.cap_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 4 5 (by decide) (by decide) (by decide) (hV 3 4 5 (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 3 5 8 (by decide) (by decide) (by decide) (lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V 3) (M := V 5)
      B.X_fgh
      (by change 0 ≤ sarea (V 3) (V 5) (V 5); rw [sarea_self₂₃])
      ((hV 3 5 6 (by decide) (by decide)).le)
      ((hV 3 5 7 (by decide) (by decide)).le)) (B.area_ne 3 5 8 (by decide) (by decide) (by decide)).symm)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 3 6 8 (by decide) (by decide) (by decide) (hRadial 2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 4 6 8 (by decide) (by decide) (by decide) (hRadial 3)
  refine ⟨?_, ?_⟩
  · exact B.left_ear_factor
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 5 6 8 (by decide) (by decide) (by decide) B.X_fgh.1
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg false 5 7 8 (by decide) (by decide) (by decide) (by change sarea (V 5) (V 7) (V 8) < 0; rw [sarea_swap₁₂ (V 7) (V 5), neg_lt_zero]; exact B.X_fgh.2.2)
  refine ⟨?_, ?_⟩
  · exact B.triangle_nonneg true 6 7 8 (by decide) (by decide) (by decide) B.X_fgh.2.1
  refine ⟨?_, ?_⟩
  · exact B.box_factor 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 22 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 23 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 24 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 25 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 27 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 28 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 29 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 30 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 31 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 32 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 33 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 34 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.extra_factor 35 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact B.box_factor 8 (by decide)
  exact List.forall_mem_nil _

end Heilbronn.Ten.SevenBoundary.SameUpperCap
