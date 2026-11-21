module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.Relabel

/-! The exact hexagonal hull with two lower and two upper points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Normalization TwoLowerSide
open Nine.SixBoundary (transpose)

structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  lower : LowerData a h b c e f X
  upperR : InCell a h b c e f (X 2) .upper
  upperS : InCell a h b c e f (X 3) .upper

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem placement (hA : NAnchors a h b c e f) (hS : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : InCell a h b c e f (X 2) .upper) (hU : InCell a h b c e f (X 3) .upper) :
    Placement a h b c e f X :=
  ⟨⟨hA,hS,hm,hP,hQ,hR.1,hU.1⟩,hR,hU⟩

theorem Placement.swap (p : Placement a h b c e f X) :
    Placement a h b c e f (X ∘ Equiv.swap 0 1) :=
  ⟨p.lower.swap,p.upperR,p.upperS⟩

theorem Placement.transpose (p : Placement a h b c e f X) :
    Placement b c a h f e (Nine.SixBoundary.transpose ∘ X) := by
  have hm : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e (Nine.SixBoundary.transpose ∘ X)) := by
    simpa only [minTriangleArea_transpose] using p.lower.clearance
  refine placement (anchors_transpose p.lower.anchors) (fun i => ?_) hm
    (inCell_transpose p.lower.lowerP) (inCell_transpose p.lower.lowerQ)
    (inCell_transpose p.upperR) (inCell_transpose p.upperS)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.lower.square i
  exact ⟨h₃,h₄,h₁,h₂⟩

theorem Placement.swapUpper (p : Placement a h b c e f X) :
    Placement a h b c e f (X ∘ Equiv.swap 2 3) :=
  placement p.lower.anchors (fun i => p.lower.square (Equiv.swap 2 3 i))
    (relabel_clearance p.lower.clearance (Equiv.swap 2 3) (Equiv.swap 2 3).injective)
    p.lower.lowerP p.lower.lowerQ p.upperS p.upperR

/-- Orient the line joining the two upper points by its determinant at H. -/
theorem Placement.orient_upper (p : Placement a h b c e f X) :
    ∃ Y : Fin 4 → Point, Placement a h b c e f Y ∧ Y 0 = X 0 ∧ Y 1 = X 1 ∧
      sarea (0,h) (Y 2) (Y 3) < 0 := by
  rcases lt_or_gt_of_ne (p.lower.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hn | hp
  · exact ⟨X,p,rfl,rfl,hn⟩
  · refine ⟨_,p.swapUpper,rfl,rfl,?_⟩
    change sarea (0,h) (X 3) (X 2) < 0
    rw [sarea_swap₂₃]
    exact neg_lt_zero.mpr hp

theorem Placement.lower_cases (p : Placement a h b c e f X) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point),
      Placement a' h' b' c' e' f' Y ∧ NormalLower a' h' b' c' Y := by
  obtain ⟨i,j,hi,hj,he⟩ := lower_pair_support_cells_closed p.lower.anchors p.lower.square
    p.lower.clearance (by decide) p.lower.lowerP p.lower.lowerQ
  rcases he with rfl | rfl
  · cases j with
    | I => exact ⟨a,h,b,c,e,f,_,p.swap,hi,Or.inl hj⟩
    | II => exact ⟨a,h,b,c,e,f,X,p,hj,Or.inr hi⟩
    | III => exact ⟨b,c,a,h,f,e,_,p.transpose.swap,
        inLowerSupportCell_transpose hi,Or.inl (inLowerSupportCell_transpose hj)⟩
  · cases i with
    | I => exact ⟨a,h,b,c,e,f,X,p,hj,Or.inl hi⟩
    | II => exact ⟨a,h,b,c,e,f,X,p,hj,Or.inr hi⟩
    | III => exact ⟨b,c,a,h,f,e,_,p.transpose,
        inLowerSupportCell_transpose hj,Or.inl (inLowerSupportCell_transpose hi)⟩

/-- In the central placement choose the orientation of the lower line:
H is negative and A and B are positive. -/
theorem Placement.central_line_cases (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point),
      Placement a' h' b' c' e' f' Y ∧
      InLowerSupportCell a' h' b' c' (Y 0) .II ∧ InLowerSupportCell a' h' b' c' (Y 1) .II ∧
      sarea (0,h') (Y 0) (Y 1) < 0 ∧ 0 < sarea (0,a') (Y 0) (Y 1) ∧
      0 < sarea (b',0) (Y 0) (Y 1) := by
  suffices normal (Z : Fin 4 → Point) (q : Placement a h b c e f Z)
      (hY : InLowerSupportCell a h b c (Z 0) .II) (hZ : InLowerSupportCell a h b c (Z 1) .II)
      (hn : sarea (0,h) (Z 0) (Z 1) < 0) :
      ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point),
        Placement a' h' b' c' e' f' Y ∧
        InLowerSupportCell a' h' b' c' (Y 0) .II ∧ InLowerSupportCell a' h' b' c' (Y 1) .II ∧
        sarea (0,h') (Y 0) (Y 1) < 0 ∧ 0 < sarea (0,a') (Y 0) (Y 1) ∧
        0 < sarea (b',0) (Y 0) (Y 1)
  · rcases lt_or_gt_of_ne (p.lower.area_ne 1 6 7 (by decide) (by decide) (by decide)) with hn | hp
    · exact normal X p hP hQ hn
    · apply normal _ p.swap hQ hP
      change sarea (0,h) (X 1) (X 0) < 0
      rw [sarea_swap₂₃]
      exact neg_lt_zero.mpr hp
  · rcases lt_or_gt_of_ne (q.lower.area_ne 3 6 7 (by decide) (by decide) (by decide)) with hc | hc
    · obtain ⟨ha,hb⟩ := q.lower.central_same_line hY hn hc
      exact ⟨a,h,b,c,e,f,Z,q,hY,hZ,hn,ha,hb⟩
    · rcases lt_or_gt_of_ne (q.lower.area_ne 0 6 7 (by decide) (by decide) (by decide)) with ha | ha <;>
        rcases lt_or_gt_of_ne (q.lower.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hb | hb
      · refine ⟨b,c,a,h,f,e,_,q.transpose,?_,?_,?_,?_,?_⟩
        · simpa only [Function.comp_apply,SupportCell.transpose] using inLowerSupportCell_transpose hY
        · simpa only [Function.comp_apply,SupportCell.transpose] using inLowerSupportCell_transpose hZ
        · change 0 < sarea (c,0) (Z 0) (Z 1) at hc
          simp only [Function.comp_apply]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [hc]
        · change sarea (b,0) (Z 0) (Z 1) < 0 at hb
          simp only [Function.comp_apply]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [hb]
        · change sarea (0,a) (Z 0) (Z 1) < 0 at ha
          simp only [Function.comp_apply]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [ha]
      · exact (q.lower.central_bad_orientation hY hZ ha hb).elim
      · exfalso
        apply q.lower.swap.central_bad_orientation hZ hY
        · change sarea (0,a) (Z 1) (Z 0) < 0
          rw [sarea_swap₂₃]
          exact neg_lt_zero.mpr ha
        · change 0 < sarea (b,0) (Z 1) (Z 0)
          rw [sarea_swap₂₃]
          exact neg_pos.mpr hb
      · exact ⟨a,h,b,c,e,f,Z,q,hY,hZ,hn,ha,hb⟩


end Heilbronn.Ten.SixBoundary.ExactHull
