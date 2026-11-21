module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Branches
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Branches

/-! Exclusion of the six-contact count with one lower, one right, and two top points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Setting.excluded (S : Setting a h b c e f X) : False := by
  have hn : sarea (f,1) (X 2) (X 3) ≠ 0 := S.domain.nonzero (a := 4) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with ht | ht
  · exact Tables.Triangular.Branches.excluded S ht
  · exact Tables.Convex.Branches.excluded S ht

theorem minTriangleArea_lt (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hl : 0 < cellCount a h b c e f X .lower) (hr : 0 < cellCount a h b c e f X .right)
    (ht : 2 ≤ cellCount a h b c e f X .top) : minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨_,p⟩ := exists_setting ha hs hm hl hr ht
  exact p.excluded

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
