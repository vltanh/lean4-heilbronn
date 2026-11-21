module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Setting
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Assembly

/-! The six-contact exclusion with one lower point, one upper point, and a side pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem minTriangleArea_lt (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hl : 0 < cellCount a h b c e f X .lower) (hu : 0 < cellCount a h b c e f X .upper)
    (hr : 2 ≤ cellCount a h b c e f X .right) : minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨_, p⟩ := exists_setting ha hs hm hl hu hr
  exact p.excluded

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
