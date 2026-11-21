module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Setting
import Heilbronn.Ten.SixBoundary.TwoLowerSide.Assembly

/-!
# Two lower points, an upper point, and a side-cap point

The two closed-square cap locations are retained under the lower-pair
normalization. Each of the eight lower-line cases is excluded by the
corresponding tree in `N6_TWO_LOWER_SIDE_TABLES.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization

/-- The two-lower side-cap placement is impossible at competitive clearance,
including when the side-cap point lies on a square side. -/
theorem excluded {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}
    (p : Placement a h b c e f X u) : False := by
  obtain ⟨a,h,b,c,e,f,X,u,p,hQ,hP⟩ := p.lower_cases
  rcases hP with hP | hP
  · cases u
    · exact rootsIRmixed p hP hQ
    · exact rootsILmixed p hP hQ
  · obtain ⟨a,h,b,c,e,f,X,u,p,hP,hQ,hn,ha,hb⟩ := p.central_line_cases hP hQ
    cases u
    · exact rootsIRcentral p hP hQ ha hb hn
    · exact rootsILcentral p hP hQ ha hb hn

theorem minTriangleArea_lt_threshold {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : InCell a h b c e f (X 2) .upper) (hS : u.outside h c e f (X 3)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  exact excluded ⟨hA,hX,hm,hP,hQ,hR,hS⟩

end Heilbronn.Ten.SixBoundary.TwoLowerSide
