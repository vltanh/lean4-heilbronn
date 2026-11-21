module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Projection

/-! Three same-side caps below the threshold, by projection and square symmetry. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open Nine.QuadrilateralHull (quadArea)
open SameUpperCap (capHull)
open EightBoundary (EightAnchors EarBudgets boundaryBounds_of_ears same_side_cap_area_lt)

local notation "s" => (93/1000 : ℝ)

private theorem bottom_projected {a b c d e f g h : ℝ} (B : EightBoundary.BoundaryBounds a b c d e f g h) :
    2*quadArea (0,a) (b,0) (c,0) (1,d) < 8*s := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf⟩ := B.anchors
  have hA : EightAnchors (1-c) d e (1-f) (1-g) h a (1-b) := by
    refine ⟨by linarith only [hc],by linarith only [hbc],by linarith only [hb],hd,hde,he,
      by linarith only [hf],by linarith only [hgf],by linarith only [hg],ha,hah,hh⟩
  have hE : EarBudgets (1-c) d e (1-f) (1-g) h a (1-b) := by
    obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩ := B.ears
    constructor <;> linarith only [t1,t2,t3,t4,t5,t6,t7,t8]
  have hm := same_side_cap_area_lt (boundaryBounds_of_ears hA hE)
  unfold quadArea sarea at hm ⊢
  linarith only [hm]

private theorem right_projected {a b c d e f g h : ℝ} (B : EightBoundary.BoundaryBounds a b c d e f g h) :
    2*quadArea (c,0) (1,d) (1,e) (f,1) < 8*s := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf⟩ := B.anchors
  have hA : EightAnchors (1-e) (1-f) (1-g) (1-h) (1-a) (1-b) (1-c) (1-d) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf]
  have hE : EarBudgets (1-e) (1-f) (1-g) (1-h) (1-a) (1-b) (1-c) (1-d) := by
    obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩ := B.ears
    constructor <;> linarith only [t1,t2,t3,t4,t5,t6,t7,t8]
  have hm := same_side_cap_area_lt (boundaryBounds_of_ears hA hE)
  unfold quadArea sarea at hm ⊢
  linarith only [hm]

theorem projected_caps {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    let V := capHull a h b c d e f G
    2*quadArea (V 0) (V 1) (V 2) (V 3) < 8*s ∧
    2*quadArea (V 2) (V 3) (V 4) (V 5) < 8*s ∧
    2*quadArea (V 6) (V 7) (V 0) (V 1) < 8*s := by
  have B := S.projection_of_height hh
  have hb := B.anchors.2.2.2.1
  refine ⟨bottom_projected B,right_projected B,?_⟩
  have hL := same_side_cap_area_lt B
  change 2*quadArea G (0,h) (0,a) (b,0) < 8*s
  unfold quadArea sarea at hL ⊢
  nlinarith only [hL,mul_nonneg hb.le (sub_nonneg.mpr S.G_open.2.2.2.le)]

end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
