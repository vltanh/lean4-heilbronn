module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.EarBounds

/-! Project the exterior point upward until an actual ear constraint is tight. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open Nine.QuadrilateralHull (quadArea)
open EightBoundary (EightAnchors EarBudgets boundaryThreshold boundaryBounds_of_ears)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G
local notation "s" => (93 / 1000 : ℝ)

/-- The projected octagon satisfies the eight-contact budget whenever its upper-right ear does. -/
theorem Setting.projection (S : Setting a h b c d e f G O P)
    (ht : s ≤ (f-G.1)*(1-e)) : EightBoundary.BoundaryBounds a b c d e f G.1 h := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hg,_,_,_⟩ := upper_support_height S
  have hA : EightAnchors a b c d e f G.1 h :=
    ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,S.G_open.1,hg,hfc.trans_lt hc⟩
  have hABH := S.hull_area 0 1 7 (by decide) (by decide)
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  have hBCD := S.hull_area 1 2 3 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  have hDEF := S.hull_area 3 4 5 (by decide) (by decide)
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  have hAGH := S.hull_area 0 6 7 (by decide) (by decide)
  simp [capHull,sarea] at hABH hABC hBCD hCDE hDEF hFGH hAGH
  apply boundaryBounds_of_ears hA
  constructor
  · change s ≤ b*(h-a); linarith only [hABH]
  · change s ≤ a*(c-b); linarith only [hABC]
  · change s ≤ d*(c-b); linarith only [hBCD]
  · change s ≤ (1-c)*(e-d); linarith only [hCDE]
  · change s ≤ (1-f)*(e-d); linarith only [hDEF]
  · change s ≤ (1-e)*(f-G.1); linarith only [ht]
  · change s ≤ (1-h)*(f-G.1)
    nlinarith only [hFGH,mul_nonneg (hb.le.trans hbf) (sub_nonneg.mpr S.G_open.2.2.2.le)]
  · change s ≤ G.1*(h-a); linarith only [hAGH]

/-- When the left upper contact is no lower than the right one, projection to the top preserves all ears. -/
theorem Setting.projection_of_height (S : Setting a h b c d e f G O P) (heh : e ≤ h) :
    EightBoundary.BoundaryBounds a b c d e f G.1 h := by
  obtain ⟨_,hg,_,_,_⟩ := upper_support_height S
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  simp [capHull,sarea] at hFGH
  obtain ⟨⟨_,_,_,hb,_,_,_,_,_,hbf,_⟩,_,_⟩ := S.anchors
  have hf : 0 ≤ f := hb.le.trans hbf
  apply S.projection
  nlinarith only [hFGH,mul_nonneg hf (sub_nonneg.mpr S.G_open.2.2.2.le),
    mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr heh)]

/-- A quarter turn sends the projected top side to the left side, where the
eight-contact side-cap bound applies. -/
private theorem projected_top_area (B : EightBoundary.BoundaryBounds a b c d e f G.1 h) :
    2*quadArea (1,e) (f,1) (G.1,1) (0,h) < 8*s := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf⟩ := B.anchors
  have hA : EightAnchors G.1 (1-h) (1-a) b c (1-d) (1-e) f :=
    ⟨hg,hgf,hf,by linarith,by linarith,by linarith,hb,hbc,hc,by linarith,by linarith,by linarith⟩
  have hE : EarBudgets G.1 (1-h) (1-a) b c (1-d) (1-e) f := by
    obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩ := B.ears
    constructor <;> linarith only [t1,t2,t3,t4,t5,t6,t7,t8]
  have hQ := EightBoundary.same_side_cap_area_lt (boundaryBounds_of_ears hA hE)
  unfold boundaryThreshold quadArea sarea at hQ
  unfold quadArea sarea
  linarith only [hQ]

theorem Setting.top_cap_area (S : Setting a h b c d e f G O P) :
    2*quadArea (V 4) (V 5) (V 6) (V 7) < 8*s := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hg,_,_,_⟩ := upper_support_height S
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hEFG := S.hull_area 4 5 6 (by decide) (by decide)
  change s ≤ sarea (1,e) (f,1) G at hEFG
  let cost (z : ℝ) := sarea (1,e) (f,1) (G.1,z)
  let area (z : ℝ) := 2*quadArea (1,e) (f,1) (G.1,z) (0,h)
  have hcost (z : ℝ) : cost z = (1-f)*(1-z)+(f-G.1)*(1-e) := by unfold cost sarea; ring
  have increase {z₁ z₂ : ℝ} (hle : z₁ ≤ z₂) : area z₁ ≤ area z₂ := by
    unfold area quadArea sarea
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hle)]
  change area G.2 < 8*s
  by_cases hp : s ≤ (f-G.1)*(1-e)
  · exact (increase S.G_open.2.2.2.le).trans_lt (projected_top_area (S.projection hp))
  let z := 1-(s-(f-G.1)*(1-e))/(1-f)
  have hden : 0 < 1-f := sub_pos.mpr hf₁
  have hcostz : cost z = s := by
    rw [hcost]
    unfold z
    field_simp [hden.ne']
    ring
  have hz₁ : z ≤ 1 := by dsimp [z]; linarith only [div_pos (sub_pos.mpr (lt_of_not_ge hp)) hden]
  have hz : G.2 ≤ z := by
    change s ≤ cost G.2 at hEFG
    rw [hcost] at hEFG
    dsimp [z]
    have hfin : (s-(f-G.1)*(1-e))/(1-f) ≤ 1-G.2 :=
      (div_le_iff₀ hden).2 (by linarith only [hEFG])
    linarith only [hfin]
  obtain ⟨hLeft,hRight,_,_⟩ := S.ear_metrics
  have hh₄ : 4*s ≤ h := by nlinarith only [hLeft,mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hc.le)]
  have he₄ : 4*s ≤ e := by nlinarith only [hRight,mul_nonneg (hd.trans hde).le hb.le]
  have hhu : (1-G.1)*(4*s) + G.1*(4*s) ≤ (1-G.1)*h+G.1*e :=
    add_le_add (mul_le_mul_of_nonneg_left hh₄ (sub_nonneg.mpr S.G_open.2.1.le))
      (mul_le_mul_of_nonneg_left he₄ S.G_open.1.le)
  have hsum : area z = cost z + z-(1-G.1)*h-G.1*e := by unfold area cost quadArea sarea; ring
  have hbelow : area z < 8*s := by linarith only [hz₁,hhu,hsum,hcostz]
  exact (increase hz).trans_lt hbelow

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
