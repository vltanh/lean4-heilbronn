module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Setting

/-! Initial anchor bounds and the capacities of the actual side-pair ears. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open TwoLowerCaps (top_costs_of_clearance)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)
local notation "U" => sarea (1,e) (c,0) (X 2)

theorem Placement.top_costs (p : Placement a h b c e f X) :
    s ≤ (X 1).1-f ∧ s ≤ (X 1).2-e ∧
      s ≤ (1-e)*((X 1).1-f) ∧ s ≤ (1-f)*((X 1).2-e) := by
  have ht := p.area_abs 4 5 7 (by decide) (by decide) (by decide)
  change s ≤ |sarea (1,e) (f,1) (X 1)| at ht
  have hn : sarea (1,e) (f,1) (X 1) < 0 := p.topQ
  rw [abs_of_neg hn] at ht
  exact top_costs_of_clearance p.anchors (p.square 1) hn ht

theorem Placement.top_budget (p : Placement a h b c e f X) :
    s ≤ (1-e)*(1-f) := by
  have he : e < 1 := p.anchors.2.2.2.2.2.2.2.1.trans_lt p.anchors.2.2.1
  exact p.top_costs.2.2.1.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (p.square 1).2.1 f) (sub_nonneg.mpr he.le))

theorem Placement.right_ceiling (p : Placement a h b c e f X) : e ≤ 897/1000 := by
  have hB := (lower_contacts_gt p.anchors p.clearance).2
  have hf : α ≤ f := hB.le.trans p.anchors.2.2.2.2.2.2.2.2.1
  have he : e < 1 := p.anchors.2.2.2.2.2.2.2.1.trans_lt p.anchors.2.2.1
  have hb := p.top_budget.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1)
    (sub_nonneg.mpr he.le))
  nlinarith only [hb]

theorem Placement.bottom_contact_bound (p : Placement a h b c e f X) : b ≤ 203/897 := by
  have hb : b < 1 := p.anchors.2.2.2.2.1.trans p.anchors.2.2.2.2.2.1
  have h := p.side_support.trans (mul_le_mul_of_nonneg_right p.right_ceiling (sub_nonneg.mpr hb.le))
  nlinarith only [h]

theorem Placement.right_bottom_area (p : Placement a h b c e f X) :
    s ≤ (c-b)*(X 2).2 := (free_span_clearance_closed p.anchors p.clearance 2 (p.square 2)).2

theorem Placement.outer_area_le (p : Placement a h b c e f X) :
    U ≤ (1-c)*(e-(X 2).2) := by
  have he : 0 < e := p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1
  unfold sarea
  nlinarith only [mul_nonneg he.le (sub_nonneg.mpr (p.square 2).2.1)]

theorem Placement.bottom_ceiling (p : Placement a h b c e f X) : c ≤ 609/1000 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,_,_,_⟩ := p.anchors
  have hb0 := (lower_contacts_gt p.anchors p.clearance).2
  have H : 3*s ≤ e*(1-c) := p.outer_area.trans (p.outer_area_le.trans (by
    nlinarith only [mul_nonneg (sub_pos.mpr hc).le (p.square 2).2.2.1]))
  have hcomp := mul_nonneg (sub_nonneg.mpr hb0.le) (sub_nonneg.mpr H)
  have h₁ : 0 ≤ e*(c-α)*(1-c)-s*(1+2*c-3*α) := by
    nlinarith only [p.side_constraint,hcomp]
  have h₂ : 0 ≤ (897/1000)*(c-α)*(1-c)-s*(1+2*c-3*α) := by
    nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr p.right_ceiling)
      (mul_nonneg (sub_pos.mpr (hb0.trans hbc)).le (sub_nonneg.mpr hc.le))]
  by_contra! hbad
  have hm : 0 ≤ (c-609/1000)*((897/1000)*(c+609/1000-1-α)+2*s) :=
    mul_nonneg (sub_nonneg.mpr hbad.le) (by linarith only [hbad])
  nlinarith only [h₂,hm]

/-- The actual bottom span lets the two retained clearances force the
outer point to project beyond 23/25. -/
theorem Placement.outer_projection (p : Placement a h b c e f X) : 23/25 ≤ (X 2).1 := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := p.anchors
  obtain ⟨hr,_,_,_,_,_,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  have hb0 := (lower_contacts_gt p.anchors p.clearance).2
  let r := (X 2).1
  let w := (X 2).2
  let x := c-b
  let E : ℝ := 897/1000
  have hx : 0 < x := sub_pos.mpr hbc
  have hfirst : 3*s*x ≤ E*x*(r-c)-s*(1-c) := by
    have h := mul_le_mul_of_nonneg_right p.outer_area hx.le
    change 3*s*x ≤ sarea (1,e) (c,0) (X 2)*x at h
    unfold sarea at h
    have hs := mul_le_mul_of_nonneg_left p.right_bottom_area (sub_nonneg.mpr hc.le)
    have heu := mul_nonneg (sub_nonneg.mpr p.right_ceiling) (mul_nonneg hx.le (sub_pos.mpr hr).le)
    dsimp [E,x,r] at h hs heu ⊢
    nlinarith only [h,hs,heu]
  have ht : s*(1-b) ≤ x*(E*(r-b-x)-2*s) := by
    dsimp [x]
    nlinarith only [hfirst]
  by_contra! hn
  change r < 23/25 at hn
  have hz : s*(1-b) ≤ x*(E*(23/25-b-x)-2*s) :=
    ht.trans (by nlinarith only [mul_nonneg (sub_pos.mpr hn).le (mul_nonneg hx.le (by norm_num [E] : 0 ≤ E))])
  have hbad : 4*E*s*(1-b) ≤ (E*(23/25-b)-2*s)^2 := by
    have hy := mul_le_mul_of_nonneg_left hz (by norm_num [E] : 0 ≤ 4*E)
    nlinarith only [hy,sq_nonneg (2*E*x-(E*(23/25-b)-2*s))]
  have hs : 0 ≤ E*(b-α)*(E*(2*(23/25)-b-α)-8*s) :=
    mul_nonneg (mul_nonneg (by norm_num [E]) (sub_nonneg.mpr hb0.le))
      (by norm_num [E]; linarith only [p.bottom_contact_bound])
  norm_num [E] at hbad hs
  nlinarith only [hbad,hs]

theorem Placement.lower_diagonal_area (p : Placement a h b c e f X) : 4*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  obtain ⟨hA,hB⟩ := lower_ear_bounds p.anchors p.clearance
  have hhc := mul_pos (ha.trans hah) (hb.trans hbc)
  have h₁ : a*(h-a) ≤ h^2/4 := by nlinarith only [sq_nonneg (2*a-h)]
  have h₂ : b*(c-b) ≤ c^2/4 := by nlinarith only [sq_nonneg (2*b-c)]
  have hl := mul_le_mul hA hB (by norm_num : 0 ≤ s) (mul_nonneg ha.le (sub_pos.mpr hbc).le)
  have hu := mul_le_mul h₁ h₂ (mul_nonneg hb.le (sub_pos.mpr hbc).le)
    (by positivity : 0 ≤ h^2/4)
  by_contra! hn
  have hn' := mul_pos (sub_pos.mpr hn) (by linarith only [hhc] : 0 < 4*s+h*c)
  nlinarith only [hl,hu,hn']

/-- The bottom ear cannot reach three halves of the base clearance. -/
theorem Placement.bottom_ear_ceiling (p : Placement a h b c e f X) : (c-b)*(X 2).2 < (3/2)*s := by
  obtain ⟨_,_,_,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  have hb₀ := (lower_contacts_gt p.anchors p.clearance).2
  have he : 0 ≤ e := (p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1).le
  let x := c-b
  let y := 1-c
  let w := (X 2).2
  let A := x*w
  let B := y*(e-w)
  let C := x*(e-w)+y*w
  have hB : 3*s ≤ B := p.outer_area.trans p.outer_area_le
  have hsum : A+B+C ≤ (897/1000)*(1-α) := by
    dsimp [A,B,C,x,y]
    nlinarith only [mul_le_mul p.right_ceiling (sub_le_sub_left hb₀.le 1)
      (sub_nonneg.mpr (hbc.trans hc).le) (by norm_num : (0:ℝ) ≤ 897/1000)]
  by_contra! hn
  change (3/2)*s ≤ A at hn
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (sub_pos.mpr hbc).le
      (sub_pos.mpr (SidePairCases.right_signs p.anchors (p.square 2) p.outerR).2.1).le)
    (mul_nonneg (sub_nonneg.mpr hc.le) (p.square 2).2.2.1)
  have hu : C ≤ (897/1000)*(1-α)-(9/2)*s := by linarith only [hsum,hn,hB]
  have hsq := (sq_le_sq₀ hC (by norm_num : 0 ≤ (897/1000:ℝ)*(1-α)-(9/2)*s)).mpr hu
  have hl := mul_le_mul hn hB (by norm_num : 0 ≤ 3*s)
    ((by norm_num : 0 ≤ (3/2)*s).trans hn)
  have hn' : 4*A*B ≤ C^2 := by
    dsimp [A,B,C]
    nlinarith only [sq_nonneg (x*(e-w)-y*w)]
  nlinarith only [hl,hn',hsq]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
