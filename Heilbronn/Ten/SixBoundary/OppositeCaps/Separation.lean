module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Coordinates

/-! Quantitative separation of the two interior points from their line signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (octagonXY)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "P" => X 0
local notation "Q" => X 1
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "s" => (93/1000 : ℝ)

theorem Placement.line_floor (p : Placement a h b c e f X) (i : Fin 8) :
    s ≤ |sarea P Q (V i)| := by
  have hh := two_le_abs (area_of_le_min p.clearance 6 7 (vertexIndex i)
    (by decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  rw [vertexIndex_apply] at hh
  change 2*(93/2000:ℝ) ≤ |sarea P Q (V i)| at hh
  linarith only [hh]

theorem ha_line_difference (a h : ℝ) (O Z : Point) :
    sarea O Z (0,h) - sarea O Z (0,a) = (h-a)*(Z.1-O.1) := by
  unfold sarea
  ring

theorem bc_line_difference (b c : ℝ) (O Z : Point) :
    sarea O Z (b,0) - sarea O Z (c,0) = (c-b)*(Z.2-O.2) := by
  unfold sarea
  ring

private theorem displacement_of_span {span d : ℝ}
    (h₀ : 0 < span) (h₁ : span < 753/1000) (hprod : 2*s ≤ span*d) :
    (62/251 : ℝ) ≤ d := by
  have hd := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2*s).trans_le hprod) h₀.le
  linarith only [hprod,mul_lt_mul_of_pos_right h₁ hd]

/-- When the left contacts have opposite signs, the sign at the higher contact
fixes the direction and gives a quantitative horizontal displacement. -/
theorem Placement.ha_separation (p : Placement a h b c e f X) :
    (0 < sarea P Q (0,h) → sarea P Q (0,a) < 0 → (62/251:ℝ) ≤ Q.1-P.1) ∧
    (sarea P Q (0,h) < 0 → 0 < sarea P Q (0,a) → (62/251:ℝ) ≤ P.1-Q.1) := by
  have hH : s ≤ |sarea P Q (0,h)| := p.line_floor 7
  have hA : s ≤ |sarea P Q (0,a)| := p.line_floor 0
  have hh := (p.projected_bounds.spans (h-a) (by simp [sideSpans])).2
  have hz := sub_pos.mpr p.anchors.2.1
  constructor
  · intro hp hn
    rw [abs_of_pos hp] at hH
    rw [abs_of_neg hn] at hA
    exact displacement_of_span hz hh (by linarith only [hH,hA,ha_line_difference a h P Q])
  · intro hn hp
    rw [abs_of_neg hn] at hH
    rw [abs_of_pos hp] at hA
    exact displacement_of_span hz hh (by nlinarith only [hH,hA,ha_line_difference a h P Q])

/-- The analogous lower-edge test controls the vertical displacement. -/
theorem Placement.bc_separation (p : Placement a h b c e f X) :
    (0 < sarea P Q (b,0) → sarea P Q (c,0) < 0 → (62/251:ℝ) ≤ Q.2-P.2) ∧
    (sarea P Q (b,0) < 0 → 0 < sarea P Q (c,0) → (62/251:ℝ) ≤ P.2-Q.2) := by
  have hB : s ≤ |sarea P Q (b,0)| := p.line_floor 1
  have hC : s ≤ |sarea P Q (c,0)| := p.line_floor 2
  have hh := (p.projected_bounds.spans (c-b) (by simp [sideSpans])).2
  have hz := sub_pos.mpr p.anchors.2.2.2.2.1
  constructor
  · intro hp hn
    rw [abs_of_pos hp] at hB
    rw [abs_of_neg hn] at hC
    exact displacement_of_span hz hh (by linarith only [hB,hC,bc_line_difference b c P Q])
  · intro hn hp
    rw [abs_of_neg hn] at hB
    rw [abs_of_pos hp] at hC
    exact displacement_of_span hz hh (by nlinarith only [hB,hC,bc_line_difference b c P Q])

private theorem corner_displacements {O Z : Point}
    (ha : 0 < a) (hb : 0 < b) (hea : (21/250:ℝ) < e-a) (hfb : (21/250:ℝ) < f-b)
    (hA : s ≤ sarea O Z (0,a)) (hB : s ≤ -sarea O Z (b,0))
    (hE : s ≤ -sarea O Z (1,e)) (hF : s ≤ sarea O Z (f,1)) :
    2*s/(1-21/250) ≤ Z.1-O.1 ∧ 2*s/(1-21/250) ≤ Z.2-O.2 := by
  let u := Z.1-O.1
  let v := Z.2-O.2
  have hpos : O.1 < Z.1 ∧ O.2 < Z.2 :=
    coords_increase_of_corner_op_signs (a := a) (b := b) (e := e) (f := f) ha hb
      (by linarith only [hea]) (by linarith only [hfb])
      (lt_of_lt_of_le (by norm_num) hA) (by linarith only [hB]) (by linarith only [hE])
      (lt_of_lt_of_le (by norm_num) hF)
  have h₁ : 2*s + (21/250:ℝ)*u ≤ v := by
    unfold sarea at hA hE
    dsimp [u,v]
    nlinarith only [hA,hE,mul_nonneg (sub_nonneg.mpr hea.le) (sub_pos.mpr hpos.1).le]
  have h₂ : 2*s + (21/250:ℝ)*v ≤ u := by
    unfold sarea at hB hF
    dsimp [u,v]
    nlinarith only [hB,hF,mul_nonneg (sub_nonneg.mpr hfb.le) (sub_pos.mpr hpos.2).le]
  change 2*s/(1-21/250) ≤ u ∧ 2*s/(1-21/250) ≤ v
  constructor <;> apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1-21/250)).2
  · linarith only [h₁,h₂]
  · linarith only [h₁,h₂]

/-- Opposite signs at the two corner pairs force simultaneous separation. -/
theorem Placement.corner_separation (p : Placement a h b c e f X)
    (hA : 0 < sarea P Q (0,a)) (hB : sarea P Q (b,0) < 0)
    (hE : sarea P Q (1,e) < 0) (hF : 0 < sarea P Q (f,1)) :
    2*s/(1-21/250) ≤ Q.1-P.1 ∧ 2*s/(1-21/250) ≤ Q.2-P.2 := by
  have h₀ : s ≤ |sarea P Q (0,a)| := p.line_floor 0
  have h₁ : s ≤ |sarea P Q (b,0)| := p.line_floor 1
  have h₂ : s ≤ |sarea P Q (1,e)| := p.line_floor 4
  have h₃ : s ≤ |sarea P Q (f,1)| := p.line_floor 5
  obtain ⟨hea,_,hfb,_⟩ := p.projected_bounds.overlap_rational
  exact corner_displacements p.anchors.1 p.anchors.2.2.2.1 hea hfb
    (by rwa [abs_of_pos hA] at h₀) (by rwa [abs_of_neg hB] at h₁)
    (by rwa [abs_of_neg hE] at h₂) (by rwa [abs_of_pos hF] at h₃)

/-- Reversing the four corner signs reverses both displacements. -/
theorem Placement.corner_separation_reverse (p : Placement a h b c e f X)
    (hA : sarea P Q (0,a) < 0) (hB : 0 < sarea P Q (b,0))
    (hE : 0 < sarea P Q (1,e)) (hF : sarea P Q (f,1) < 0) :
    2*s/(1-21/250) ≤ P.1-Q.1 ∧ 2*s/(1-21/250) ≤ P.2-Q.2 := by
  have h₀ : s ≤ |sarea P Q (0,a)| := p.line_floor 0
  have h₁ : s ≤ |sarea P Q (b,0)| := p.line_floor 1
  have h₂ : s ≤ |sarea P Q (1,e)| := p.line_floor 4
  have h₃ : s ≤ |sarea P Q (f,1)| := p.line_floor 5
  obtain ⟨hea,_,hfb,_⟩ := p.projected_bounds.overlap_rational
  apply corner_displacements p.anchors.1 p.anchors.2.2.2.1 hea hfb <;>
    rw [sarea_swap₁₂]
  · rwa [abs_of_neg hA] at h₀
  · rw [neg_neg, ← abs_of_pos hB]
    exact h₁
  · rw [neg_neg, ← abs_of_pos hE]
    exact h₂
  · rwa [abs_of_neg hF] at h₃

/-- The lower occupant has a fixed gap to each end of the diagonal's bounding box. -/
theorem Placement.lower_separation (p : Placement a h b c e f X)
    (hp : InCell a h b c e f P .lower) :
    2*s/(1-31/251) ≤ c-P.1 ∧ 2*s/(1-31/251) ≤ h-P.2 := by
  have hc := (p.projected_bounds.offsets (1-c) (by simp [cornerOffsets])).1
  have hh := (p.projected_bounds.offsets (1-h) (by simp [cornerOffsets])).1
  have hs := anchor_free_area_ge p.clearance 3 1 (by decide) (by decide) (by decide) 0
  change s ≤ |sarea (c,0) (0,h) P| at hs
  rw [abs_of_pos hp.2.2.2] at hs
  unfold sarea at hs
  obtain ⟨h₁,h₂⟩ := free_span_clearance_closed p.anchors p.clearance 0 (p.square 0)
  have hx : s ≤ h*P.1 := by nlinarith only [h₁,mul_nonneg p.anchors.1.le (p.square 0).1]
  have hy : s ≤ c*P.2 := by nlinarith only [h₂,mul_nonneg p.anchors.2.2.2.1.le (p.square 0).2.2.1]
  have hdx : 2*s ≤ h*(c-P.1) := by nlinarith only [hs,hy]
  have hdy : 2*s ≤ c*(h-P.2) := by nlinarith only [hs,hx]
  have h' := p.anchors.1.trans p.anchors.2.1
  have c' := p.anchors.2.2.2.1.trans p.anchors.2.2.2.2.1
  constructor <;> apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-31/251)).2
  · rw [mul_comm (c-P.1)]
    exact hdx.trans (mul_le_mul_of_nonneg_right (show h ≤ 1-31/251 by linarith only [hh])
      (pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2*s).trans_le hdx) h'.le).le)
  · rw [mul_comm (h-P.2)]
    exact hdy.trans (mul_le_mul_of_nonneg_right (show c ≤ 1-31/251 by linarith only [hc])
      (pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2*s).trans_le hdy) c'.le).le)

end Heilbronn.Ten.SixBoundary.OppositeCaps
