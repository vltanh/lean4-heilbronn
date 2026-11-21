module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Tables

/-!
# The printed triangle upper bounds

Each step replaces one coordinate by its indicated interval endpoint.
The difference is the coordinate displacement times its signed derivative.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

/-- Area bound DFP in case 0. -/
theorem upper0_DFP {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 7) ≤ (35433 / 100000 : ℝ) := by
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 7) = ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (1 : ℝ) * x 2 * x 8 + (1 : ℝ) * x 3 * x 9 + (-1 : ℝ) * x 8 + (-1 : ℝ) * x 9) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (1 : ℝ) * x 2 * x 8 + (1 : ℝ) * x 3 * x 9 + (-1 : ℝ) * x 8 + (-1 : ℝ) * x 9) ≤ ((1 : ℝ) + (-79 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 9 + (-21 / 100 : ℝ) * x 8 + (-1 : ℝ) * x 9) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 3 + (1 : ℝ) * x 8) := by linarith only [box3.1, box3.2, box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step1 : ((1 : ℝ) + (-79 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 9 + (-21 / 100 : ℝ) * x 8 + (-1 : ℝ) * x 9) ≤ ((1289 / 2000 : ℝ) + (-21 / 100 : ℝ) * x 8 + (-11 / 20 : ℝ) * x 9) := by
    have hd : ((-79 / 100 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.1) (neg_nonneg.mpr hd)]
  have step2 : ((1289 / 2000 : ℝ) + (-21 / 100 : ℝ) * x 8 + (-11 / 20 : ℝ) * x 9) ≤ ((44563 / 100000 : ℝ) + (-11 / 20 : ℝ) * x 9) := by
    have hd : ((-21 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.1) (neg_nonneg.mpr hd)]
  have step3 : ((44563 / 100000 : ℝ) + (-11 / 20 : ℝ) * x 9) ≤ ((35433 / 100000 : ℝ)) := by
    have hd : ((-11 / 20 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound DFQ in case 0. -/
theorem upper0_DFQ {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 8) ≤ (18737 / 50000 : ℝ) := by
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box10 : (711 / 1000 : ℝ) ≤ x 10 ∧ x 10 ≤ (89 / 100 : ℝ) := by have h := hx 10; norm_num [low, high] at h ⊢; exact h
  have box11 : (219 / 1000 : ℝ) ≤ x 11 ∧ x 11 ≤ (233 / 500 : ℝ) := by have h := hx 11; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 8) = ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (1 : ℝ) * x 2 * x 10 + (1 : ℝ) * x 3 * x 11 + (-1 : ℝ) * x 10 + (-1 : ℝ) * x 11) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (1 : ℝ) * x 2 * x 10 + (1 : ℝ) * x 3 * x 11 + (-1 : ℝ) * x 10 + (-1 : ℝ) * x 11) ≤ ((1 : ℝ) + (-79 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 11 + (-21 / 100 : ℝ) * x 10 + (-1 : ℝ) * x 11) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 3 + (1 : ℝ) * x 10) := by linarith only [box3.1, box3.2, box10.1, box10.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step1 : ((1 : ℝ) + (-79 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 11 + (-21 / 100 : ℝ) * x 10 + (-1 : ℝ) * x 11) ≤ ((1289 / 2000 : ℝ) + (-21 / 100 : ℝ) * x 10 + (-11 / 20 : ℝ) * x 11) := by
    have hd : ((-79 / 100 : ℝ) + (1 : ℝ) * x 11) ≤ 0 := by linarith only [box11.1, box11.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.1) (neg_nonneg.mpr hd)]
  have step2 : ((1289 / 2000 : ℝ) + (-21 / 100 : ℝ) * x 10 + (-11 / 20 : ℝ) * x 11) ≤ ((49519 / 100000 : ℝ) + (-11 / 20 : ℝ) * x 11) := by
    have hd : ((-21 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box10.1) (neg_nonneg.mpr hd)]
  have step3 : ((49519 / 100000 : ℝ) + (-11 / 20 : ℝ) * x 11) ≤ ((18737 / 50000 : ℝ)) := by
    have hd : ((-11 / 20 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box11.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound DRO in case 0. -/
theorem upper0_DRO {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 3) (physicalPoint x 9) (physicalPoint x 0) ≤ (91693 / 100000 : ℝ) := by
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 9) (physicalPoint x 0) = ((-1 : ℝ) * x 2 * x 12 + (1 : ℝ) * x 13) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 2 * x 12 + (1 : ℝ) * x 13) ≤ ((-71 / 100 : ℝ) * x 12 + (1 : ℝ) * x 13) := by
    have hd : ((-1 : ℝ) * x 12) ≤ 0 := by linarith only [box12.1, box12.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.1) (neg_nonneg.mpr hd)]
  have step1 : ((-71 / 100 : ℝ) * x 12 + (1 : ℝ) * x 13) ≤ ((-8307 / 100000 : ℝ) + (1 : ℝ) * x 13) := by
    have hd : ((-71 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step2 : ((-8307 / 100000 : ℝ) + (1 : ℝ) * x 13) ≤ ((91693 / 100000 : ℝ)) := by
    have hd : 0 ≤ ((1 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound FRO in case 0. -/
theorem upper0_FRO {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 4) (physicalPoint x 9) (physicalPoint x 0) ≤ (443 / 1000 : ℝ) := by
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 4) (physicalPoint x 9) (physicalPoint x 0) = ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) ≤ ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) := by
    have hd : 0 ≤ ((1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  have step1 : ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) ≤ ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) := by
    have hd : ((-1 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step2 : ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) ≤ ((443 / 1000 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound HCF in case 0. -/
theorem upper0_HCF {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 1) (physicalPoint x 2) (physicalPoint x 4) ≤ (14 / 25 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 1) (physicalPoint x 2) (physicalPoint x 4) = ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 3 + (1 : ℝ) * x 1) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 3 + (1 : ℝ) * x 1) ≤ ((14 / 25 : ℝ) + (-14 / 25 : ℝ) * x 0 + (1 : ℝ) * x 0 * x 3) := by
    have hd : 0 ≤ ((1 : ℝ) + (-1 : ℝ) * x 0) := by linarith only [box0.1, box0.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) + (-14 / 25 : ℝ) * x 0 + (1 : ℝ) * x 0 * x 3) ≤ ((203 / 1250 : ℝ) + (71 / 100 : ℝ) * x 3) := by
    have hd : ((-14 / 25 : ℝ) + (1 : ℝ) * x 3) ≤ 0 := by linarith only [box3.1, box3.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.1) (neg_nonneg.mpr hd)]
  have step2 : ((203 / 1250 : ℝ) + (71 / 100 : ℝ) * x 3) ≤ ((14 / 25 : ℝ)) := by
    have hd : 0 ≤ ((71 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound ODF in case 0. -/
theorem upper0_ODF {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 0) (physicalPoint x 3) (physicalPoint x 4) ≤ (1361 / 2000 : ℝ) := by
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 0) (physicalPoint x 3) (physicalPoint x 4) = ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) + (-1 : ℝ) * x 2 * x 3) ≤ ((1 : ℝ) + (-71 / 100 : ℝ) * x 3) := by
    have hd : ((-1 : ℝ) * x 3) ≤ 0 := by linarith only [box3.1, box3.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.1) (neg_nonneg.mpr hd)]
  have step1 : ((1 : ℝ) + (-71 / 100 : ℝ) * x 3) ≤ ((1361 / 2000 : ℝ)) := by
    have hd : ((-71 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1)

/-- Area bound OFR in case 0. -/
theorem upper0_OFR {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 0) (physicalPoint x 4) (physicalPoint x 9) ≤ (443 / 1000 : ℝ) := by
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 0) (physicalPoint x 4) (physicalPoint x 9) = ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) ≤ ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) := by
    have hd : 0 ≤ ((1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  have step1 : ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) ≤ ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) := by
    have hd : ((-1 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step2 : ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) ≤ ((443 / 1000 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound OPH in case 0. -/
theorem upper0_OPH {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 0) (physicalPoint x 7) (physicalPoint x 1) ≤ (79 / 100 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 0) (physicalPoint x 7) (physicalPoint x 1) = ((1 : ℝ) * x 0 * x 8) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 0 * x 8) ≤ ((79 / 100 : ℝ) * x 8) := by
    have hd : 0 ≤ ((1 : ℝ) * x 8) := by linarith only [box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.2) hd]
  have step1 : ((79 / 100 : ℝ) * x 8) ≤ ((79 / 100 : ℝ)) := by
    have hd : 0 ≤ ((79 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  exact step0.trans (step1)

/-- Area bound PDC in case 0. -/
theorem upper0_PDC {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 7) (physicalPoint x 3) (physicalPoint x 2) ≤ (429 / 1250 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 7) (physicalPoint x 3) (physicalPoint x 2) = ((-1 : ℝ) * x 1 * x 2 + (1 : ℝ) * x 1 * x 9 + (1 : ℝ) * x 2 * x 8 + (-1 : ℝ) * x 9) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 1 * x 2 + (1 : ℝ) * x 1 * x 9 + (1 : ℝ) * x 2 * x 8 + (-1 : ℝ) * x 9) ≤ ((-9 / 20 : ℝ) * x 2 + (1 : ℝ) * x 2 * x 8 + (-11 / 20 : ℝ) * x 9) := by
    have hd : ((-1 : ℝ) * x 2 + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box2.1, box2.2, box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step1 : ((-9 / 20 : ℝ) * x 2 + (1 : ℝ) * x 2 * x 8 + (-11 / 20 : ℝ) * x 9) ≤ ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (-11 / 20 : ℝ) * x 9) := by
    have hd : 0 ≤ ((-9 / 20 : ℝ) + (1 : ℝ) * x 8) := by linarith only [box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step2 : ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (-11 / 20 : ℝ) * x 9) ≤ ((869 / 2000 : ℝ) + (-11 / 20 : ℝ) * x 9) := by
    have hd : 0 ≤ ((79 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step3 : ((869 / 2000 : ℝ) + (-11 / 20 : ℝ) * x 9) ≤ ((429 / 1250 : ℝ)) := by
    have hd : ((-11 / 20 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound RHF in case 0. -/
theorem upper0_RHF {x : ℕ → ℝ} (hx : Box false x) :
    sarea (physicalPoint x 9) (physicalPoint x 1) (physicalPoint x 4) ≤ (12847 / 100000 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 9) (physicalPoint x 1) (physicalPoint x 4) = ((-1 : ℝ) * x 0 * x 3 + (1 : ℝ) * x 0 * x 12 + (1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 0 * x 3 + (1 : ℝ) * x 0 * x 12 + (1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) ≤ ((-71 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 13 + (-29 / 100 : ℝ) * x 12) := by
    have hd : ((-1 : ℝ) * x 3 + (1 : ℝ) * x 12) ≤ 0 := by linarith only [box3.1, box3.2, box12.1, box12.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.1) (neg_nonneg.mpr hd)]
  have step1 : ((-71 / 100 : ℝ) * x 3 + (1 : ℝ) * x 3 * x 13 + (-29 / 100 : ℝ) * x 12) ≤ ((-497 / 1250 : ℝ) + (-29 / 100 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) := by
    have hd : 0 ≤ ((-71 / 100 : ℝ) + (1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  have step2 : ((-497 / 1250 : ℝ) + (-29 / 100 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) ≤ ((-43153 / 100000 : ℝ) + (14 / 25 : ℝ) * x 13) := by
    have hd : ((-29 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step3 : ((-43153 / 100000 : ℝ) + (14 / 25 : ℝ) * x 13) ≤ ((12847 / 100000 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound CDF in case 1. -/
theorem upper1_CDF {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 3) (physicalPoint x 4) ≤ (11 / 20 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 3) (physicalPoint x 4) = ((1 : ℝ) + (-1 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 2 * x 3) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) + (-1 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 2 * x 3) ≤ ((11 / 20 : ℝ) + (9 / 20 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 3) := by
    have hd : ((-1 : ℝ) + (1 : ℝ) * x 2) ≤ 0 := by linarith only [box2.1, box2.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step1 : ((11 / 20 : ℝ) + (9 / 20 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 3) ≤ ((1739 / 2000 : ℝ) + (-71 / 100 : ℝ) * x 3) := by
    have hd : ((9 / 20 : ℝ) + (-1 : ℝ) * x 3) ≤ 0 := by linarith only [box3.1, box3.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.1) (neg_nonneg.mpr hd)]
  have step2 : ((1739 / 2000 : ℝ) + (-71 / 100 : ℝ) * x 3) ≤ ((11 / 20 : ℝ)) := by
    have hd : ((-71 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2))

/-- Area bound CDR in case 1. -/
theorem upper1_CDR {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 3) (physicalPoint x 9) ≤ (81307 / 100000 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 3) (physicalPoint x 9) = ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 13 + (-1 : ℝ) * x 2 * x 12 + (1 : ℝ) * x 13) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 13 + (-1 : ℝ) * x 2 * x 12 + (1 : ℝ) * x 13) ≤ ((9 / 20 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 12 + (11 / 20 : ℝ) * x 13) := by
    have hd : ((1 : ℝ) * x 2 + (-1 : ℝ) * x 13) ≤ 0 := by linarith only [box2.1, box2.2, box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step1 : ((9 / 20 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 12 + (11 / 20 : ℝ) * x 13) ≤ ((711 / 2000 : ℝ) + (-79 / 100 : ℝ) * x 12 + (11 / 20 : ℝ) * x 13) := by
    have hd : 0 ≤ ((9 / 20 : ℝ) + (-1 : ℝ) * x 12) := by linarith only [box12.1, box12.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step2 : ((711 / 2000 : ℝ) + (-79 / 100 : ℝ) * x 12 + (11 / 20 : ℝ) * x 13) ≤ ((26307 / 100000 : ℝ) + (11 / 20 : ℝ) * x 13) := by
    have hd : ((-79 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step3 : ((26307 / 100000 : ℝ) + (11 / 20 : ℝ) * x 13) ≤ ((81307 / 100000 : ℝ)) := by
    have hd : 0 ≤ ((11 / 20 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound CPF in case 1. -/
theorem upper1_CPF {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 4) ≤ (11 / 20 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 4) = ((-1 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 3 * x 9 + (1 : ℝ) * x 8) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 3 * x 9 + (1 : ℝ) * x 8) ≤ ((-9 / 20 : ℝ) + (-1 : ℝ) * x 3 * x 9 + (1 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) := by
    have hd : ((-1 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step1 : ((-9 / 20 : ℝ) + (-1 : ℝ) * x 3 * x 9 + (1 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) ≤ ((-9 / 20 : ℝ) + (1 : ℝ) * x 8) := by
    have hd : ((-1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.1) (neg_nonneg.mpr hd)]
  have step2 : ((-9 / 20 : ℝ) + (1 : ℝ) * x 8) ≤ ((11 / 20 : ℝ)) := by
    have hd : 0 ≤ ((1 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step3 : ((11 / 20 : ℝ)) ≤ ((11 / 20 : ℝ)) := by
    have hd : 0 ≤ (0 : ℝ) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound CPH in case 1. -/
theorem upper1_CPH {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 1) ≤ (11237 / 20000 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 1) = ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 8 + (1 : ℝ) * x 1 * x 9) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 8 + (1 : ℝ) * x 1 * x 9) ≤ ((-79 / 100 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (79 / 100 : ℝ) * x 8) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 1 + (1 : ℝ) * x 8) := by linarith only [box1.1, box1.2, box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.2) hd]
  have step1 : ((-79 / 100 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (79 / 100 : ℝ) * x 8) ≤ ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) := by
    have hd : ((-79 / 100 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step2 : ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) ≤ ((869 / 2000 : ℝ) + (9 / 20 : ℝ) * x 9) := by
    have hd : 0 ≤ ((79 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step3 : ((869 / 2000 : ℝ) + (9 / 20 : ℝ) * x 9) ≤ ((11237 / 20000 : ℝ)) := by
    have hd : 0 ≤ ((9 / 20 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound CPR in case 1. -/
theorem upper1_CPR {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 9) ≤ (644239 / 1000000 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 9) = ((1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 1 * x 13 + (1 : ℝ) * x 8 * x 13 + (-1 : ℝ) * x 9 * x 12) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 1 * x 13 + (1 : ℝ) * x 8 * x 13 + (-1 : ℝ) * x 9 * x 12) ≤ ((1 : ℝ) * x 8 * x 13 + (9 / 20 : ℝ) * x 9 + (-1 : ℝ) * x 9 * x 12 + (-9 / 20 : ℝ) * x 13) := by
    have hd : ((1 : ℝ) * x 9 + (-1 : ℝ) * x 13) ≤ 0 := by linarith only [box9.1, box9.2, box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step1 : ((1 : ℝ) * x 8 * x 13 + (9 / 20 : ℝ) * x 9 + (-1 : ℝ) * x 9 * x 12 + (-9 / 20 : ℝ) * x 13) ≤ ((9 / 20 : ℝ) * x 9 + (-1 : ℝ) * x 9 * x 12 + (11 / 20 : ℝ) * x 13) := by
    have hd : 0 ≤ ((1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step2 : ((9 / 20 : ℝ) * x 9 + (-1 : ℝ) * x 9 * x 12 + (11 / 20 : ℝ) * x 13) ≤ ((2547 / 20000 : ℝ) + (-283 / 1000 : ℝ) * x 12 + (11 / 20 : ℝ) * x 13) := by
    have hd : 0 ≤ ((9 / 20 : ℝ) + (-1 : ℝ) * x 12) := by linarith only [box12.1, box12.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.2) hd]
  have step3 : ((2547 / 20000 : ℝ) + (-283 / 1000 : ℝ) * x 12 + (11 / 20 : ℝ) * x 13) ≤ ((94239 / 1000000 : ℝ) + (11 / 20 : ℝ) * x 13) := by
    have hd : ((-283 / 1000 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step4 : ((94239 / 1000000 : ℝ) + (11 / 20 : ℝ) * x 13) ≤ ((644239 / 1000000 : ℝ)) := by
    have hd : 0 ≤ ((11 / 20 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3.trans (step4))))

/-- Area bound CPZ in case 1. -/
theorem upper1_CPZ {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 6) ≤ (593089 / 1000000 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box6 : (117 / 1000 : ℝ) ≤ x 6 ∧ x 6 ≤ (907 / 1000 : ℝ) := by have h := hx 6; norm_num [low, high] at h ⊢; exact h
  have box7 : (83 / 500 : ℝ) ≤ x 7 ∧ x 7 ≤ (907 / 1000 : ℝ) := by have h := hx 7; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 7) (physicalPoint x 6) = ((-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 6 * x 9 + (1 : ℝ) * x 7 * x 8) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 1 * x 9 + (-1 : ℝ) * x 6 * x 9 + (1 : ℝ) * x 7 * x 8) ≤ ((-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 1 * x 9 + (1 : ℝ) * x 7 * x 8 + (-117 / 1000 : ℝ) * x 9) := by
    have hd : ((-1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box6.1) (neg_nonneg.mpr hd)]
  have step1 : ((-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 1 * x 9 + (1 : ℝ) * x 7 * x 8 + (-117 / 1000 : ℝ) * x 9) ≤ ((-907 / 1000 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (907 / 1000 : ℝ) * x 8 + (-117 / 1000 : ℝ) * x 9) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 1 + (1 : ℝ) * x 8) := by linarith only [box1.1, box1.2, box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box7.2) hd]
  have step2 : ((-907 / 1000 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (907 / 1000 : ℝ) * x 8 + (-117 / 1000 : ℝ) * x 9) ≤ ((-8163 / 20000 : ℝ) + (907 / 1000 : ℝ) * x 8 + (333 / 1000 : ℝ) * x 9) := by
    have hd : ((-907 / 1000 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step3 : ((-8163 / 20000 : ℝ) + (907 / 1000 : ℝ) * x 8 + (333 / 1000 : ℝ) * x 9) ≤ ((9977 / 20000 : ℝ) + (333 / 1000 : ℝ) * x 9) := by
    have hd : 0 ≤ ((907 / 1000 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step4 : ((9977 / 20000 : ℝ) + (333 / 1000 : ℝ) * x 9) ≤ ((593089 / 1000000 : ℝ)) := by
    have hd : 0 ≤ ((333 / 1000 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3.trans (step4))))

/-- Area bound CQO in case 1. -/
theorem upper1_CQO {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 2) (physicalPoint x 8) (physicalPoint x 0) ≤ (1631 / 6250 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box11 : (219 / 1000 : ℝ) ≤ x 11 ∧ x 11 ≤ (233 / 500 : ℝ) := by have h := hx 11; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 2) (physicalPoint x 8) (physicalPoint x 0) = ((1 : ℝ) * x 1 * x 11) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 11) ≤ ((14 / 25 : ℝ) * x 11) := by
    have hd : 0 ≤ ((1 : ℝ) * x 11) := by linarith only [box11.1, box11.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) * x 11) ≤ ((1631 / 6250 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box11.2) hd]
  exact step0.trans (step1)

/-- Area bound DFH in case 1. -/
theorem upper1_DFH {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 1) ≤ (29 / 100 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 4) (physicalPoint x 1) = ((1 : ℝ) + (-1 : ℝ) * x 0 + (1 : ℝ) * x 0 * x 3 + (-1 : ℝ) * x 2 * x 3) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) + (-1 : ℝ) * x 0 + (1 : ℝ) * x 0 * x 3 + (-1 : ℝ) * x 2 * x 3) ≤ ((29 / 100 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (71 / 100 : ℝ) * x 3) := by
    have hd : ((-1 : ℝ) + (1 : ℝ) * x 3) ≤ 0 := by linarith only [box3.1, box3.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.1) (neg_nonneg.mpr hd)]
  have step1 : ((29 / 100 : ℝ) + (-1 : ℝ) * x 2 * x 3 + (71 / 100 : ℝ) * x 3) ≤ ((29 / 100 : ℝ)) := by
    have hd : ((-1 : ℝ) * x 3) ≤ 0 := by linarith only [box3.1, box3.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.1) (neg_nonneg.mpr hd)]
  have step2 : ((29 / 100 : ℝ)) ≤ ((29 / 100 : ℝ)) := by
    have hd : 0 ≤ (0 : ℝ) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound DYC in case 1. -/
theorem upper1_DYC {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 3) (physicalPoint x 5) (physicalPoint x 2) ≤ (62453 / 100000 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box4 : (117 / 1000 : ℝ) ≤ x 4 ∧ x 4 ≤ (443 / 1000 : ℝ) := by have h := hx 4; norm_num [low, high] at h ⊢; exact h
  have box5 : (83 / 500 : ℝ) ≤ x 5 ∧ x 5 ≤ (78 / 125 : ℝ) := by have h := hx 5; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 5) (physicalPoint x 2) = ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 5 + (-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 5) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 5 + (-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 5) ≤ ((14 / 25 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 4 + (11 / 25 : ℝ) * x 5) := by
    have hd : 0 ≤ ((1 : ℝ) * x 2 + (-1 : ℝ) * x 5) := by linarith only [box2.1, box2.2, box5.1, box5.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 4 + (11 / 25 : ℝ) * x 5) ≤ ((553 / 1250 : ℝ) + (-79 / 100 : ℝ) * x 4 + (11 / 25 : ℝ) * x 5) := by
    have hd : 0 ≤ ((14 / 25 : ℝ) + (-1 : ℝ) * x 4) := by linarith only [box4.1, box4.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step2 : ((553 / 1250 : ℝ) + (-79 / 100 : ℝ) * x 4 + (11 / 25 : ℝ) * x 5) ≤ ((34997 / 100000 : ℝ) + (11 / 25 : ℝ) * x 5) := by
    have hd : ((-79 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box4.1) (neg_nonneg.mpr hd)]
  have step3 : ((34997 / 100000 : ℝ) + (11 / 25 : ℝ) * x 5) ≤ ((62453 / 100000 : ℝ)) := by
    have hd : 0 ≤ ((11 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box5.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound DZC in case 1. -/
theorem upper1_DZC {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 3) (physicalPoint x 6) (physicalPoint x 2) ≤ (2381 / 3125 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box6 : (117 / 1000 : ℝ) ≤ x 6 ∧ x 6 ≤ (907 / 1000 : ℝ) := by have h := hx 6; norm_num [low, high] at h ⊢; exact h
  have box7 : (83 / 500 : ℝ) ≤ x 7 ∧ x 7 ≤ (907 / 1000 : ℝ) := by have h := hx 7; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 3) (physicalPoint x 6) (physicalPoint x 2) = ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 7 + (-1 : ℝ) * x 2 * x 6 + (1 : ℝ) * x 7) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 7 + (-1 : ℝ) * x 2 * x 6 + (1 : ℝ) * x 7) ≤ ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 7 + (-117 / 1000 : ℝ) * x 2 + (1 : ℝ) * x 7) := by
    have hd : ((-1 : ℝ) * x 2) ≤ 0 := by linarith only [box2.1, box2.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box6.1) (neg_nonneg.mpr hd)]
  have step1 : ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 7 + (-117 / 1000 : ℝ) * x 2 + (1 : ℝ) * x 7) ≤ ((-9243 / 100000 : ℝ) + (79 / 100 : ℝ) * x 1 + (-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 7) := by
    have hd : 0 ≤ ((-117 / 1000 : ℝ) + (1 : ℝ) * x 1) := by linarith only [box1.1, box1.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step2 : ((-9243 / 100000 : ℝ) + (79 / 100 : ℝ) * x 1 + (-1 : ℝ) * x 1 * x 7 + (1 : ℝ) * x 7) ≤ ((81457 / 100000 : ℝ) + (-117 / 1000 : ℝ) * x 1) := by
    have hd : 0 ≤ ((1 : ℝ) + (-1 : ℝ) * x 1) := by linarith only [box1.1, box1.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box7.2) hd]
  have step3 : ((81457 / 100000 : ℝ) + (-117 / 1000 : ℝ) * x 1) ≤ ((2381 / 3125 : ℝ)) := by
    have hd : ((-117 / 1000 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound HCP in case 1. -/
theorem upper1_HCP {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 1) (physicalPoint x 2) (physicalPoint x 7) ≤ (11237 / 20000 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 1) (physicalPoint x 2) (physicalPoint x 7) = ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 8 + (1 : ℝ) * x 1 * x 9) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 0 * x 1 + (1 : ℝ) * x 0 * x 8 + (1 : ℝ) * x 1 * x 9) ≤ ((-79 / 100 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (79 / 100 : ℝ) * x 8) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 1 + (1 : ℝ) * x 8) := by linarith only [box1.1, box1.2, box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.2) hd]
  have step1 : ((-79 / 100 : ℝ) * x 1 + (1 : ℝ) * x 1 * x 9 + (79 / 100 : ℝ) * x 8) ≤ ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) := by
    have hd : ((-79 / 100 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.1) (neg_nonneg.mpr hd)]
  have step2 : ((-711 / 2000 : ℝ) + (79 / 100 : ℝ) * x 8 + (9 / 20 : ℝ) * x 9) ≤ ((869 / 2000 : ℝ) + (9 / 20 : ℝ) * x 9) := by
    have hd : 0 ≤ ((79 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step3 : ((869 / 2000 : ℝ) + (9 / 20 : ℝ) * x 9) ≤ ((11237 / 20000 : ℝ)) := by
    have hd : 0 ≤ ((9 / 20 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

/-- Area bound OCD in case 1. -/
theorem upper1_OCD {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 0) (physicalPoint x 2) (physicalPoint x 3) ≤ (553 / 1250 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 0) (physicalPoint x 2) (physicalPoint x 3) = ((1 : ℝ) * x 1 * x 2) := by simp [physicalPoint, sarea]
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 2) ≤ ((14 / 25 : ℝ) * x 2) := by
    have hd : 0 ≤ ((1 : ℝ) * x 2) := by linarith only [box2.1, box2.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) * x 2) ≤ ((553 / 1250 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  exact step0.trans (step1)

/-- Area bound OCR in case 1. -/
theorem upper1_OCR {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 0) (physicalPoint x 2) (physicalPoint x 9) ≤ (14 / 25 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 0) (physicalPoint x 2) (physicalPoint x 9) = ((1 : ℝ) * x 1 * x 13) := by simp [physicalPoint, sarea]
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 13) ≤ ((14 / 25 : ℝ) * x 13) := by
    have hd : 0 ≤ ((1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) * x 13) ≤ ((14 / 25 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1)

/-- Area bound PDY in case 1. -/
theorem upper1_PDY {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 7) (physicalPoint x 3) (physicalPoint x 5) ≤ (34437 / 62500 : ℝ) := by
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box4 : (117 / 1000 : ℝ) ≤ x 4 ∧ x 4 ≤ (443 / 1000 : ℝ) := by have h := hx 4; norm_num [low, high] at h ⊢; exact h
  have box5 : (83 / 500 : ℝ) ≤ x 5 ∧ x 5 ≤ (78 / 125 : ℝ) := by have h := hx 5; norm_num [low, high] at h ⊢; exact h
  have box8 : (947 / 1000 : ℝ) ≤ x 8 ∧ x 8 ≤ (1 : ℝ) := by have h := hx 8; norm_num [low, high] at h ⊢; exact h
  have box9 : (83 / 500 : ℝ) ≤ x 9 ∧ x 9 ≤ (283 / 1000 : ℝ) := by have h := hx 9; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 7) (physicalPoint x 3) (physicalPoint x 5) = ((-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 2 * x 8 + (1 : ℝ) * x 4 * x 9 + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (-1 : ℝ) * x 9) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 2 * x 8 + (1 : ℝ) * x 4 * x 9 + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (-1 : ℝ) * x 9) ≤ ((-79 / 100 : ℝ) * x 4 + (1 : ℝ) * x 4 * x 9 + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (79 / 100 : ℝ) * x 8 + (-1 : ℝ) * x 9) := by
    have hd : 0 ≤ ((-1 : ℝ) * x 4 + (1 : ℝ) * x 8) := by linarith only [box4.1, box4.2, box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step1 : ((-79 / 100 : ℝ) * x 4 + (1 : ℝ) * x 4 * x 9 + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (79 / 100 : ℝ) * x 8 + (-1 : ℝ) * x 9) ≤ ((-9243 / 100000 : ℝ) + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (79 / 100 : ℝ) * x 8 + (-883 / 1000 : ℝ) * x 9) := by
    have hd : ((-79 / 100 : ℝ) + (1 : ℝ) * x 9) ≤ 0 := by linarith only [box9.1, box9.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box4.1) (neg_nonneg.mpr hd)]
  have step2 : ((-9243 / 100000 : ℝ) + (1 : ℝ) * x 5 + (-1 : ℝ) * x 5 * x 8 + (79 / 100 : ℝ) * x 8 + (-883 / 1000 : ℝ) * x 9) ≤ ((53157 / 100000 : ℝ) + (83 / 500 : ℝ) * x 8 + (-883 / 1000 : ℝ) * x 9) := by
    have hd : 0 ≤ ((1 : ℝ) + (-1 : ℝ) * x 8) := by linarith only [box8.1, box8.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box5.2) hd]
  have step3 : ((53157 / 100000 : ℝ) + (83 / 500 : ℝ) * x 8 + (-883 / 1000 : ℝ) * x 9) ≤ ((69757 / 100000 : ℝ) + (-883 / 1000 : ℝ) * x 9) := by
    have hd : 0 ≤ ((83 / 500 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box8.2) hd]
  have step4 : ((69757 / 100000 : ℝ) + (-883 / 1000 : ℝ) * x 9) ≤ ((34437 / 62500 : ℝ)) := by
    have hd : ((-883 / 1000 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box9.1) (neg_nonneg.mpr hd)]
  exact step0.trans (step1.trans (step2.trans (step3.trans (step4))))

/-- Area bound QHO in case 1. -/
theorem upper1_QHO {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 8) (physicalPoint x 1) (physicalPoint x 0) ≤ (7031 / 10000 : ℝ) := by
  have box0 : (71 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ (79 / 100 : ℝ) := by have h := hx 0; norm_num [low, high] at h ⊢; exact h
  have box10 : (711 / 1000 : ℝ) ≤ x 10 ∧ x 10 ≤ (89 / 100 : ℝ) := by have h := hx 10; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 8) (physicalPoint x 1) (physicalPoint x 0) = ((1 : ℝ) * x 0 * x 10) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 0 * x 10) ≤ ((79 / 100 : ℝ) * x 10) := by
    have hd : 0 ≤ ((1 : ℝ) * x 10) := by linarith only [box10.1, box10.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box0.2) hd]
  have step1 : ((79 / 100 : ℝ) * x 10) ≤ ((7031 / 10000 : ℝ)) := by
    have hd : 0 ≤ ((79 / 100 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box10.2) hd]
  exact step0.trans (step1)

/-- Area bound ROF in case 1. -/
theorem upper1_ROF {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 9) (physicalPoint x 0) (physicalPoint x 4) ≤ (443 / 1000 : ℝ) := by
  have box3 : (9 / 20 : ℝ) ≤ x 3 ∧ x 3 ≤ (14 / 25 : ℝ) := by have h := hx 3; norm_num [low, high] at h ⊢; exact h
  have box12 : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ (6 / 25 : ℝ) := by have h := hx 12; norm_num [low, high] at h ⊢; exact h
  have box13 : (943 / 1000 : ℝ) ≤ x 13 ∧ x 13 ≤ (1 : ℝ) := by have h := hx 13; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 9) (physicalPoint x 0) (physicalPoint x 4) = ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 3 * x 13 + (-1 : ℝ) * x 12) ≤ ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) := by
    have hd : 0 ≤ ((1 : ℝ) * x 13) := by linarith only [box13.1, box13.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box3.2) hd]
  have step1 : ((-1 : ℝ) * x 12 + (14 / 25 : ℝ) * x 13) ≤ ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) := by
    have hd : ((-1 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box12.1) (neg_nonneg.mpr hd)]
  have step2 : ((-117 / 1000 : ℝ) + (14 / 25 : ℝ) * x 13) ≤ ((443 / 1000 : ℝ)) := by
    have hd : 0 ≤ ((14 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box13.2) hd]
  exact step0.trans (step1.trans (step2))

/-- Area bound YCD in case 1. -/
theorem upper1_YCD {x : ℕ → ℝ} (hx : Box true x) :
    sarea (physicalPoint x 5) (physicalPoint x 2) (physicalPoint x 3) ≤ (62453 / 100000 : ℝ) := by
  have box1 : (9 / 20 : ℝ) ≤ x 1 ∧ x 1 ≤ (14 / 25 : ℝ) := by have h := hx 1; norm_num [low, high] at h ⊢; exact h
  have box2 : (71 / 100 : ℝ) ≤ x 2 ∧ x 2 ≤ (79 / 100 : ℝ) := by have h := hx 2; norm_num [low, high] at h ⊢; exact h
  have box4 : (117 / 1000 : ℝ) ≤ x 4 ∧ x 4 ≤ (443 / 1000 : ℝ) := by have h := hx 4; norm_num [low, high] at h ⊢; exact h
  have box5 : (83 / 500 : ℝ) ≤ x 5 ∧ x 5 ≤ (78 / 125 : ℝ) := by have h := hx 5; norm_num [low, high] at h ⊢; exact h
  have eq : sarea (physicalPoint x 5) (physicalPoint x 2) (physicalPoint x 3) = ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 5 + (-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 5) := by simp [physicalPoint, sarea]; ring
  rw [eq]
  have step0 : ((1 : ℝ) * x 1 * x 2 + (-1 : ℝ) * x 1 * x 5 + (-1 : ℝ) * x 2 * x 4 + (1 : ℝ) * x 5) ≤ ((14 / 25 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 4 + (11 / 25 : ℝ) * x 5) := by
    have hd : 0 ≤ ((1 : ℝ) * x 2 + (-1 : ℝ) * x 5) := by linarith only [box2.1, box2.2, box5.1, box5.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box1.2) hd]
  have step1 : ((14 / 25 : ℝ) * x 2 + (-1 : ℝ) * x 2 * x 4 + (11 / 25 : ℝ) * x 5) ≤ ((553 / 1250 : ℝ) + (-79 / 100 : ℝ) * x 4 + (11 / 25 : ℝ) * x 5) := by
    have hd : 0 ≤ ((14 / 25 : ℝ) + (-1 : ℝ) * x 4) := by linarith only [box4.1, box4.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr box2.2) hd]
  have step2 : ((553 / 1250 : ℝ) + (-79 / 100 : ℝ) * x 4 + (11 / 25 : ℝ) * x 5) ≤ ((34997 / 100000 : ℝ) + (11 / 25 : ℝ) * x 5) := by
    have hd : ((-79 / 100 : ℝ)) ≤ 0 := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box4.1) (neg_nonneg.mpr hd)]
  have step3 : ((34997 / 100000 : ℝ) + (11 / 25 : ℝ) * x 5) ≤ ((62453 / 100000 : ℝ)) := by
    have hd : 0 ≤ ((11 / 25 : ℝ)) := by norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr box5.2) hd]
  exact step0.trans (step1.trans (step2.trans (step3)))

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
