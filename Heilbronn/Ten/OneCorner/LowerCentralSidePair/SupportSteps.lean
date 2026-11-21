module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations

/-! Scalar use of the three-term support inequality. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover IntervalCertificate

structure SupportStep where
  x : ℕ
  y : ℕ
  z : ℕ
  rate : ℚ

def SupportStep.polynomial (r : SupportStep) : Polynomial :=
  [(1,[r.x,r.y]),(-r.rate,[r.x]),(r.rate,[r.z])]

def SupportStep.endpoint (r : SupportStep) (b : ScalarBox) (e : Endpoint) : Bool :=
  decide (0 < r.rate) &&
    if e.lower then
      if e.index = r.z then decide (e.value ≤ b.1 r.x*(1-b.2 r.y/r.rate) ∧ b.2 r.y ≤ r.rate)
      else if e.index = r.y then decide (0 < b.1 r.x ∧ e.value ≤ r.rate*(1-b.2 r.z/b.1 r.x))
      else false
    else e.index == r.x && decide (b.2 r.y < r.rate ∧ r.rate*b.2 r.z/(r.rate-b.2 r.y) ≤ e.value)

theorem SupportStep.endpoint_sound {r : SupportStep} {b : ScalarBox} {e : Endpoint} {x : ℕ → ℝ}
    (hb : b.Holds x) (hn : ∀ i, 0 ≤ x i) (hp : 0 ≤ r.polynomial.eval x) (hc : r.endpoint b e = true) :
    e.Holds x := by
  simp only [SupportStep.endpoint,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr : 0 < (r.rate : ℝ) := by exact_mod_cast hc.1
  have hp' : (r.rate : ℝ)*(x r.x-x r.z) ≤ x r.x*x r.y := by
    norm_num [SupportStep.polynomial,IntervalCertificate.Polynomial.eval] at hp
    linarith only [hp]
  cases he : e.lower
  · simp only [he,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    simp only [Endpoint.Holds,he,Bool.false_eq_true,ite_false,hc.2.1]
    have ht : (b.2 r.y : ℝ) < (r.rate : ℝ) := by exact_mod_cast hc.2.2.1
    have hu : (r.rate : ℝ)*(b.2 r.z : ℝ)/((r.rate : ℝ)-(b.2 r.y : ℝ)) ≤ (e.value : ℝ) := by
      exact_mod_cast hc.2.2.2
    apply le_trans _ hu
    apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
    nlinarith only [hp',mul_le_mul_of_nonneg_left (hb r.y).2 (hn r.x),
      mul_le_mul_of_nonneg_left (hb r.z).2 hr.le]
  · simp only [he,ite_true] at hc
    simp only [Endpoint.Holds,he,ite_true]
    split_ifs at hc with hz hy
    · rw [hz]
      simp only [decide_eq_true_eq] at hc
      have hy : (b.2 r.y : ℝ) ≤ (r.rate : ℝ) := by exact_mod_cast hc.2.2
      have he : (e.value : ℝ) ≤ (b.1 r.x : ℝ)*(1-(b.2 r.y : ℝ)/(r.rate : ℝ)) := by
        exact_mod_cast hc.2.1
      apply he.trans
      have h₁ := mul_le_mul_of_nonneg_right (hb r.x).1 (sub_nonneg.mpr hy)
      have h₂ := mul_le_mul_of_nonneg_left (hb r.y).2 (hn r.x)
      have h₃ : (b.1 r.x : ℝ)*((r.rate : ℝ)-(b.2 r.y : ℝ)) ≤ (r.rate : ℝ)*x r.z := by
        nlinarith only [h₁,h₂,hp']
      have h₄ : (r.rate : ℝ)*((b.1 r.x : ℝ)*(1-(b.2 r.y : ℝ)/(r.rate : ℝ))) =
          (b.1 r.x : ℝ)*((r.rate : ℝ)-(b.2 r.y : ℝ)) := by field_simp
      rw [← h₄] at h₃
      exact le_of_mul_le_mul_left h₃ hr
    · rw [hy]
      simp only [decide_eq_true_eq] at hc
      have hx : 0 < (b.1 r.x : ℝ) := by exact_mod_cast hc.2.1
      have ho : (e.value : ℝ) ≤ (r.rate : ℝ)*(1-(b.2 r.z : ℝ)/(b.1 r.x : ℝ)) := by
        exact_mod_cast hc.2.2
      apply ho.trans
      have hx' : 0 < x r.x := hx.trans_le (hb r.x).1
      have hcomp : x r.z / x r.x ≤ (b.2 r.z : ℝ)/(b.1 r.x : ℝ) :=
        (div_le_div_of_nonneg_right (hb r.z).2 hx'.le).trans
          (div_le_div_of_nonneg_left ((hn r.z).trans (hb r.z).2) hx (hb r.x).1)
      have hY : (r.rate : ℝ)*(1-x r.z / x r.x) ≤ x r.y := by
        apply le_of_mul_le_mul_left _ hx'
        have heq : x r.x*((r.rate : ℝ)*(1-x r.z/x r.x)) = (r.rate : ℝ)*(x r.x-x r.z) := by
          field_simp
        rw [heq]
        exact hp'
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hcomp 1) hr.le).trans hY
    · simp at hc

def SupportStep.check (r : SupportStep) (rel : Relation) (tb : List SFact) (facts : List Endpoint)
    (e : Endpoint) : Bool :=
  (rel.index tb true == some r.polynomial) && r.endpoint (scalarBox facts) e

theorem Core.support_step {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) tb)
    {r : SupportStep} {rel : Relation} {facts : List Endpoint} {e : Endpoint}
    (hf : ∀ b ∈ facts, b.Holds (areaVars (TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R))))
    (hc : r.check rel tb facts e = true) :
    e.Holds (areaVars (TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) := by
  simp only [SupportStep.check,Bool.and_eq_true,beq_iff_eq] at hc
  exact SupportStep.endpoint_sound (scalarBox_sound S.domain.area_vars hf) (fun i => (S.domain.area_vars i).1)
    (S.index_nonnegative ht hc.1) hc.2

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
