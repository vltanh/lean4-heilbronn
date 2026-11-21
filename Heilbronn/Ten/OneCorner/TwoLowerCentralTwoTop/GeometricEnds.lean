module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! A forced area cost and the three incompatible signs of a Plücker relation. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace IntervalCertificate
open Pentagon (triangleCost areaTriangleOK)
open TwoLowerSideTop (coordinates physicalPoint)

def areaConflict (b : Box) (tb : List SFact) (t : Bracket) (sg : Bool)
    (inside : List ℕ) (cap : ℚ) : Bool :=
  cornerCapOK b t sg cap && areaTriangleOK tb t sg inside &&
    decide (cap < triangleCost inside.length)

def pluckerConflict (tb : List SFact) (p : Plucker) : Bool :=
  let same (s : Bool) := p.first.read tb == some s &&
    p.second.read tb == some s && p.third.read tb == some s
  same false || same true

theorem pluckerConflict_false {V : ℕ → Point} {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {p : Plucker} (hc : pluckerConflict tb p = true) : False := by
  simp only [pluckerConflict,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  have eq := p.relation V
  rcases hc with ⟨⟨h₁,h₂⟩,h₃⟩ | ⟨⟨h₁,h₂⟩,h₃⟩
  · have hc₁ := Product.read_sound ht h₁
    have hc₂ := Product.read_sound ht h₂
    have hc₃ := Product.read_sound ht h₃
    change p.first.eval V < 0 at hc₁
    change p.second.eval V < 0 at hc₂
    change p.third.eval V < 0 at hc₃
    linarith only [eq,hc₁,hc₂,hc₃]
  · have hc₁ := Product.read_sound ht h₁
    have hc₂ := Product.read_sound ht h₂
    have hc₃ := Product.read_sound ht h₃
    change 0 < p.first.eval V at hc₁
    change 0 < p.second.eval V at hc₂
    change 0 < p.third.eval V at hc₃
    linarith only [eq,hc₁,hc₂,hc₃]

theorem Core.area_conflict_false {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
    (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {t : Bracket} {sg : Bool} {inside : List ℕ} {cap : ℚ}
    (hc : areaConflict (boundsList m) tb t sg inside cap = true) : False := by
  simp only [areaConflict,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ub := S.corner_cap hc.1.1
  have lb := S.domain.triangle_checked ht hc.1.2
  exact not_lt_of_ge (lb.trans ub) (by exact_mod_cast hc.2)

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
