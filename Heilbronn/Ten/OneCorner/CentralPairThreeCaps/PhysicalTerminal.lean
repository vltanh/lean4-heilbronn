module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalFactors
public import Heilbronn.Ten.Certificate

/-! Polynomial contradictions on the refined boxes and common coordinate bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr IntervalCertificate
open TwoLowerSideTop (Endpoints coord coord_eval unitCoordinates unit_mem)

inductive Atom
  | coordinate (i : ℕ) (lower : Bool)
  | physical (i : ℕ)

def Atom.expr (ps : List Polynomial) (b : Endpoints) : Atom → Expr
  | .coordinate i true => coord b i-k (b i).1
  | .coordinate i false => k (b i).2-coord b i
  | .physical i => physicalExpr (coord b) (ps.getD i [])

theorem Atom.nonneg (a : Atom) {ps : List Polynomial} {b : Endpoints} {x : ℕ → ℝ}
    (hp : ∀ p ∈ ps, 0 ≤ p.eval x) (hx : TwoLowerSideTop.Box b x)
    (hw : ∀ i, (b i).1 < (b i).2) : 0 ≤ (a.expr ps b).eval (unitCoordinates b x) := by
  cases a with
  | coordinate i lower =>
    cases lower <;> simp only [Atom.expr,eval_minus,eval_k,coord_eval _ _ hw]
    · exact sub_nonneg.mpr (hx i).2
    · exact sub_nonneg.mpr (hx i).1
  | physical i =>
    simp only [Atom.expr,physicalExpr_unit b x _ hw]
    by_cases h : i < ps.length
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] using
        hp ps[i] (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.getD_none]
      exact le_rfl

structure Combination where
  atoms : List Atom
  terms : List (ℤ × List ℕ)

def Combination.exprs (t : Combination) (ps : List Polynomial) (b : Box) : List Expr :=
  t.atoms.map (Atom.expr ps (normalizedEndpoints b))

def Combination.check (t : Combination) (ps : List Polynomial) (b : Box) : Bool :=
  strictBox b && Cert.check (t.exprs ps b) (TableCertificate.scaledWeights (t.exprs ps b) t.terms)

theorem Combination.false_of_check {t : Combination} {ps : List Polynomial} {b : Box}
    {x : ℕ → ℝ} (hb : b.Holds x) (hp : ∀ p ∈ ps, 0 ≤ p.eval x)
    (hc : t.check ps b = true) : False := by
  simp only [Combination.check,Bool.and_eq_true] at hc
  have hw := strictBox_sound hc.1
  have hx := normalizedEndpoints_box hb
  apply TableCertificate.row_false (t.exprs ps b) t.terms hc.2 _ (unit_mem hx hw)
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact a.nonneg hp hx hw

structure CoordinateCertificate where
  target : CoordinateBound
  objectiveWeight : ℤ
  combination : Combination

/-- This is the affine consequence of violating the outward rational endpoint. The
coefficient retained from the printed certificate acts on the unit coordinate. -/
def CoordinateCertificate.objective (t : CoordinateCertificate) (b : Box) : Expr :=
  let u := t.target
  let (lo,hi) := normalizedEndpoints b u.axis
  let cut := k ((u.bound-lo)/(hi-lo))
  if u.lower then cut-v u.axis else v u.axis-cut

def CoordinateCertificate.exprs (t : CoordinateCertificate) (ps : List Polynomial) (b : Box) :
    List Expr :=
  t.combination.exprs ps b ++ [t.objective b]

def CoordinateCertificate.terms (t : CoordinateCertificate) : List (ℤ × List ℕ) :=
  t.combination.terms ++ [(t.objectiveWeight,[t.combination.atoms.length])]

def CoordinateCertificate.check (t : CoordinateCertificate) (ps : List Polynomial) (b : Box) : Bool :=
  strictBox b && Cert.check (t.exprs ps b) (TableCertificate.scaledWeights (t.exprs ps b) t.terms)

theorem CoordinateCertificate.sound {t : CoordinateCertificate} {ps : List Polynomial}
    {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (hp : ∀ p ∈ ps, 0 ≤ p.eval x)
    (hc : t.check ps b = true) : t.target.Holds x := by
  simp only [CoordinateCertificate.check,Bool.and_eq_true] at hc
  have hw := strictBox_sound hc.1
  have hx := normalizedEndpoints_box hb
  let bd := normalizedEndpoints b
  by_contra he
  apply TableCertificate.row_false (t.exprs ps b) t.terms hc.2 (unitCoordinates bd x) (unit_mem hx hw)
  intro e he'
  simp only [CoordinateCertificate.exprs,List.mem_append,List.mem_singleton] at he'
  rcases he' with he' | rfl
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp he'
    exact a.nonneg hp hx hw
  · let u := t.target
    have hw' : (0 : ℝ) ≤ ((bd u.axis).2 : ℝ)-(bd u.axis).1 := by
      apply sub_nonneg.mpr
      exact_mod_cast (hw u.axis).le
    change ¬ u.Holds x at he
    cases hsg : u.lower
    · have hx' : (u.bound : ℝ) ≤ x u.axis := by
        simpa only [CoordinateBound.Holds,hsg,Bool.false_eq_true,ite_false,not_le] using (not_le.mp (by
          simpa only [CoordinateBound.Holds,hsg,Bool.false_eq_true,ite_false] using he :
          ¬ x u.axis ≤ (u.bound : ℝ))).le
      have hh := div_le_div_of_nonneg_right (sub_le_sub_right hx' ((bd u.axis).1 : ℝ)) hw'
      change 0 ≤ (t.objective b).eval (unitCoordinates bd x)
      simp [CoordinateCertificate.objective,← show u = t.target from rfl,hsg,unitCoordinates,Rat.cast_div,Rat.cast_sub,bd]
      exact hh
    · have hx' : x u.axis ≤ (u.bound : ℝ) :=
        (not_le.mp (by simpa only [CoordinateBound.Holds,hsg,ite_true] using he :
          ¬ (u.bound : ℝ) ≤ x u.axis)).le
      have hh := div_le_div_of_nonneg_right (sub_le_sub_right hx' ((bd u.axis).1 : ℝ)) hw'
      change 0 ≤ (t.objective b).eval (unitCoordinates bd x)
      simp [CoordinateCertificate.objective,← show u = t.target from rfl,hsg,unitCoordinates,Rat.cast_div,Rat.cast_sub,bd]
      exact hh

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
