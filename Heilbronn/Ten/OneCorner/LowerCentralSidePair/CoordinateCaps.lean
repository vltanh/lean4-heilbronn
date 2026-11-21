module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Bounds
public import Heilbronn.Ten.IntervalCertificate
public import Heilbronn.Ten.SignTrace

/-! Determinant interval caps calculated from the rational coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open IntervalCertificate SignTrace Cover

local notation "PEval" => IntervalCertificate.Polynomial.eval

abbrev Monomial := ℚ × List ℕ

def monomial (coefficient : ℚ) (x y : Monomial) : Monomial :=
  (coefficient*x.1*y.1,x.2++y.2)

def xAxis : ℕ → Monomial
  | 0 | 1 => (0,[])
  | 2 => (1,[1])
  | 3 => (1,[])
  | 4 => (1,[3])
  | 5 => (1,[4])
  | 6 => (1,[6])
  | 7 => (1,[8])
  | 8 => (1,[10])
  | 9 => (1,[12])
  | _ => (0,[])

def yAxis : ℕ → Monomial
  | 0 | 2 => (0,[])
  | 1 => (1,[0])
  | 3 => (1,[2])
  | 4 => (1,[])
  | 5 => (1,[5])
  | 6 => (1,[7])
  | 7 => (1,[9])
  | 8 => (1,[11])
  | 9 => (1,[13])
  | _ => (0,[])

def signedPoly (t : Bracket) (sg : Bool) : Polynomial :=
  let (a,b,c) := t
  let s : ℚ := if sg then 1 else -1
  [monomial s (xAxis a) (yAxis b),monomial s (xAxis b) (yAxis c),
   monomial s (xAxis c) (yAxis a),monomial (-s) (xAxis a) (yAxis c),
   monomial (-s) (xAxis b) (yAxis a),monomial (-s) (xAxis c) (yAxis b)]

private theorem monomial_eval (x : ℕ → ℝ) (c : ℚ) (a b : Monomial) :
    PEval [monomial c a b] x =
      (c : ℝ) * PEval [a] x * PEval [b] x := by
  simp [IntervalCertificate.Polynomial.eval,monomial]
  ring

private theorem xAxis_eval (x : ℕ → ℝ) (i : ℕ) :
    PEval [xAxis i] x = (physicalPoint x i).1 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [IntervalCertificate.Polynomial.eval,xAxis,physicalPoint]

private theorem yAxis_eval (x : ℕ → ℝ) (i : ℕ) :
    PEval [yAxis i] x = (physicalPoint x i).2 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [IntervalCertificate.Polynomial.eval,yAxis,physicalPoint]

private theorem poly_eval_cons (x : ℕ → ℝ) (t u : Monomial) (ps : Polynomial) :
    PEval (t::u::ps) x = PEval [t] x+PEval (u::ps) x := by
  simp [IntervalCertificate.Polynomial.eval]

theorem signedPoly_eval (x : ℕ → ℝ) (t : Bracket) (sg : Bool) :
    (signedPoly t sg).eval x = sgArea sg (t.eval (physicalPoint x)) := by
  rcases t with ⟨a,b,c⟩
  cases sg <;>
    simp only [signedPoly,poly_eval_cons,monomial_eval,xAxis_eval,yAxis_eval,
      sgArea,Bracket.eval,sarea,Bool.false_eq_true,ite_false,ite_true,Rat.cast_neg,Rat.cast_one] <;> ring

def cornerCapOK (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  let p := signedPoly t sg
  p.multiaffine && (endpoints (fun i => (bounds i).1) (fun i => (bounds i).2) p.support).all
    (fun w => decide (p.cornerValue w ≤ cap))

theorem Core.corner_cap {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {t : Bracket} {sg : Bool} {cap : ℚ} (hc : cornerCapOK t sg cap = true) :
    sgArea sg (t.eval (physicalPoint (coordinates h c d f Y Z P Q R))) ≤ (cap : ℝ) := by
  simp only [cornerCapOK,Bool.and_eq_true] at hc
  obtain ⟨hp,hc⟩ := hc
  rw [← signedPoly_eval]
  exact (signedPoly t sg).le_of_corners hp _ _ _ _ (fun i _ => S.base_box i) hc

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
