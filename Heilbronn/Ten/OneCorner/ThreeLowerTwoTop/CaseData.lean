module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Tables
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.Pentagon.LineRoots

/-! The four roots, their binary splits, and the printed sign steps. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cover SignTrace

def topRoots : Fin 4 → Fin 9 := ![1,4,6,8]

def rootTrees : Fin 4 → Cover.Tree Split := ![
  .node ⟨(0,5,8), by decide⟩ [.node ⟨(0,5,9), by decide⟩ [.closed 0, .closed 1], .node ⟨(0,6,8), by decide⟩ [.node ⟨(0,6,9), by decide⟩ [.node ⟨(5,7,8), by decide⟩ [.closed 2, .node ⟨(5,7,9), by decide⟩ [.closed 3, .closed 4]], .closed 5], .closed 6]],
  .node ⟨(0,5,8), by decide⟩ [.closed 7, .node ⟨(0,5,9), by decide⟩ [.closed 8, .closed 9]],
  .closed 10,
  .closed 11]

def pathFacts : ℕ → Option (List SFact)
  | 0 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) false])
  | 1 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true])
  | 2 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (5,7,8) false])
  | 3 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) false])
  | 4 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) true])
  | 5 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true])
  | 6 => some (rootSigns (topRoots 0) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) true])
  | 7 => some (rootSigns (topRoots 1) ++ [Bracket.fact (0,5,8) false])
  | 8 => some (rootSigns (topRoots 1) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false])
  | 9 => some (rootSigns (topRoots 1) ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) true])
  | 10 => some (rootSigns (topRoots 2) ++ [])
  | 11 => some (rootSigns (topRoots 3) ++ [])
  | _ => none

def trace : ℕ → List Derivation
  | 0 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 1 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 2 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 3 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(2,7,9),4,7,true⟩]
  | 4 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩]
  | 5 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨6,(0,2,9),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,9),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .mesh (0,2,9,5,7,6) false,
    .via ⟨5,(2,7,9),4,7,true⟩]
  | 6 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨6,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨6,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .mesh (0,2,9,5,7,6) false,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 7 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩]
  | 8 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩]
  | 9 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 10 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 11 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | _ => []

def geometricClosure : ℕ → Option GeometricClosure
  | 0 => some (.clustered (0,1,8) 9 (0,1,9) (5,6))
  | 9 => some (.clustered (0,2,8) 9 (0,2,9) (5,7))
  | _ => none

def polynomialFactors : ℕ → Option (List TopFactor)
  | 1 => some factorsR2mp
  | 2 => some factorsR2pmmm
  | 3 => some factorsR2pmmpm
  | 4 => some factorsR2pmmpp
  | 5 => some factorsR2pmp
  | 6 => some factorsR2pp
  | 7 => some factorsR5m
  | 8 => some factorsR5pm
  | 10 => some factorsR7
  | 11 => some factorsR9
  | _ => none

theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List TopFactor}
    (hfs : polynomialFactors leaf = some fs)
    (hf : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  match leaf with
  | 1 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2mp_false hz hf
  | 2 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2pmmm_false hz hf
  | 3 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2pmmpm_false hz hf
  | 4 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2pmmpp_false hz hf
  | 5 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2pmp_false hz hf
  | 6 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR2pp_false hz hf
  | 7 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR5m_false hz hf
  | 8 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR5pm_false hz hf
  | 10 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR7_false hz hf
  | 11 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowR9_false hz hf
  | 0 | 9 | _ + 12 => simp [polynomialFactors] at hfs

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
