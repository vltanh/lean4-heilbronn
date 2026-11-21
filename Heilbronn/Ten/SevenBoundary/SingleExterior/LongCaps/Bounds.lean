module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors

/-! The rational boxes and the two rounds of refinements in the long-cap table. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ eta ell hMin hMax fMin)

abbrev Fmax : ℚ := 1-ell
abbrev t₀ : ℚ := 69/100

/-- Coordinate names follow the ordering of the ported polynomial tables. -/
inductive Coordinate
  | a | b | c | d | e | f | g | h | z
  deriving DecidableEq

def Coordinate.idx : Coordinate → ℕ
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5 | .g => 6 | .h => 7 | .z => 8

def coordinateOf : ℕ → Option Coordinate
  | 0 => some .a | 1 => some .b | 2 => some .c | 3 => some .d | 4 => some .e | 5 => some .f
  | 6 => some .g | 7 => some .h | 8 => some .z | _ => none

structure Bounds where
  lower : Coordinate → ℚ
  upper : Coordinate → ℚ

def initial : Bounds := ⟨Metric.low ∘ Coordinate.idx, Metric.high ∘ Coordinate.idx⟩

def Bounds.raise (B : Bounds) (i : Coordinate) (v : ℚ) : Bounds :=
  { B with lower := Function.update B.lower i (max (B.lower i) v) }

def Bounds.cut (B : Bounds) (i : Coordinate) (v : ℚ) : Bounds :=
  { B with upper := Function.update B.upper i (min (B.upper i) v) }

@[simp] theorem Bounds.lower_raise (B : Bounds) (i : Coordinate) (v : ℚ) :
    (B.raise i v).lower i = max (B.lower i) v := by simp [Bounds.raise]

@[simp] theorem Bounds.upper_cut (B : Bounds) (i : Coordinate) (v : ℚ) :
    (B.cut i v).upper i = min (B.upper i) v := by simp [Bounds.cut]

def tighten (B : Bounds) : Bounds :=
  (((B.raise .c fMin).cut .a (1-4*σ/Fmax)).cut .h (1-σ/Fmax)).cut .d (1-σ/(1-fMin))

inductive Row
  | CDG | CDH | ABE | ABF | DGHlo | DGHhi | CGHlo | CGHhi
  deriving DecidableEq

def Row.triangle : Row → Fin 8 × Fin 8 × Fin 8
  | .CDG => (2,3,6)
  | .CDH => (2,3,7)
  | .ABE => (0,1,4)
  | .ABF => (0,1,5)
  | .DGHlo | .DGHhi => (3,6,7)
  | .CGHlo | .CGHhi => (2,6,7)

def target (B : Bounds) : Row → Bounds
  | .ABE => ((B.raise .b ((t₀-B.upper .a)/(1-B.upper .a))).raise .a (7/25)).raise .e t₀
  | .ABF => (((B.raise .b ((t₀-B.upper .a)/(1-B.upper .a))).raise .a (σ/(Fmax+σ-t₀))).raise .f t₀).raise .c t₀
  | .CGHlo | .CGHhi => ((B.raise .c t₀).raise .z (t₀/Fmax)).raise .g (Fmax-(Fmax-t₀)/B.lower .h)
  | .DGHlo | .DGHhi => ((B.cut .d (1-t₀)).raise .z (t₀+eta)).raise .g ((t₀-1+B.lower .h)/(B.lower .h-eta))
  | .CDG | .CDH => B

def cutHalf (B : Bounds) : Row → Bounds
  | .DGHlo | .CGHlo => B.cut .g (1/2)
  | .DGHhi | .CGHhi => (B.raise .g (1/2)).cut .g (3/5)
  | _ => B

def refineOne (B : Bounds) : Bounds :=
  let x := σ/(B.upper .h-B.lower .a)
  (B.raise .b x).raise .g x

def refineTwo (B : Bounds) : Bounds :=
  (B.raise .h (B.lower .a+σ/B.upper .g)).cut .h (1-σ/(Fmax-B.lower .g))

def refineThree (B : Bounds) : Bounds :=
  (B.cut .g (Fmax-σ/(1-B.lower .h))).raise .f (B.lower .g+σ/(1-B.lower .h))

def refineFour (B : Bounds) : Bounds :=
  let C := B.raise .c (B.lower .f)
  C.raise .e (max (C.lower .h) (max (eta+σ/(1-C.lower .c)) (4*σ/(1-C.lower .b))))

def refineFive (B : Bounds) : Bounds :=
  (B.cut .d (min (B.upper .h) (1-σ/(1-B.lower .f)))).raise .z (B.lower .h+σ/Fmax)

def refineOnce (B : Bounds) : Bounds := refineFive (refineFour (refineThree (refineTwo (refineOne B))))

def Row.bounds : Row → Bounds
  | .CDG | .CDH => initial
  | r => refineOnce (refineOnce (cutHalf (target (tighten initial) r) r))

def lower (r : Row) (i : ℕ) : ℚ := ((coordinateOf i).map r.bounds.lower).getD 0
def upper (r : Row) (i : ℕ) : ℚ := ((coordinateOf i).map r.bounds.upper).getD 1

theorem lower_lt_upper (r : Row) (i : ℕ) : lower r i < upper r i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | (change (0 : ℚ) < 1; norm_num) | cases r <;> decide +kernel

noncomputable def Bounds.Holds (B : Bounds) (u : ℕ → ℝ) : Prop :=
  ∀ i, (B.lower i : ℝ) ≤ u i.idx ∧ u i.idx ≤ (B.upper i : ℝ)

theorem Bounds.raise_holds {B : Bounds} {u : ℕ → ℝ} (h : B.Holds u)
    (i : Coordinate) {v : ℚ} (hv : (v : ℝ) ≤ u i.idx) : (B.raise i v).Holds u := by
  intro j
  by_cases he : j=i
  · subst j
    exact ⟨by simpa using max_le (h i).1 hv,(h i).2⟩
  · simpa [Bounds.raise,Function.update_of_ne he] using h j

theorem Bounds.cut_holds {B : Bounds} {u : ℕ → ℝ} (h : B.Holds u)
    (i : Coordinate) {v : ℚ} (hv : u i.idx ≤ (v : ℝ)) : (B.cut i v).Holds u := by
  intro j
  by_cases he : j=i
  · subst j
    exact ⟨(h i).1,by simpa using le_min (h i).2 hv⟩
  · simpa [Bounds.cut,Function.update_of_ne he] using h j

theorem Bounds.Holds.raise_holds {B : Bounds} {u : ℕ → ℝ} (h : B.Holds u)
    (i : Coordinate) {v : ℚ} (hv : (v : ℝ) ≤ u i.idx) : (B.raise i v).Holds u :=
  Bounds.raise_holds h i hv

theorem Bounds.Holds.cut_holds {B : Bounds} {u : ℕ → ℝ} (h : B.Holds u)
    (i : Coordinate) {v : ℚ} (hv : u i.idx ≤ (v : ℝ)) : (B.cut i v).Holds u :=
  Bounds.cut_holds h i hv

end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
