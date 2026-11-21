module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Factors

/-! Rational boxes and affine factors for the two height orders of the 3/5 line. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open Cert Cert.Expr

abbrev σ : ℚ := Metric.σ
abbrev eta : ℚ := Metric.eta
abbrev ell : ℚ := Metric.ell

def offsetMin : ℚ := 31/251
def offsetMax : ℚ := 31657/55000
def spanMax : ℚ := 753/1000
def overlap : ℚ := 21/250

structure Chart where
  start : Fin 8
  projected : Bool
  occupant : Option Bool
  refineGap : Bool
  useUpperO : Bool
  useUpperP : Bool

def Chart.tight (C : Chart) : Bool := C.occupant.isSome

def projectedLow : ℕ → ℚ
  | 0 | 1 | 3 | 6 => offsetMin
  | 2 | 4 | 5 | 7 => 1-offsetMax
  | _ => 0

def projectedHigh : ℕ → ℚ
  | 0 | 1 | 3 | 6 => offsetMax
  | 2 | 4 | 5 | 7 => 1-offsetMin
  | _ => 1

def Chart.initialLow (C : Chart) (i : ℕ) : ℚ :=
  let L := TopThreeFive.low C.tight
  if C.projected then
    if i < 8 then max (L i) (projectedLow i)
    else if i=8 then max (L 8) (max (L 7) (projectedLow 7)+σ)
    else max (L i) offsetMin
  else L i

def Chart.initialHigh (C : Chart) (i : ℕ) : ℚ :=
  let H := TopThreeFive.high C.tight
  if C.projected then
    if i < 8 then min (H i) (projectedHigh i)
    else if (i=9 ∨ i=11) ∨ (i=10 ∧ C.useUpperO) ∨ (i=12 ∧ C.useUpperP) then
      min (H i) (1-offsetMin) else H i
  else
    if i=6 then min (H i) (3/5)
    else if i=3 then TopThreeFive.high false i
    else H i

def Chart.xMin (C : Chart) : ℚ :=
  if C.projected then max (TopThreeFive.lowX C.tight) offsetMin else TopThreeFive.lowX C.tight

structure Gap where
  before : ℕ
  after : ℕ
  distance : ℚ

def Chart.gap (C : Chart) : Option Gap :=
  match C.start.val with
  | 0 => some ⟨11,9,2*C.xMin⟩
  | 1 => some ⟨11,9,2*ell⟩
  | 2 => some ⟨12,10,2*eta⟩
  | 4 => some ⟨9,11,2*ell⟩
  | 5 => some ⟨9,11,2*C.xMin⟩
  | 7 => some ⟨10,12,2*eta⟩
  | _ => none

def Chart.low (C : Chart) (i : ℕ) : ℚ :=
  if i < 13 then
    if C.refineGap then
      match C.gap with
      | some d => if i=d.after then max (C.initialLow i) (C.initialLow d.before+d.distance)
                  else C.initialLow i
      | none => C.initialLow i
    else C.initialLow i
  else 0

def Chart.high (C : Chart) (i : ℕ) : ℚ :=
  if i < 13 then
    if C.refineGap then
      match C.gap with
      | some d => if i=d.before then min (C.initialHigh i) (C.initialHigh d.after-d.distance)
                  else C.initialHigh i
      | none => C.initialHigh i
    else C.initialHigh i
  else 1

def Chart.intervalOK (C : Chart) : Bool :=
  (List.range 13).all fun i => decide (C.low i < C.high i)

def Chart.Box (C : Chart) (z : ℕ → ℝ) : Prop :=
  ∀ i, (C.low i : ℝ) ≤ z i ∧ z i ≤ (C.high i : ℝ)

theorem Chart.low_lt_high (C : Chart) (h : C.intervalOK = true) (i : ℕ) : C.low i < C.high i := by
  by_cases hi : i < 13
  · exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  · simp [Chart.low,Chart.high,hi]

def Chart.coord (C : Chart) (i : ℕ) : Expr := k (C.low i)+k (C.high i-C.low i)*v i

noncomputable def Chart.unitCoordinates (C : Chart) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(C.low i : ℝ))/((C.high i : ℝ)-(C.low i : ℝ))

theorem Chart.unit_mem {C : Chart} {z : ℕ → ℝ} (hc : C.intervalOK = true) (hz : C.Box z) (i : ℕ) :
    0 ≤ C.unitCoordinates z i ∧ C.unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (C.high i : ℝ)-(C.low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast C.low_lt_high hc i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

theorem Chart.eval_coord {C : Chart} (hc : C.intervalOK = true) (z : ℕ → ℝ) (i : ℕ) :
    (C.coord i).eval (C.unitCoordinates z) = z i := by
  have hd : (C.high i : ℝ)-(C.low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (C.low_lt_high hc i)))
  simp only [Chart.coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,Chart.unitCoordinates]
  field_simp
  ring

def Chart.fixedAffines (C : Chart) : List Expr :=
  let x := C.coord
  if C.projected then [
    x 7-x 0-k (σ/offsetMax),k spanMax-x 7+x 0,
    x 4-x 3-k (σ/offsetMax),k spanMax-x 4+x 3,
    x 2-x 1-k (σ/offsetMax),k spanMax-x 2+x 1,
    x 5-x 1-k overlap,x 2-x 5,x 5-x 6-k (σ/offsetMax),
    x 7-x 3-k overlap,x 4-x 0-k overlap,x 8-x 7-k σ]
  else [
    x 7-x 0-k σ,k (697/790)-x 7+x 0,
    x 4-x 3-k σ,k (697/790)-x 4+x 3,
    x 2-x 1-k (117/1000),k (79/100)-x 2+x 1,
    x 5-x 1,x 2-x 5,x 5-x 6,x 7-x 3,x 4-x 0,x 8-x 7-k σ,x 4-x 7]

def Chart.gapAffines (C : Chart) : List Expr :=
  (C.gap.toList.map fun d => C.coord d.after-C.coord d.before-k d.distance) ++
    (C.occupant.toList.map fun isO => C.coord 6-C.coord (if isO then 9 else 11)-k (2*C.xMin))

def Chart.heightAffines (C : Chart) : List Expr :=
  if C.projected then [C.coord 7-C.coord 4,C.coord 2-C.coord 6-k overlap] else []

def Chart.otherAffines (C : Chart) : List Expr := C.fixedAffines ++ C.gapAffines ++ C.heightAffines

def Chart.affineCount (C : Chart) : ℕ := 26+C.otherAffines.length

def Chart.affine (C : Chart) (i : ℕ) : Expr :=
  if i < 26 then
    if i % 2 = 0 then C.coord (i/2)-k (C.low (i/2)) else k (C.high (i/2))-C.coord (i/2)
  else C.otherAffines.getD (i-26) 0

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
