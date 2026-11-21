module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportBox
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportQuadCost

/-! The metric and scalar factors used by the fixed support-cell tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Cert Cert.Expr SupportLimits

local notation "σ" => ((93 : ℝ) / 1000)
local notation "s" => ((93 : ℚ) / 1000)

def Cell.rationalOmega : Cell → ℚ
  | .middle => 542/1000
  | _ => (933/125)*s

def Cell.rationalHgc : Cell → ℚ
  | .upper => 3*s
  | _ => s

def Cell.rationalBhg : Cell → ℚ
  | .lower => 3*s
  | _ => s

def Cell.rationalBhc : Cell → ℚ
  | .upper => s
  | _ => 3*s

theorem Cell.castOmega (c : Cell) : (c.rationalOmega : ℝ) = c.omegaFloor := by
  cases c <;> norm_num [Cell.rationalOmega,Cell.omegaFloor]

theorem Cell.castHgc (c : Cell) : (c.rationalHgc : ℝ) = c.hgcCost*σ := by
  cases c <;> norm_num [Cell.rationalHgc,Cell.hgcCost]

theorem Cell.castBhg (c : Cell) : (c.rationalBhg : ℝ) = c.bhgCost*σ := by
  cases c <;> norm_num [Cell.rationalBhg,Cell.bhgCost]

theorem Cell.castBhc (c : Cell) : (c.rationalBhc : ℝ) = c.bhcCost*σ := by
  cases c <;> norm_num [Cell.rationalBhc,Cell.bhcCost]

def SupportBox.area (cell : Cell) (ec : ECCut) (t : Bracket) : Expr :=
  esarea (point cell ec t.1) (point cell ec t.2.1) (point cell ec t.2.2)

theorem SupportBox.area_eval (cell : Cell) (ec : ECCut) (F : Frame) (t : Bracket) :
    (area cell ec t).eval (z cell ec F) = t.eval F.cloud := by
  rw [area, eval_esarea]
  change sarea (ptEval (z cell ec F) (point cell ec) t.1) (ptEval (z cell ec F) (point cell ec) t.2.1)
    (ptEval (z cell ec F) (point cell ec) t.2.2) = t.eval F.cloud
  simp only [point_eval,Bracket.eval]

def SupportBox.affine (cell : Cell) (ec : ECCut) (i : ℕ) : Expr :=
  let c := supportCoord cell ec
  if h : i < 28 then
    let j : Fin 14 := ⟨i / 2,by omega⟩
    if i % 2 = 0 then c j - k (bounds cell ec j).1 else k (bounds cell ec j).2 - c j
  else if i = 28 then c 9 - c 7 - k (2*s)
  else if i = 29 then c 9 - c 11 - k (2*s)
  else if i = 30 then c 4 - c 2 - k cell.rationalHgc
  else if i = 31 then c 5 - c 3 - k cell.rationalBhg
  else if i = 32 then c 4 - (c 0 + k cell.rationalOmega +
    k (cell.rationalBhg / cell.rationalOmega)*(1-c 0-k cell.rationalOmega))
  else if i = 33 then c 5 - c 3 - k (bounds cell ec 5).1
  else c 2 - c 0 - k cell.rationalBhc

inductive SupportFactor
  | affine (i : ℕ)
  | triangle (vertices : Bracket) (positive : Bool) (inside : InteriorLabels)
  | quad (vertices : Quad) (inside : InteriorLabels)
  | quadFour (vertices : Quad) (inside : Fin 4 → ℕ)
  | ear (outer inner : Bracket) (i : Fin 3)
  | connector (outer inner : Bracket)
  | center (outer inner : Bracket)
  | contactHeight
  | rightHeight
  | rightWidth

def SupportFactor.expression (cell : Cell) (ec : ECCut) : SupportFactor → Expr :=
  let area := SupportBox.area cell ec
  let c := supportCoord cell ec
  fun f => match f with
  | .affine i => SupportBox.affine cell ec i
  | .triangle t sg xs => (if sg then area t else 0 - area t) - k xs.triangleCost
  | .quad (a,b,c,d) xs => area (a,b,c) + area (a,c,d) - k xs.quadCost
  | .quadFour (a,b,c,d) _ => area (a,b,c) + area (a,c,d) - k ((4427/500+3)*s)
  | .ear outer inner i => area outer - area (earBracket outer inner i) - k ((3927/500)*s)
  | .connector outer inner =>
    let (a,b,c) := connectors outer inner
    area a+area b+area c-k ((2427/500)*s)
  | .center _ inner => k ((8/5)*s)-area (middleFace inner)
  | .contactHeight => k (1-cell.rationalHgc/cell.rationalOmega)*(1-c 0-k cell.rationalOmega) -
    (1-c 0)*c 3
  | .rightHeight => ((if cell == .upper then 1-c 2 else c 2-c 0)*(1-c 13))-k (2*s)
  | .rightWidth => ((if cell == .lower then c 5 else 1-c 5)*(c 12-c 0))-k (2*s)

def SupportFactor.ready (tb : List SFact) : SupportFactor → Bool
  | .affine i => i ≤ 34
  | .triangle t sg xs => triangleMetricReady tb t sg xs
  | .quad t xs => quadMetricReady tb t xs
  | .quadFour t xs => quadFourReady tb t xs
  | .ear outer inner _ | .connector outer inner | .center outer inner => meshBudgetReady tb outer inner
  | .contactHeight | .rightHeight | .rightWidth => true

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem support_affine_sound (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F)
    (i : ℕ) (hi : i ≤ 34) : 0 ≤ (SupportBox.affine cell ec i).eval (SupportBox.z cell ec F) := by
  by_cases h : i < 28
  · by_cases even : i % 2 = 0
    · simp only [SupportBox.affine, dite_eq_left h, ite_eq_left even, eval_minus, eval_k,supportCoord_eval]
      exact sub_nonneg.mpr (SupportBox.sound H ec he _).1
    · simp only [SupportBox.affine, dite_eq_left h, ite_eq_right even, eval_minus, eval_k,supportCoord_eval]
      exact sub_nonneg.mpr (SupportBox.sound H ec he _).2
  · have c : i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SupportBox.affine,supportCoord_eval,supportRaw,Cell.castHgc,Cell.castBhg,
        Cell.castBhc,Cell.castOmega]
    · linarith only [(central_bounds F).y_minus_x]
    · linarith only [(central_bounds F).y_minus_z]
    · linarith only [(contact_gaps H).1]
    · have g := (contact_gaps H).2.1
      have h : F.H.1-F.b ≤ 1 := by linarith only [F.bottom_pos,(show F.H.1 ≤ 1 from (F.right_mem 0).2.1)]
      have p := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (support_xy N).2.le)
      linarith only [g,p]
    · have h := upper_contact_lower H
      rw [show cell.bhgCost*σ*(1-F.b-cell.omegaFloor)/cell.omegaFloor =
        (cell.bhgCost*σ/cell.omegaFloor)*(1-F.b-cell.omegaFloor) by ring] at h
      linarith only [h]
    · have a := (SupportBox.outward cell ec (support_cut_bounds H ec he).key 5).1
      change (SupportBox.bounds cell ec 5).1 ≤ (cell.limits ec).dMin at a
      linarith only [a,(actual_limits H ec he).dk]
    · linarith only [(contact_gaps H).2.2.1]

theorem supportFactor_sound (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (h : AllHold (SFact.Holds F.cloud) tb) (f : SupportFactor)
    (hf : f.ready tb = true) :
    0 ≤ (f.expression cell ec).eval (SupportBox.z cell ec F) := by
  cases f with
  | affine i => exact support_affine_sound H ec he i (decide_eq_true_eq.mp hf)
  | triangle t sg xs =>
    have cost := triangleMetricReady_sound F h hf
    cases sg <;> simp only [SupportFactor.expression, eval_minus, eval_zero, eval_k, SupportBox.area_eval,
      Bool.false_eq_true, ite_false, ite_true, sgArea, zero_sub] at cost ⊢ <;> linarith only [cost]
  | quad t xs =>
    rcases t with ⟨a,b,c,d⟩
    have cost := quadMetricReady_sound F h hf
    simp only [SupportFactor.expression,eval_plus,eval_minus,eval_k,SupportBox.area_eval,Bracket.eval]
    linarith only [cost]
  | quadFour t xs =>
    rcases t with ⟨a,b,c,d⟩
    have cost := quadFourReady_sound F h hf
    simp only [SupportFactor.expression,eval_plus,eval_minus,eval_k,SupportBox.area_eval,Bracket.eval]
    linarith only [cost]
  | ear outer inner i =>
    have m := meshBudgetReady_sound F h hf
    simp only [SupportFactor.expression, eval_minus, eval_k, SupportBox.area_eval, Bracket.eval]
    fin_cases i
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.1) (F.cloud outer.2.1) (F.cloud inner.2.2) - _
      linarith only [m.earAB]
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.2.1) (F.cloud outer.2.2) (F.cloud inner.1) - _
      linarith only [m.earBC]
    · change 0 ≤ sarea _ _ _ - sarea (F.cloud outer.2.2) (F.cloud outer.1) (F.cloud inner.2.1) - _
      linarith only [m.earCA]
  | connector outer inner =>
    have m := meshBudgetReady_sound F h hf
    simp only [SupportFactor.expression,connectors,eval_plus,eval_minus,eval_k,SupportBox.area_eval,Bracket.eval]
    linarith only [m.connectors]
  | center outer inner =>
    have m := meshBudgetReady_sound F h hf
    simp only [SupportFactor.expression,middleFace,eval_minus,eval_k,SupportBox.area_eval,Bracket.eval]
    linarith only [m.center]
  | contactHeight =>
    simp only [SupportFactor.expression,eval_times,eval_minus,eval_k,eval_one,supportCoord_eval,
      Rat.cast_sub,Rat.cast_one,Rat.cast_div,Cell.castHgc,Cell.castOmega]
    exact sub_nonneg.mpr (contact_height_bound H)
  | rightHeight =>
    cases cell <;> norm_num [SupportFactor.expression,supportCoord_eval,supportRaw,BEq.beq]
    · linarith only [middle_height_budget H (by decide)]
    · linarith only [middle_height_budget H (by decide)]
    · linarith only [upper_height_budget H]
  | rightWidth =>
    cases cell <;> norm_num [SupportFactor.expression,supportCoord_eval,supportRaw,BEq.beq]
    · linarith only [lower_width_budget H]
    · linarith only [outer_width_budget H (by decide)]
    · linarith only [outer_width_budget H (by decide)]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
