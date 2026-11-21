module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.SignGeometry

/-! Every factor in the two projected sign tables is nonnegative in its height order. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open Cover SignTrace Cert.Expr
open SameUpperCap (capHull)
open OneCorner.Pentagon (labelsOK_sound hasSign_sound)
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint u)
local notation "s" => (93/1000 : ℝ)

private theorem eval_point (ge : Bool) (z : ℕ → ℝ) (i : ℕ) :
    ((point ge i).1.eval (unitCoordinates ge z),(point ge i).2.eval (unitCoordinates ge z)) =
      TopThreeFive.realPoint z i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point,TopThreeFive.realPoint]

@[simp] theorem eval_tri (ge : Bool) (z : ℕ → ℝ) (t : Bracket) :
    (tri ge t).eval (unitCoordinates ge z) = t.eval (TopThreeFive.realPoint z) := by
  unfold Bracket.eval
  rw [← eval_point ge z t.1,← eval_point ge z t.2.1,← eval_point ge z t.2.2]
  simp [tri,esarea,sarea]

private theorem affine_nonneg {ge : Bool} (S : Setting a h b c d e f G O P)
    (F : CornerLine.Placement a h b e f G O P) (hx : O.1 ≤ b) (hb : Box ge u)
    (hh₀ : ge=false → h≤e) (hh₁ : ge=true → e≤h)
    (i : Fin 50) (hi : 42 ≤ i.val → ge=true) :
    0 ≤ (affine ge i.val).eval (unitCoordinates ge u) := by
  by_cases ht : i.val < 26
  · unfold affine
    dsimp only
    rw [ite_eq_left ht]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).2)
  obtain ⟨hX,hY⟩ := coordinate_gaps S F
  have hcommon (j : Fin 31) (hj : j ≠ 30) :
      0 ≤ (Metric.affineExpr j.val).eval (Metric.unitCoordinates (Metric.physical a h b c d e f G)) :=
    Metric.affine_nonneg S j (fun he => (hj he).elim)
  have hO (he : ge=true) := (S.projection_of_height (hh₁ he)).overlap_rational
  have hS (he : ge=true) := projected_spans S (hh₁ he)
  rcases i with ⟨i,hiw⟩
  change ¬ i < 26 at ht
  interval_cases i
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 18 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 19 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 20 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 21 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 22 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 23 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 24 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 25 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 26 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 27 (by decide)
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 28 (by decide)
  · norm_num [affine,TopThreeFive.coordinates,σ,Metric.σ]; linarith only [hX]
  · norm_num [affine,TopThreeFive.coordinates,σ,Metric.σ]; linarith only [hY]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [hx]
  · simpa [affine,Metric.affineExpr,Metric.physical,TopThreeFive.coordinates] using hcommon 29 (by decide)
  · cases ge <;> norm_num [affine,TopThreeFive.coordinates,Metric.physical] at *
    · linarith only [hh₀]
    · linarith only [hh₁]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hO (hi (by change 42 ≤ 42; decide))).1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hO (hi (by change 42 ≤ 43; decide))).2.1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hO (hi (by change 42 ≤ 44; decide))).2.2.1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hO (hi (by change 42 ≤ 45; decide))).2.2.2]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hS (hi (by change 42 ≤ 46; decide))).1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hS (hi (by change 42 ≤ 47; decide))).2.1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hS (hi (by change 42 ≤ 48; decide))).2.2.1]
  · norm_num [affine,TopThreeFive.coordinates,Metric.physical]; linarith only [(hS (hi (by change 42 ≤ 49; decide))).2.2.2]

theorem factor_nonneg {ge : Bool} (S : Setting a h b c d e f G O P)
    (F : CornerLine.Placement a h b e f G O P) (hx : O.1 ≤ b) (hb : Box ge u)
    (hh₀ : ge=false → h≤e) (hh₁ : ge=true → e≤h)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {v : Factor} (hv : v.valid ge tb = true) :
    0 ≤ (v.expr ge).eval (unitCoordinates ge u) := by
  cases v with
  | affine i =>
    apply affine_nonneg S F hx hb hh₀ hh₁ i
    intro hne
    simpa [Factor.valid,Nat.not_lt.mpr hne] using hv
  | triangle t sg =>
    rcases t with ⟨i,j,k⟩
    simp only [Factor.valid,Bool.and_eq_true] at hv
    obtain ⟨hB,hN⟩ := labelsOK_sound hv.1
    have h₁ : i < 10 := hB i (by simp)
    have h₂ : j < 10 := hB j (by simp)
    have h₃ : k < 10 := hB k (by simp)
    have hn : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [List.nodup_cons, and_assoc] using hN
    have hs : OrientHolds sg (sarea (W i) (W j) (W k)) := hasSign_sound ht hv.2
    have hArea := TopThreeFive.actual_area S h₁ h₂ h₃ hn.1 hn.2.2 hn.2.1 hs
    cases sg <;> norm_num [Factor.expr,TopThreeFive.signed,Bracket.eval,sgArea,σ,Metric.σ] at hArea ⊢ <;>
      linarith only [hArea]
  | spreadAE =>
    have h := (CornerLine.strong_spreads S F).2
    norm_num [Factor.expr,TopThreeFive.coordinates,Metric.physical,σ,Metric.σ]
    linarith only [h]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns
