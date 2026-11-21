module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcBaseSigns
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Setting
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box

/-! The ordinate gap forced by the opposite OP signs at B and C. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine

open EightBoundary (lineWord)
open SameUpperCap (capHull)
open Cert Cert.Expr Cover SignTrace

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint z)
local notation "V" => (capHull a h b c d e f G)

theorem ordinate_gap (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 2 3 i) : 2*(eta : ℝ) ≤ O.2-P.2 := by
  have hb : OrientHolds false (sarea (W 1) O P) := by
    change sarea (V 1) O P < 0
    rw [← sarea_cycle (V 1) O P]
    exact arc_line_negative S hw (i := 1) (by decide)
  have hc : OrientHolds true (sarea (W 2) O P) := by
    change 0 < sarea (V 2) O P
    rw [← sarea_cycle (V 2) O P]
    exact arc_line_positive hw (i := 2) (by decide)
  have q₁ := TopThreeFive.actual_area S (i := 1) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb
  have q₂ := TopThreeFive.actual_area S (i := 2) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
  change s ≤ -sarea (b,0) O P at q₁
  change s ≤ sarea (c,0) O P at q₂
  have q : 2*s ≤ (c-b)*(O.2-P.2) := by unfold sarea at q₁ q₂; linarith only [q₁,q₂]
  have hpos : 0 ≤ O.2-P.2 :=
    (pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le q)
      (sub_nonneg.mpr S.anchors.1.2.2.2.2.1.le)).le
  have hc' := Metric.affine_nonneg S 23 (fun h => (by decide : (23 : Fin 31) ≠ 30) h |>.elim)
  have hcb : c-b ≤ 79/100 := by
    norm_num [Metric.affineExpr,Metric.physical] at hc'
    linarith only [hc']
  have hu := q.trans (mul_le_mul_of_nonneg_right hcb hpos)
  norm_num [Metric.eta]
  linarith only [hu]

theorem box (S : Setting a h b c d e f G O P) (gap : 2*(eta : ℝ) ≤ O.2-P.2) : Box z := by
  have hB := TopThreeFive.common_box S
  have hg := (LongCaps.exterior_abscissa_lt S).le
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact hB 0
  · exact hB 1
  · exact hB 2
  · exact hB 3
  · exact hB 4
  · exact hB 5
  · exact ⟨(hB 6).1,by simpa [high,TopThreeFive.coordinates,Metric.physical] using hg⟩
  · exact hB 7
  · exact hB 8
  · exact hB 9
  · refine ⟨?_,(hB 10).2⟩
    change ((3*eta : ℚ) : ℝ) ≤ O.2
    push_cast
    have hp : (eta : ℝ) ≤ P.2 := (hB 12).1
    linarith only [gap,hp]
  · exact hB 11
  · refine ⟨(hB 12).1,?_⟩
    change P.2 ≤ ((1-σ-2*eta : ℚ) : ℝ)
    push_cast
    norm_num [Metric.σ]
    linarith only [gap,(TopThreeFive.interior_ordinates S).1]
  · simp [low,high,TopThreeFive.low,TopThreeFive.high,TopThreeFive.coordinates,Metric.low,Metric.high,Metric.physical]

theorem affine_nonneg (S : Setting a h b c d e f G O P)
    (gap : 2*(eta : ℝ) ≤ O.2-P.2) (hb : Box z) (i : ℕ) (hiw : i < 39) :
    0 ≤ (affine i).eval (unitCoordinates z) := by
  by_cases h₀ : i < 26
  · unfold affine
    dsimp only
    rw [ite_eq_left h₀]
    rcases em (i % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i/2)).2)
  have hcommon (j : Fin 31) (hj : j ≠ 30) : 0 ≤ (Metric.affineExpr j.val).eval
      (Metric.unitCoordinates (Metric.physical a h b c d e f G)) :=
    Metric.affine_nonneg S j (fun e => (hj e).elim)
  change ¬ i < 26 at h₀
  interval_cases i
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 18 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 19 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 20 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 21 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 22 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 23 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 24 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 25 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 26 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 27 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 28 (by decide)
  · simpa [affine,Metric.affineExpr,TopThreeFive.coordinates,Metric.physical,σ] using hcommon 29 (by decide)
  · norm_num [affine,TopThreeFive.coordinates,σ,Metric.σ]; linarith only [gap]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine
