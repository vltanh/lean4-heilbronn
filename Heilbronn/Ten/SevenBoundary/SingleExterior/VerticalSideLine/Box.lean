module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcBaseSigns
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Setting
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box

/-! Coordinate ranges and directed-area inequalities for the AH/DE line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open EightBoundary (lineWord)
open SameUpperCap (capHull)
open Cert Cert.Expr Cover SignTrace
open TopThreeFive (coordinates realPoint highH lowX)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

structure DirectedGaps (a h d e : ℝ) (O P : Point) : Prop where
  left : 2*s ≤ (h-a)*(P.1-O.1)
  right : 2*s ≤ (e-d)*(P.1-O.1)
  lower : 2*s ≤ (e-a)*(P.1-O.1)-(P.2-O.2)
  upper : 2*s ≤ (h-d)*(P.1-O.1)+(P.2-O.2)

theorem directed_gaps (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 4 3 i) : DirectedGaps a h d e O P := by
  have p (i : Fin 8) (hi : arcWord 4 3 i = true) : OrientHolds true (sarea (W i.val) O P) := by
    change 0 < sarea (W i.val) O P
    rw [TopThreeFive.realPoint_hull,← sarea_cycle (V i) O P]
    exact arc_line_positive hw hi
  have n (i : Fin 8) (hi : arcWord 4 3 i = false) : OrientHolds false (sarea (W i.val) O P) := by
    change sarea (W i.val) O P < 0
    rw [TopThreeFive.realPoint_hull,← sarea_cycle (V i) O P]
    exact arc_line_negative S hw hi
  have hA := TopThreeFive.actual_area S (i := 0) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n 0 (by decide))
  have hD := TopThreeFive.actual_area S (i := 3) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n 3 (by decide))
  have hE := TopThreeFive.actual_area S (i := 4) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (p 4 (by decide))
  have hH := TopThreeFive.actual_area S (i := 7) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (p 7 (by decide))
  change s ≤ -sarea (0,a) O P at hA
  change s ≤ -sarea (1,d) O P at hD
  change s ≤ sarea (1,e) O P at hE
  change s ≤ sarea (0,h) O P at hH
  unfold sarea at hA hD hE hH
  exact ⟨by linarith only [hA,hH],by linarith only [hD,hE],
    by linarith only [hA,hE],by linarith only [hD,hH]⟩

private theorem gap_nonneg (S : Setting a h b c d e f G O P) (H : DirectedGaps a h d e O P) :
    0 ≤ (P.1-O.1) :=
  (pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le H.left)
    (sub_nonneg.mpr S.anchors.1.2.1.le)).le

theorem box {tight : Bool} (S : Setting a h b c d e f G O P)
    (H : DirectedGaps a h d e O P) (hB : TopThreeFive.Box tight z) : Box tight z := by
  have hH : h ≤ (highH tight : ℝ) := by cases tight <;> exact (hB 7).2
  have hgap := TopThreeFive.scaled_gap S hH (gap_nonneg S H) H.left
  have hg := (LongCaps.exterior_abscissa_lt S).le
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact hB 0
  · exact hB 1
  · exact hB 2
  · exact hB 3
  · exact hB 4
  · exact hB 5
  · exact ⟨(hB 6).1,by simpa [high,coordinates,Metric.physical] using hg⟩
  · exact hB 7
  · exact hB 8
  · refine ⟨(hB 9).1,?_⟩
    have hp : P.1 ≤ 1-(ell : ℝ) := by simpa [TopThreeFive.high,coordinates] using (hB 11).2
    change O.1 ≤ ((1-ell-2*lowX tight : ℚ) : ℝ)
    push_cast
    linarith only [hgap,hp]
  · exact hB 10
  · refine ⟨?_,(hB 11).2⟩
    have ho : (lowX tight : ℝ) ≤ O.1 := (hB 9).1
    change ((3*lowX tight : ℚ) : ℝ) ≤ P.1
    push_cast
    linarith only [hgap,ho]
  · exact hB 12
  · cases tight <;> simp [low,high,TopThreeFive.low,TopThreeFive.high,coordinates,Metric.low,Metric.high,Metric.physical]

private theorem right_gap (S : Setting a h b c d e f G O P) (H : DirectedGaps a h d e O P) :
    2*(ell : ℝ) ≤ (P.1-O.1) := by
  have hspan : e-d ≤ 697/790 := by
    have hd : (eta : ℝ) ≤ d := (Metric.box S 3).1
    norm_num [Metric.eta] at hd
    exact (show e-d ≤ 697/790 by linarith only [hd,S.anchors.1.2.2.2.2.2.2.2.2.1])
  have hu := H.right.trans (mul_le_mul_of_nonneg_right hspan (gap_nonneg S H))
  norm_num [Metric.ell]
  linarith only [hu]

theorem affine_nonneg {tight : Bool} (S : Setting a h b c d e f G O P)
    (H : DirectedGaps a h d e O P) (hB : TopThreeFive.Box tight z) (hb : Box tight z)
    (hStrong : tight=true → InTriangle O (0,a) G (0,h))
    (i : ℕ) (hiw : i < if tight then 43 else 42) :
    0 ≤ (affine tight i).eval (unitCoordinates tight z) := by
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
  have hX := gap_nonneg S H
  have hH : h ≤ (highH tight : ℝ) := by cases tight <;> exact (hB 7).2
  have h₃₈ := TopThreeFive.scaled_gap S hH hX H.left
  have h₃₉ := right_gap S H
  have hd : (eta : ℝ) ≤ d := (Metric.box S 3).1
  have ha : (eta : ℝ) ≤ a := (Metric.box S 0).1
  have hea : e-a ≤ 1-(eta : ℝ) := sub_le_sub S.anchors.1.2.2.2.2.2.2.2.2.1.le ha
  have h₄₀ : 2*s ≤ (1-(eta : ℝ))*(P.1-O.1)-(P.2-O.2) := by
    linarith only [H.lower,mul_le_mul_of_nonneg_right hea hX]
  have h₄₁ : 2*s ≤ ((highH tight : ℝ)-(eta : ℝ))*(P.1-O.1)+(P.2-O.2) := by
    linarith only [H.upper,mul_le_mul_of_nonneg_right (sub_le_sub hH hd) hX]
  have hG (he : tight=true) : 2*(lowX tight : ℝ) ≤ G.1-O.1 := by
    have hg := (TopThreeFive.strong_support S (hStrong he)).2.2.2
    have hp := pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le hg)
      (sub_nonneg.mpr S.anchors.1.2.1.le)
    exact TopThreeFive.scaled_gap S hH hp.le hg
  have hi₄₂ : i < 43 := by cases tight <;> simp at hiw <;> omega
  interval_cases i
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 18 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 19 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 20 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 21 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 22 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 23 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 24 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 25 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 26 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 27 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 28 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 29 (by decide)
  · norm_num [affine,coordinates]; linarith only [h₃₈]
  · norm_num [affine,coordinates]; linarith only [h₃₉]
  · cases tight <;> norm_num [affine,coordinates,Metric.physical,σ,Metric.σ] at *
    · linarith only [h₄₀]
    · linarith only [hG]
  · cases tight <;> norm_num [affine,coordinates,Metric.physical,σ,Metric.σ] at *
    · linarith only [h₄₁]
    · linarith only [h₄₀]
  · cases tight
    · simp at hiw
    · norm_num [affine,coordinates,Metric.physical,σ,Metric.σ] at *
      linarith only [h₄₁]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
