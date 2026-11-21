module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.InitialBox
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcBaseSigns

/-! Directed OP clearances and sound interval refinements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open Cover SignTrace
open EightBoundary (lineWord)
open SameUpperCap (capHull)
open TopThreeFive (coordinates realPoint highH lowX)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

private theorem arc_area (S : Setting a h b c d e f G O P) {start : Fin 8}
    (hw : ∀ i, lineWord V O P i = arcWord start 2 i) (i : Fin 8) :
    s ≤ sgArea (arcWord start 2 i) (sarea (V i) O P) := by
  have hi : i.val < 8 := i.isLt
  have h := Bracket.fact_sound (i.val,8,9) (arcWord start 2 i) (arc_line_hold S hw i)
  change OrientHolds (arcWord start 2 i) (sarea (W i.val) O P) at h
  have hm := TopThreeFive.actual_area S (by omega : i.val < 10) (by decide) (by decide)
    (by omega : i.val ≠ 8) (by decide) (by omega : i.val ≠ 9) h
  change s ≤ sgArea (arcWord start 2 i) (sarea (W i.val) O P) at hm
  simpa only [TopThreeFive.realPoint_hull] using hm

private theorem arc_difference (S : Setting a h b c d e f G O P) {start : Fin 8}
    (hw : ∀ i, lineWord V O P i = arcWord start 2 i) {i j : Fin 8}
    (hi : arcWord start 2 i = false) (hj : arcWord start 2 j = true) :
    2*s ≤ sarea (V j) O P-sarea (V i) O P := by
  have hr := arc_area S hw i
  have hs := arc_area S hw j
  rw [hi] at hr
  rw [hj] at hs
  change s ≤ -sarea (V i) O P at hr
  change s ≤ sarea (V j) O P at hs
  linarith only [hr,hs]

private theorem gap_of_span_bound {p t d : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (hpt : p ≤ t) (hm : 2*s ≤ p*d) :
    2*s/t ≤ d := by
  have hd := pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le hm) hp
  apply (div_le_iff₀ ht).mpr
  rw [mul_comm d t]
  exact hm.trans (mul_le_mul_of_nonneg_right hpt hd.le)

theorem left_gap (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (horder : if C.projected then e ≤ h else h ≤ e) {d₀ : ℝ}
    (hm : 2*s ≤ (h-a)*d₀) : 2*(C.xMin : ℝ) ≤ d₀ := by
  have hp := sub_nonneg.mpr S.anchors.1.2.1.le
  have hd := pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le hm) hp
  have hH : h ≤ (highH C.tight : ℝ) := by
    have hB := base_box S C ho
    cases hT : C.tight <;> simpa [hT,TopThreeFive.high,coordinates,Metric.physical,Metric.high,highH] using (hB 7).2
  have hg := TopThreeFive.scaled_gap S hH hd.le hm
  cases hh : C.projected
  · simpa [Chart.xMin,hh] using hg
  · have he : e ≤ h := by simpa [hh] using horder
    have hspan := (ProjectedSigns.projected_spans S he).1.le
    have h := gap_of_span_bound hp (by norm_num : (0 : ℝ) < 753/1000) hspan hm
    have hq : 2*(offsetMin : ℝ) ≤ d₀ := by norm_num [offsetMin] at h ⊢; exact h
    simp only [Chart.xMin,hh,ite_true,Rat.cast_max]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact max_le hg hq

private theorem right_gap (S : Setting a h b c d e f G O P) {t : ℝ}
    (hm : 2*s ≤ (e-d)*t) : 2*(ell : ℝ) ≤ t := by
  obtain ⟨⟨_,_,_,_,_,_,_,hde,he,_,_⟩,_,_⟩ := S.anchors
  have hd : (eta : ℝ) ≤ d := (Metric.box S 3).1
  have hspan : e-d ≤ 697/790 := by norm_num [Metric.eta] at hd; linarith only [hd,he]
  have h := gap_of_span_bound (sub_nonneg.mpr hde.le) (by norm_num) hspan hm
  norm_num [Metric.ell] at h ⊢
  exact h

private theorem bottom_gap (S : Setting a h b c d e f G O P) {t : ℝ}
    (hm : 2*s ≤ (c-b)*t) : 2*(eta : ℝ) ≤ t := by
  have hb := Metric.affine_nonneg S 23 (fun he => (by decide : (23 : Fin 31) ≠ 30) he |>.elim)
  have hspan : c-b ≤ 79/100 := by
    norm_num [Metric.affineExpr,Metric.physical] at hb
    linarith only [hb]
  have h := gap_of_span_bound (sub_nonneg.mpr S.anchors.1.2.2.2.2.1.le) (by norm_num) hspan hm
  norm_num [Metric.eta] at h ⊢
  exact h

theorem gap_bound (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (horder : if C.projected then e ≤ h else h ≤ e)
    (hw : ∀ i, lineWord V O P i = arcWord C.start 2 i) {g : Gap} (hg : C.gap = some g) :
    (g.distance : ℝ) ≤ z g.after-z g.before := by
  rcases C with ⟨start,pr,oc,re,y,v⟩
  fin_cases start
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 0) hw (i := 7) (j := 0) (by decide) (by decide)
    have hm : 2*s ≤ (h-a)*(O.1-P.1) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using left_gap S _ ho horder hm
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 1) hw (i := 4) (j := 3) (by decide) (by decide)
    have hm : 2*s ≤ (e-d)*(O.1-P.1) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using right_gap S hm
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 2) hw (i := 1) (j := 2) (by decide) (by decide)
    have hm : 2*s ≤ (c-b)*(O.2-P.2) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using bottom_gap S hm
  · simp [Chart.gap] at hg
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 4) hw (i := 3) (j := 4) (by decide) (by decide)
    have hm : 2*s ≤ (e-d)*(P.1-O.1) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using right_gap S hm
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 5) hw (i := 0) (j := 7) (by decide) (by decide)
    have hm : 2*s ≤ (h-a)*(P.1-O.1) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using left_gap S _ ho horder hm
  · simp [Chart.gap] at hg
  · simp only [Chart.gap,Option.some.injEq] at hg
    subst g
    have hdiff := arc_difference S (start := 7) hw (i := 2) (j := 1) (by decide) (by decide)
    have hm : 2*s ≤ (c-b)*(P.2-O.2) := by
      simp [capHull,sarea] at hdiff
      linarith only [hdiff]
    simpa [coordinates] using bottom_gap S hm

theorem box (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (horder : if C.projected then e ≤ h else h ≤ e)
    (hw : ∀ i, lineWord V O P i = arcWord C.start 2 i) : C.Box z := by
  intro i
  by_cases hi : i < 13
  · have hB := initial_box S C ho horder
    have hb := hB i hi
    cases hR : C.refineGap
    · simpa [Chart.low,Chart.high,hi,hR] using hb
    cases hg : C.gap with
    | none => simpa [Chart.low,Chart.high,hi,hR,hg] using hb
    | some g =>
      have gap := gap_bound S C ho horder hw hg
      have hval : g.before < 13 ∧ g.after < 13 := by
        rcases C with ⟨start,pr,oc,re,y,v⟩
        fin_cases start <;> simp [Chart.gap] at hg
        all_goals subst g; norm_num
      unfold Chart.low Chart.high
      simp only [hi,hR,hg,ite_true]
      constructor
      · by_cases he : i=g.after
        · subst i
          rw [ite_eq_left rfl,Rat.cast_max,max_le_iff]
          refine ⟨hb.1,?_⟩
          push_cast
          linarith only [gap,(hB g.before hval.1).1]
        · rw [ite_eq_right he]
          exact hb.1
      · by_cases he : i=g.before
        · subst i
          rw [ite_eq_left rfl,Rat.cast_min,le_min_iff]
          refine ⟨hb.2,?_⟩
          push_cast
          linarith only [gap,(hB g.after hval.2).2]
        · rw [ite_eq_right he]
          exact hb.2
  · have hmem : z i = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ i)
      simp [Nat.add_comm 13,coordinates,Metric.physical]
    simp [Chart.low,Chart.high,hi,hmem]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
