module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Gaps

/-! Geometric validation of all affine factors in the three-vertex arc sums. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open EightBoundary (lineWord)
open Cert Cert.Expr
open SameUpperCap (capHull)
open TopThreeFive (coordinates)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "V" => (capHull a h b c d e f G)

set_option maxHeartbeats 0 in
private theorem fixed_nonneg (S : Setting a h b c d e f G O P) (C : Chart)
    (hOrder : if C.projected then e ≤ h else h ≤ e) (hC : C.intervalOK = true)
    (p : Expr) (hp : p ∈ C.fixedAffines) : 0 ≤ p.eval (C.unitCoordinates z) := by
  have ev := C.eval_coord hC z
  cases hpr : C.projected
  · have hh : h ≤ e := by simpa [hpr] using hOrder
    have hm (i : Fin 31) := Metric.affine_nonneg S i (fun _ => hh)
    simp only [Chart.fixedAffines,hpr,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 18
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 19
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 20
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 21
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 22
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 23
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 24
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 25
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 26
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 27
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 28
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 29
    · simpa [ev,Metric.affineExpr,coordinates,Metric.physical,σ] using hm 30

  · have hh : e ≤ h := by simpa [hpr] using hOrder
    have B := S.projection_of_height hh
    have hL := B.spans (h-a) (by simp [EightBoundary.sideSpans])
    have hR := B.spans (e-d) (by simp [EightBoundary.sideSpans])
    have hB := B.spans (c-b) (by simp [EightBoundary.sideSpans])
    have hT := B.spans (f-G.1) (by simp [EightBoundary.sideSpans])
    obtain ⟨hea,hhd,hfb,hcg⟩ := B.overlap_rational
    have hcf : f ≤ c := S.anchors.1.2.2.2.2.2.2.2.2.2.2
    have hG := exterior_ordinate_gap S
    simp only [Chart.fixedAffines,hpr,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ev,coordinates,Metric.physical,Metric.σ,offsetMax,spanMax,overlap]
    · linarith only [hL.1]
    · linarith only [hL.2]
    · linarith only [hR.1]
    · linarith only [hR.2]
    · linarith only [hB.1]
    · linarith only [hB.2]
    · linarith only [hfb]
    · linarith only [hcf]
    · linarith only [hT.1]
    · linarith only [hhd]
    · linarith only [hea]
    · linarith only [hG]

private theorem height_nonneg (S : Setting a h b c d e f G O P) (C : Chart)
    (hOrder : if C.projected then e ≤ h else h ≤ e) (hC : C.intervalOK = true)
    (p : Expr) (hp : p ∈ C.heightAffines) : 0 ≤ p.eval (C.unitCoordinates z) := by
  have ev := C.eval_coord hC z
  cases hpr : C.projected
  · simp [Chart.heightAffines,hpr] at hp
  · have hh : e ≤ h := by simpa [hpr] using hOrder
    have B := S.projection_of_height hh
    simp only [Chart.heightAffines,hpr,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> norm_num [ev,coordinates,Metric.physical,overlap]
    · linarith only [hh]
    · linarith only [B.overlap_rational.2.2.2]

private theorem gap_nonneg (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (hOrder : if C.projected then e ≤ h else h ≤ e) (hC : C.intervalOK = true)
    (hw : ∀ i, lineWord V O P i = arcWord C.start 2 i)
    (p : Expr) (hp : p ∈ C.gapAffines) : 0 ≤ p.eval (C.unitCoordinates z) := by
  have ev := C.eval_coord hC z
  simp only [Chart.gapAffines,List.mem_append,List.mem_map] at hp
  rcases hp with ⟨g,hg,rfl⟩ | ⟨who,hg,rfl⟩
  · have ht : C.gap = some g := by simpa using hg
    have hs := gap_bound S C ho hOrder hw ht
    norm_num [ev]
    linarith only [hs]
  · have hh : C.occupant = some who := by simpa using hg
    have hInside := ho who hh
    have hleft : 2*s ≤ (h-a)*(G.1-(if who then O else P).1) := by
      cases who
      · exact (TopThreeFive.strong_support (TopThreeFive.swap_interior S) hInside).2.2.2
      · exact (TopThreeFive.strong_support S hInside).2.2.2
    have hGap := left_gap S C ho hOrder hleft
    cases who <;> norm_num [ev,coordinates,Metric.physical] at hGap ⊢ <;> linarith only [hGap]

theorem affine_nonneg (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (hOrder : if C.projected then e ≤ h else h ≤ e) (hC : C.intervalOK = true) (hb : C.Box z)
    (hw : ∀ i, lineWord V O P i = arcWord C.start 2 i) (i : ℕ) (hi : i < C.affineCount) :
    0 ≤ (C.affine i).eval (C.unitCoordinates z) := by
  have ev := C.eval_coord hC z
  by_cases hs : i < 26
  · unfold Chart.affine
    rw [ite_eq_left hs]
    rcases em (i % 2 = 0) with he | he
    · simpa only [ite_eq_left he,eval_minus,eval_k,ev] using sub_nonneg.mpr ((hb (i/2)).1)
    · simpa only [ite_eq_right he,eval_minus,eval_k,ev] using sub_nonneg.mpr ((hb (i/2)).2)
  have he : i-26 < C.otherAffines.length := by
    unfold Chart.affineCount at hi
    omega
  unfold Chart.affine
  rw [ite_eq_right hs,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he]
  simp only [Option.getD_some]
  have hf : C.otherAffines[i-26] ∈ C.otherAffines := List.getElem_mem he
  simp only [Chart.otherAffines,List.mem_append] at hf
  rcases hf with (h | h) | h
  · exact fixed_nonneg S C hOrder hC _ h
  · exact gap_nonneg S C ho hOrder hC hw _ h
  · exact height_nonneg S C hOrder hC _ h

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
