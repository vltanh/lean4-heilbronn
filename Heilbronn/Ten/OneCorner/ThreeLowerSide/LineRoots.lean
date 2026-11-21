module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Setting

/-! The line through the two upper labels may leave all five anchors on one side. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon Cover SignTrace

def emptyRoot : List SFact := [
  orient 0 8 9 false, orient 2 8 9 false, orient 3 8 9 false, orient 4 8 9 false, orient 1 8 9 false]

def mixedRoot (i : Fin 10) : List SFact :=
  Fin.cases emptyRoot rootSigns i

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem root_or_all_negative (S : LowerCore h c d f X Y Z P Q) :
    ∃ i : Fin 10, AllHold (SFact.Holds V) (mixedRoot i) := by
  by_cases ha : 0 < sarea P Q C ∨ 0 < sarea P Q D ∨ 0 < sarea P Q F
  · obtain ⟨i,hi⟩ := S.exists_root ha
    exact ⟨i.succ,hi⟩
  push Not at ha
  have hc₀ : sarea C P Q ≠ 0 := S.nonzero (i := 2) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd₀ : sarea D P Q ≠ 0 := S.nonzero (i := 3) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf₀ : sarea F P Q ≠ 0 := S.nonzero (i := 4) (j := 8) (k := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc : sarea C P Q < 0 := lt_of_le_of_ne (by rw [← sarea_cycle C P Q]; exact ha.1) hc₀
  have hd : sarea D P Q < 0 := lt_of_le_of_ne (by rw [← sarea_cycle D P Q]; exact ha.2.1) hd₀
  have hf : sarea F P Q < 0 := lt_of_le_of_ne (by rw [← sarea_cycle F P Q]; exact ha.2.2) hf₀
  have hh : 0 < h := S.anchors.1.trans_le S.anchors.2.1
  have hcc : 0 < c := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hp₀ : 0 < P.1 := (by norm_num : (0:ℝ) < 93/1000).trans_le (S.free_coords 3).1
  have hp₁ : 0 < P.2 := (by norm_num : (0:ℝ) < 93/1000).trans_le (S.free_coords 3).2.2.1
  have ho : sarea O P Q < 0 := by
    by_contra! hO
    have he : (h*c-h*P.1-c*P.2)*sarea O P Q+h*P.1*sarea C P Q+c*P.2*sarea H P Q = 0 := by
      simp only [sarea]
      ring
    have hbelow : h*c-h*P.1-c*P.2 < 0 := by
      have h := S.upperP
      simp only [sarea] at h
      nlinarith only [h]
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hbelow.le hO
    have h₂ := mul_neg_of_pos_of_neg (mul_pos hh hp₀) hc
    have h₃ := mul_neg_of_pos_of_neg (mul_pos hcc hp₁) S.upper_order
    linarith only [he,h₁,h₂,h₃]
  refine ⟨0,?_⟩
  simp only [mixedRoot,Fin.cases_zero,emptyRoot,AllHold,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  exact ⟨Bracket.fact_intro (0,8,9) false ho,Bracket.fact_intro (2,8,9) false hc,
    Bracket.fact_intro (3,8,9) false hd,Bracket.fact_intro (4,8,9) false hf,
    Bracket.fact_intro (1,8,9) false S.upper_order⟩

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
