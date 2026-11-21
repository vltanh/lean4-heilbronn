module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Ears
public import Heilbronn.Ten.SixBoundary.ExactHull.Boxes
public import Heilbronn.Ten.IntervalCertificate

/-! The exact coarse coordinate intervals in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open IntervalCertificate

local notation "s" => (93/1000 : ℝ)

def coarseBox : Box :=
  [(843510/7199441,8033/8963),(930/8963,6452372/8129441),(93/250,814/907),
   (3720/8963,907/1000),(1037/10000,907/1000),(3720/8963,1),
   (669548013/6355931000,814/907),(756038013/6452372000,1),
   (669548013/6355931000,907/1000),(756038013/6452372000,907/1000),
   (669548013/6355931000,907/1000),(756038013/6452372000,907/1000),
   (107601/226750,1),(756038013/6452372000,119149/157000)]

def physical (a h b c e f : ℝ) (X : Fin 4 → Point) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e
  | 4 => f
  | 5 => h
  | 6 => (X 0).1
  | 7 => (X 0).2
  | 8 => (X 1).1
  | 9 => (X 1).2
  | 10 => (X 2).1
  | 11 => (X 2).2
  | 12 => (X 3).1
  | 13 => (X 3).2
  | _ => 0

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "u" => physical a h b c e f X

set_option maxHeartbeats 0 in
theorem Setting.coarse_box (S : Setting a h b c e f X) : coarseBox.Holds u := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  let T := S.ear_bounds
  have hfl := T.f_floor.le
  have hfu := T.f_upper
  have heU := T.e_upper
  have heL : 3720/8963 ≤ e := by
    have he' := T.e_floor
    norm_num at he' ⊢
    exact he'
  have hhL := heL.trans heh
  have hcU : c ≤ 814/907 := by
    have hc' := T.c_upper
    norm_num at hc' ⊢
    exact hc'
  have hcL : 4*s ≤ c := by
    have hh0 : h*c ≤ c := by
      have := mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le
      simpa using this
    exact T.lower_box_cost.trans hh0
  have hbA : 1037/10000 ≤ b := T.b_floor.le
  have haA : 1037/10000 ≤ a := T.a_floor.le
  have hΔ : c-b ≤ (814/907 : ℝ)-1037/10000 := by linarith only [hbA,hcU]
  have haL : 843510/7199441 ≤ a := by
    have hu := T.abc.trans (mul_le_mul_of_nonneg_left hΔ ha.le)
    linarith only [hu]
  have hbL : 930/8963 ≤ b := by
    have hhA : h-a ≤ (1:ℝ)-1037/10000 := by linarith only [hh,haA]
    have hu := T.abh.trans (mul_le_mul_of_nonneg_left hhA hb.le)
    linarith only [hu]
  have hspan : 930/8963 ≤ h-a := by
    have hu := T.abh.trans (mul_le_mul_of_nonneg_right T.b_ceiling.le (sub_nonneg.mpr hah.le))
    linarith only [hu]
  have hcB : 930/8963 ≤ c-b := by
    have hu := T.abc.trans (mul_le_mul_of_nonneg_right T.a_ceiling.le (sub_nonneg.mpr hbc.le))
    linarith only [hu]
  have haU : a ≤ 8033/8963 := by linarith only [hspan,hh]
  have hbU : b ≤ 6452372/8129441 := by linarith only [hcB,hcU]
  have hs (i : Fin 4) := (S.free_open i).mem
  have hCoord (i : Fin 4) :
      669548013/6355931000 ≤ (X i).1 ∧ 756038013/6452372000 ≤ (X i).2 := by
    have hx := anchor_free_area_ge S.clearance 1 0 (by decide) (by decide) (by decide) i
    have hy := anchor_free_area_ge S.clearance 2 3 (by decide) (by decide) (by decide) i
    change s ≤ |sarea (0,h) (0,a) (X i)| at hx
    change s ≤ |sarea (b,0) (c,0) (X i)| at hy
    rw [show sarea (0,h) (0,a) (X i) = (h-a)*(X i).1 by unfold sarea; ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hah.le) (hs i).1)] at hx
    rw [show sarea (b,0) (c,0) (X i) = (c-b)*(X i).2 by unfold sarea; ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hbc.le) (hs i).2.2.1)] at hy
    have hL₁ := hx.trans (mul_le_mul_of_nonneg_right (show h-a ≤ 1-843510/7199441 by linarith only [hh,haL]) (hs i).1)
    have hL₂ := hy.trans (mul_le_mul_of_nonneg_right (show c-b ≤ 814/907-930/8963 by linarith only [hcU,hbL]) (hs i).2.2.1)
    exact ⟨by linarith only [hL₁],by linarith only [hL₂]⟩
  have q₁ := ExactHull.upper_coordinates_of_min S.anchors S.clearance 1 (hs 1) S.upperQ
  have q₂ := ExactHull.upper_coordinates_of_min S.anchors S.clearance 2 (hs 2) S.upperR
  have p₀ : (X 0).1 ≤ 814/907 := by
    have hhC := S.lower.2.2.2
    change 0 < sarea (c,0) (0,h) (X 0) at hhC
    have hmul : 0 ≤ c*(X 0).2 := mul_nonneg (hb.trans hbc).le (hs 0).2.2.1
    have hp : 0 < h*(c-(X 0).1) := by unfold sarea at hhC; linarith only [hhC,hmul]
    exact (sub_pos.mp (pos_of_mul_pos_right hp (ha.trans hah).le)).le.trans hcU
  have hsR : s ≤ sarea (1,e) (c,0) (X 3) := by unfold sarea; linarith only [T.cse]
  have hr := SidePairCases.right_costs (by norm_num : 0 < s) S.anchors (hs 3) hsR
  have hX := (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hr.2.2.1) (ha.trans_le hae).le).le
  have hY := (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hr.2.2.2) (sub_nonneg.mpr hc.le)).le
  have hj : 107601/226750 ≤ (X 3).1 := by
    have := hr.2.2.1.trans (mul_le_mul_of_nonneg_right heU hX)
    linarith only [this,hcL]
  have hk : (X 3).2 ≤ 119149/157000 := by
    have := hr.2.2.2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hcL 1) hY)
    linarith only [this,heU]
  intro i
  by_cases hN : i < 14
  swap
  · have hnone : coarseBox[i]? = none := List.getElem?_eq_none (by
      simpa [coarseBox] using Nat.le_of_not_lt hN)
    rw [Box.lower,Box.upper,List.getD_eq_getElem?_getD,hnone]
    obtain ⟨j,rfl⟩ : ∃ j, i = j + 14 := ⟨i-14,by omega⟩
    simp [physical]
  interval_cases i <;> norm_num [Box.lower,Box.upper,coarseBox,physical]
  · exact ⟨haL,haU⟩
  · exact ⟨hbL,hbU⟩
  · exact ⟨by norm_num at hcL ⊢; exact hcL,hcU⟩
  · exact ⟨heL,by norm_num at heU ⊢; exact heU⟩
  · exact ⟨hfl,by norm_num at hfu ⊢; exact hfu⟩
  · exact ⟨hhL,hh.le⟩
  · exact ⟨(hCoord 0).1,p₀⟩
  · exact ⟨(hCoord 0).2,(hs 0).2.2.2⟩
  · exact ⟨(hCoord 1).1,q₁.1⟩
  · exact ⟨(hCoord 1).2,q₁.2⟩
  · exact ⟨(hCoord 2).1,q₂.1⟩
  · exact ⟨(hCoord 2).2,q₂.2⟩
  · exact ⟨hj,(hs 3).2.1⟩
  · exact ⟨(hCoord 3).2,hk⟩

end
end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
