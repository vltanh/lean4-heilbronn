module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RightTriangle

/-! The four rational refinements for a band of right-contact heights. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)
local notation "sq" => (93/1000 : ℚ)
local notation "αq" => (1037/10000 : ℚ)

structure BandBox where
  hCeiling : ℚ
  bFloor : ℚ
  cCeiling : ℚ

def BandBox.Holds (B : BandBox) (h b c : ℝ) : Prop :=
  h ≤ B.hCeiling ∧ (B.bFloor : ℝ) ≤ b ∧ c ≤ B.cCeiling

def BandBox.span (B : BandBox) : ℚ := B.cCeiling - B.bFloor

def BandBox.leftover (B : BandBox) : ℚ := 1 - B.bFloor

def up6 (u : ℚ) : ℚ := (⌈u*1000000⌉ : ℤ)/1000000
def down6 (u : ℚ) : ℚ := (⌊u*1000000⌋ : ℤ)/1000000

private theorem le_up6 (u : ℚ) : u ≤ up6 u := by
  exact (le_div_iff₀ (by decide : (0 : ℚ) < 1000000)).2 (Int.le_ceil _)

private theorem down6_le (u : ℚ) : down6 u ≤ u := by
  exact (div_le_iff₀ (by decide : (0 : ℚ) < 1000000)).2 (Int.floor_le _)

def firstBox (v : ℚ) : BandBox := ⟨1,αq,1-sq/(v-sq)⟩

def BandBox.refine (B : BandBox) (u v : ℚ) : Option BandBox :=
  let hu := min B.hCeiling (up6 (u+(1-u-sq)/(1-B.cCeiling)))
  let dl := down6 (sq/B.span)
  if 0 < B.span ∧ B.cCeiling < 1 ∧ dl < hu ∧ dl < v then
    some ⟨hu,max B.bFloor (down6 (sq/(hu-dl))),min B.cCeiling (up6 (1-sq/(v-dl)))⟩
  else none

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem firstBox_sound (S : Setting a h b c e f X) {v : ℚ} (hv : e ≤ (v : ℝ)) :
    (firstBox v).Holds h b c := by
  obtain ⟨_,_,hh,hb,hbc,hc,_,_,_,_⟩ := S.anchors
  let T := S.ear_bounds
  have hd : s ≤ (X 3).2 := by
    have h := mul_le_mul_of_nonneg_right (show c-b ≤ 1 by linarith only [hb,hc])
      (S.free_open 3).2.2.1.le
    linarith only [h,T.bcs]
  have he : 0 < (v : ℝ)-s := by
    have h := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le S.right_vertical_cost)
      (sub_nonneg.mpr hc.le)
    linarith only [h,hv,hd]
  have h := mul_le_mul_of_nonneg_left (show e-(X 3).2 ≤ (v : ℝ)-s by linarith only [hv,hd])
    (sub_nonneg.mpr hc.le)
  have hc' := (div_le_iff₀ he).2 (show s ≤ (1-c)*((v : ℝ)-s) by linarith only [h,S.right_vertical_cost])
  refine ⟨by simpa [firstBox] using hh.le,?_,?_⟩
  · simpa [firstBox] using T.b_floor.le
  · simp only [firstBox, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith only [hc']

theorem BandBox.refine_sound (S : Setting a h b c e f X) {u v : ℚ} {B D : BandBox}
    (he : (u : ℝ) ≤ e ∧ e ≤ (v : ℝ)) (hB : B.Holds h b c) (hD : B.refine u v = some D) :
    D.Holds h b c := by
  obtain ⟨ha,_,_,hb,hbc,hc,_,heh,_,hfc⟩ := S.anchors
  let T := S.ear_bounds
  let hu := min B.hCeiling (up6 (u+(1-u-sq)/(1-B.cCeiling)))
  let dl := down6 (sq/B.span)
  change (if 0 < B.span ∧ B.cCeiling < 1 ∧ dl < hu ∧ dl < v then
    some ⟨hu,max B.bFloor (down6 (sq/(hu-dl))),min B.cCeiling (up6 (1-sq/(v-dl)))⟩
    else none) = some D at hD
  split at hD
  swap
  · contradiction
  rename_i hchecked
  cases Option.some.inj hD
  obtain ⟨hSpanRat,hCRat,hHRat,hVRat⟩ := hchecked
  have hC₀ : 0 ≤ (B.cCeiling : ℝ) := (hb.trans hbc).le.trans hB.2.2
  have hC₁ : 0 < 1-(B.cCeiling : ℝ) := sub_pos.mpr (by exact_mod_cast hCRat)
  have hSpan : 0 < (B.span : ℝ) := by exact_mod_cast hSpanRat
  have hHpos : 0 < (hu : ℝ)-(dl : ℝ) := sub_pos.mpr (by exact_mod_cast hHRat)
  have hVpos : 0 < (v : ℝ)-(dl : ℝ) := sub_pos.mpr (by exact_mod_cast hVRat)
  have hJ : c-b ≤ (B.span : ℝ) := by
    simp only [span,Rat.cast_sub]
    linarith only [hB.2.1,hB.2.2]
  have hH : h ≤ (hu : ℝ) := by
    dsimp only [hu]
    rw [Rat.cast_min]
    refine le_min hB.1 ?_
    apply le_trans _ (show ((u+(1-u-sq)/(1-B.cCeiling) : ℚ) : ℝ) ≤
      (up6 (u+(1-u-sq)/(1-B.cCeiling)) : ℝ) by exact_mod_cast le_up6 _)
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    have hM := mul_le_mul_of_nonneg_right
      (show 1-(B.cCeiling : ℝ) ≤ 1-f by linarith only [hfc,hB.2.2]) (sub_nonneg.mpr heh)
    have hN := mul_nonneg hC₀ (sub_nonneg.mpr he.1)
    have h := (le_div_iff₀ hC₁).2
      (show (h-(u : ℝ))*(1-(B.cCeiling : ℝ)) ≤ 1-(u : ℝ)-s by nlinarith only [hM,hN,T.efh])
    linarith only [h]
  have hdiv : (dl : ℝ) ≤ s/(B.span : ℝ) := by
    have h : ((dl : ℚ) : ℝ) ≤ ((sq/B.span : ℚ) : ℝ) := by exact_mod_cast down6_le (sq/B.span)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hDa : (dl : ℝ) ≤ a := hdiv.trans ((div_le_iff₀ hSpan).2
    (by nlinarith only [T.abc,mul_le_mul_of_nonneg_left hJ ha.le]))
  have hDk : (dl : ℝ) ≤ (X 3).2 := hdiv.trans ((div_le_iff₀ hSpan).2
    (by nlinarith only [T.bcs,mul_le_mul_of_nonneg_right hJ (S.free_open 3).2.2.1.le]))
  have hBl : s/((hu : ℝ)-(dl : ℝ)) ≤ b := by
    apply (div_le_iff₀ hHpos).2
    have hl := mul_le_mul_of_nonneg_left
      (show h-a ≤ (hu : ℝ)-(dl : ℝ) by linarith only [hH,hDa]) hb.le
    linarith only [T.abh,hl]
  have hCu : c ≤ 1-s/((v : ℝ)-(dl : ℝ)) := by
    have hp := mul_le_mul_of_nonneg_left
      (show e-(X 3).2 ≤ (v : ℝ)-(dl : ℝ) by linarith only [he.2,hDk]) (sub_nonneg.mpr hc.le)
    have hd := (div_le_iff₀ hVpos).2
      (show s ≤ (1-c)*((v : ℝ)-(dl : ℝ)) by linarith only [hp,S.right_vertical_cost])
    linarith only [hd]
  simp only [Holds,Rat.cast_min,Rat.cast_max]
  refine ⟨hH,max_le hB.2.1 ?_,le_min hB.2.2 ?_⟩
  · have hl : (down6 (sq/(hu-dl)) : ℝ) ≤ ((sq/(hu-dl) : ℚ) : ℝ) := by exact_mod_cast down6_le _
    exact hl.trans (by simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat] using hBl)
  · have hu' : ((1-sq/(v-dl) : ℚ) : ℝ) ≤ (up6 (1-sq/(v-dl)) : ℝ) := by exact_mod_cast le_up6 _
    exact (show c ≤ ((1-sq/(v-dl) : ℚ) : ℝ) by
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hCu).trans hu'

def bandBox (u v : ℚ) : ℕ → Option BandBox
  | 0 => some (firstBox v)
  | n+1 => (bandBox u v n).bind (·.refine u v)

theorem bandBox_sound (S : Setting a h b c e f X) {u v : ℚ}
    (he : (u : ℝ) ≤ e ∧ e ≤ (v : ℝ)) {n : ℕ} {B : BandBox}
    (hB : bandBox u v n = some B) : B.Holds h b c := by
  induction n generalizing B with
  | zero =>
    cases Option.some.inj hB
    exact firstBox_sound S he.2
  | succ n ih =>
    obtain ⟨C,hC,hD⟩ := Option.bind_eq_some_iff.mp hB
    exact BandBox.refine_sound S he (ih hC) hD

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
