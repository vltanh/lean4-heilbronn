module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Containers
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The contact interval obtained from the two exterior container budgets. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)
local notation "W" => LowerUpperPairSide.pointAt a h b c e f X

def exteriorCeiling (τ : ℝ) : ℝ := 1-τ/(1-α)
def rightFloor : ℝ := 4*s/(1-α)
def lowerContactCeiling (τ : ℝ) : ℝ :=
  min (exteriorCeiling τ) (min (1-4*s/exteriorCeiling τ) (1-4*s-τ))
def diagonalContactCeiling (τ : ℝ) : ℝ := 1-s/exteriorCeiling τ

structure ContactBounds (a h b c e f τ ρ : ℝ) : Prop where
  a_floor : s/(diagonalContactCeiling τ-α) ≤ a
  a_cap : a ≤ exteriorCeiling τ
  b_floor : α < b
  b_cap : b ≤ lowerContactCeiling τ
  c_floor : max ρ (α+s/exteriorCeiling τ) ≤ c
  c_cap : c ≤ diagonalContactCeiling τ
  e_floor : rightFloor ≤ e
  e_cap : e ≤ exteriorCeiling τ
  f_cap : f ≤ min (exteriorCeiling τ) (1-τ/(1-rightFloor))
  h_floor : max ρ (max rightFloor (α+s/lowerContactCeiling τ)) ≤ h

theorem Setting.right_clearance (S : Setting a h b c e f X) :
    s ≤ e*((X 1).1-c)-(1-c)*(X 1).2 := by
  have hside := S.right.1
  have hb : s ≤ |sarea (1,e) (c,0) (X 1)| :=
    S.domain.abs_clearance (a := 3) (b := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [abs_of_pos hside] at hb
  unfold sarea at hb
  nlinarith only [hb]

theorem Setting.contact_bounds (S : Setting a h b c e f X) {τ ρ : ℝ}
    (htop : τ ≤ (1-e)*(1-f)) (hρ : ρ ≤ h*c) : ContactBounds a h b c e f τ ρ := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨haα,hbα⟩ := lower_contacts_gt S.anchors S.clearance
  obtain ⟨hABC,hABH⟩ := lower_ear_bounds S.anchors S.clearance
  have he := ha.trans_le hae
  have hh₀ := ha.trans hah
  have hc₀ := hb.trans hbc
  have he₁ := (heh.trans_lt hh).le
  have hf₁ := (hfc.trans_lt hc).le
  have hs₁ : 0 < (1-α) := by norm_num
  have hE : e ≤ exteriorCeiling τ := by
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left (hbα.le.trans hbf) 1) (sub_nonneg.mpr he₁)
    have hg := (div_le_iff₀ hs₁).2 (htop.trans hm)
    unfold exteriorCeiling
    linarith only [hg]
  have hF : f ≤ exteriorCeiling τ := by
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left (haα.le.trans hae) 1) (sub_nonneg.mpr hf₁)
    have hg := (div_le_iff₀ hs₁).2 (by linarith only [htop,hm] : τ ≤ (1-f)*(1-α))
    unfold exteriorCeiling
    linarith only [hg]
  have hU := he.trans_le hE
  have hright := S.right_cost
  have hE₀ : rightFloor ≤ e := (div_le_iff₀ hs₁).2 (by
    nlinarith only [hright,mul_le_mul_of_nonneg_left (sub_le_sub_left hbα.le 1) he.le])
  have hB₀ : b ≤ 1-4*s/exteriorCeiling τ := by
    have hm := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr (hbc.trans hc).le)
    have hf := (div_le_iff₀ hU).2 (by linarith only [hright,hm] : 4*s ≤ (1-b)*exteriorCeiling τ)
    linarith only [hf]
  have hbudget : b ≤ 1-4*s-τ := by
    nlinarith only [htop,hright,mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr he₁)]
  have hB : b ≤ lowerContactCeiling τ := le_min (hbf.trans hF) (le_min hB₀ hbudget)
  have hC : c ≤ diagonalContactCeiling τ := by
    have hright := S.right_clearance
    have hm := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hc.le)
    have h₁ := mul_nonneg he.le (sub_nonneg.mpr (S.free_open 1).2.1.le)
    have h₂ := mul_nonneg (sub_nonneg.mpr hc.le) (S.free_open 1).2.2.1.le
    have hq := (div_le_iff₀ hU).2 (by nlinarith only [hright,hm,h₁,h₂] : s ≤ (1-c)*exteriorCeiling τ)
    unfold diagonalContactCeiling
    linarith only [hq]
  have hA₀ : s/(diagonalContactCeiling τ-α) ≤ a :=
    LowerUpperPairSide.refine_floor (by linarith only [hbα,hbc,hC]) (sub_le_sub hC hbα.le) ha.le
      (by simpa only [mul_comm] using hABC)
  have hC₀ : α+s/exteriorCeiling τ ≤ c := by
    have hprod := mul_le_mul_of_nonneg_right (hae.trans hE) (sub_nonneg.mpr hbc.le)
    have h := (div_le_iff₀ hU).2 (by linarith only [hprod,hABC] : s ≤ (c-b)*exteriorCeiling τ)
    linarith only [h,hbα]
  have hH₀ : α+s/lowerContactCeiling τ ≤ h := by
    have hprod := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hah.le)
    have hq := (div_le_iff₀ (hb.trans_le hB)).2 (by linarith only [hprod,hABH] : s ≤ (h-a)*lowerContactCeiling τ)
    linarith only [hq,haα]
  have hF₀ : f ≤ 1-τ/(1-rightFloor) := by
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left hE₀ 1) (sub_nonneg.mpr hf₁)
    have hq := (div_le_iff₀ (sub_pos.mpr (hE₀.trans_lt (heh.trans_lt hh)))).2
      (by linarith only [htop,hm] : τ ≤ (1-f)*(1-rightFloor))
    linarith only [hq]
  have hρc : ρ ≤ c := hρ.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) hc₀.le])
  have hρh : ρ ≤ h := hρ.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) hh₀.le])
  exact ⟨hA₀,hae.trans hE,hbα,hB,max_le hρc hC₀,hC,hE₀,hE,le_min hF hF₀,
    max_le hρh (max_le (hE₀.trans heh) hH₀)⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
