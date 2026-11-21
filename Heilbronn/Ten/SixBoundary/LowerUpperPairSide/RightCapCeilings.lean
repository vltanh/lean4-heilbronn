module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RightBand

/-! The two remaining right-cap triangle ceilings, checked over eighteen height bands. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)
local notation "sq" => (93/1000 : ℚ)

def heightEndpoints : List ℚ :=
  3720/8963 :: (List.range 18).map (fun i => (890+i)/1000)

def heightBands : List (ℚ × ℚ) := heightEndpoints.zip heightEndpoints.tail

private theorem consecutive_cover (p : ℚ) (ps : List ℚ) {x : ℝ}
    (hlo : (p : ℝ) ≤ x) (hhi : x ≤ ((p :: ps).getLast (by simp) : ℝ)) :
    x = (p : ℝ) ∨ ∃ u v : ℚ, (u,v) ∈ (p :: ps).zip ps ∧ (u : ℝ) ≤ x ∧ x ≤ (v : ℝ) := by
  induction ps generalizing p with
  | nil =>
    exact Or.inl (le_antisymm (by simpa using hhi) hlo)
  | cons q qs ih =>
    by_cases hx : x ≤ (q : ℝ)
    · exact Or.inr ⟨p,q,by simp,hlo,hx⟩
    · rcases ih q (le_of_lt (lt_of_not_ge hx)) (by simpa using hhi) with hq | ⟨u,v,hu,hl,hh⟩
      · exact (hx hq.le).elim
      · exact Or.inr ⟨u,v,by simp [hu],hl,hh⟩

def BandBox.checkCeilings (B : BandBox) (v : ℚ) : Bool :=
  decide (0 < v ∧ v < 1 ∧ 0 < B.span ∧ 0 < B.leftover ∧
    v*B.span < 347/500 ∧ v*(1-v)*B.span^2 ≤ sq*B.leftover ∧
    B.leftover-(1-v)*B.span-sq*B.leftover/(v*B.span) < 347/500)

def checkBand (uv : ℚ × ℚ) : Bool :=
  match bandBox uv.1 uv.2 4 with
  | none => false
  | some B => B.checkCeilings uv.2

set_option maxHeartbeats 0 in
theorem height_bands_checked : heightBands.all checkBand = true := by decide +kernel

private def bound (e J L : ℝ) : ℝ := L-(1-e)*J-s*L/(e*J)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

private theorem Setting.sef_bound (S : Setting a h b c e f X) :
    sarea (X 3) (1,e) (f,1) ≤ bound e (c-b) (1-b) := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,hbf,_⟩ := S.anchors
  let T := S.ear_bounds
  let J := c-b
  let L := 1-b
  let j := (X 3).1
  let k := (X 3).2
  have hJ : 0 < J := sub_pos.mpr hbc
  have he := ha.trans_le hae
  have heJ : 0 < e*J := mul_pos he hJ
  have hEe : 0 ≤ 1-e := by linarith only [T.e_upper]
  have hek : 0 ≤ e-k := by
    have hp := (by norm_num : 0 < s).trans_le S.right_vertical_cost
    exact (pos_of_mul_pos_right hp (sub_nonneg.mpr hc.le)).le
  have hR : 0 ≤ (1-c)*(e-k)-s-e*(1-j) := by
    dsimp [j,k]
    nlinarith only [T.cse]
  have hD : 0 ≤ L-(1-e)*J := by
    dsimp [J,L] at hJ ⊢
    nlinarith only [hc,mul_nonneg he.le hJ.le]
  have h₁ := mul_nonneg heJ.le (mul_nonneg (sub_nonneg.mpr hbf) hek)
  have h₂ := mul_nonneg (mul_nonneg hJ.le hEe) hR
  have h₃ := mul_nonneg hD (sub_nonneg.mpr T.bcs)
  apply (mul_le_mul_iff_left₀ heJ).mp
  unfold bound
  rw [sub_mul,div_mul_cancel₀ _ heJ.ne']
  unfold sarea
  dsimp [L,J,j,k] at h₁ h₂ h₃ ⊢
  nlinarith only [h₁,h₂,h₃]

private theorem BandBox.ceilings_sound (S : Setting a h b c e f X) {v : ℚ} {B : BandBox}
    (heU : e ≤ (v : ℝ)) (hB : B.Holds h b c) (checked : B.checkCeilings v = true) :
    sarea (b,0) (c,0) (1,e) < 347/500 ∧ sarea (X 3) (1,e) (f,1) < 347/500 := by
  simp only [checkCeilings,decide_eq_true_eq] at checked
  obtain ⟨hv₀,hv₁,hJ₀,hL₀,hBE,hmono,hSE⟩ := checked
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  let T := S.ear_bounds
  let J := c-b
  let L := 1-b
  let Jmax : ℝ := B.span
  let Lmax : ℝ := B.leftover
  let vmax : ℝ := v
  have hJ : 0 < J := sub_pos.mpr hbc
  have he := ha.trans_le hae
  have hJ_U : J ≤ Jmax := by
    dsimp [J,Jmax,BandBox.span]
    rw [Rat.cast_sub]
    linarith only [hB.2.1,hB.2.2]
  have hL_U : L ≤ Lmax := by
    dsimp [L,Lmax,BandBox.leftover]
    rw [Rat.cast_sub,Rat.cast_one]
    linarith only [hB.2.1]
  have hJp : 0 < Jmax := by dsimp only [Jmax]; exact_mod_cast hJ₀
  have hLp : 0 < Lmax := by dsimp only [Lmax]; exact_mod_cast hL₀
  have hvp : 0 < vmax := by dsimp only [vmax]; exact_mod_cast hv₀
  have hvp₁ : vmax < 1 := by dsimp only [vmax]; exact_mod_cast hv₁
  have hBEr : vmax*Jmax < 347/500 := by
    have h := Rat.cast_lt (K := ℝ).mpr hBE
    simpa only [vmax,Jmax,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using h
  have hmonor : vmax*(1-vmax)*Jmax^2 ≤ s*Lmax := by
    have h := Rat.cast_le (K := ℝ).mpr hmono
    simpa only [vmax,Jmax,Lmax,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,
      Rat.cast_div,Rat.cast_ofNat] using h
  have hSEr : bound vmax Jmax Lmax < 347/500 := by
    have h := Rat.cast_lt (K := ℝ).mpr hSE
    simpa only [bound,vmax,Jmax,Lmax,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
      Rat.cast_div,Rat.cast_ofNat] using h
  have he_J : 0 < e*J := mul_pos he hJ
  have hv_J : 0 < vmax*J := mul_pos hvp hJ
  have hv_Jp : 0 < vmax*Jmax := mul_pos hvp hJp
  have hBCE : sarea (b,0) (c,0) (1,e) < 347/500 := by
    have h := (mul_le_mul heU hJ_U hJ.le hvp.le).trans_lt hBEr
    dsimp [J] at h
    simpa [sarea,mul_comm] using h
  refine ⟨hBCE, (S.sef_bound.trans ?_).trans_lt hSEr⟩
  have hcap : s ≤ e*J := by
    have hp := (by norm_num : 0 < s).trans_le S.right_vertical_cost
    have hik := (pos_of_mul_pos_right hp (sub_nonneg.mpr hc.le)).le
    nlinarith only [T.bcs,mul_nonneg hik hJ.le]
  have hLmono : bound e J L ≤ bound e J Lmax := by
    have hc := (div_le_iff₀ he_J).2 (show s ≤ 1*(e*J) by simpa using hcap)
    have h := mul_le_mul_of_nonneg_right hL_U (sub_nonneg.mpr hc)
    unfold bound
    rw [show s*L/(e*J) = L*(s/(e*J)) by ring,
      show s*Lmax/(e*J) = Lmax*(s/(e*J)) by ring]
    linarith only [h]
  have hEmono : bound e J Lmax ≤ bound vmax J Lmax := by
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left heU 1) hJ.le
    have h₂ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : 0 ≤ s) hLp.le)
      he_J (mul_le_mul_of_nonneg_right heU hJ.le)
    unfold bound
    linarith only [h₁,h₂]
  have hJmono : bound vmax J Lmax ≤ bound vmax Jmax Lmax := by
    have hM : (1-vmax)*(vmax*J*Jmax) ≤ s*Lmax := by
      have h := mul_le_mul_of_nonneg_right hJ_U
        (mul_nonneg (sub_nonneg.mpr hvp₁.le) (mul_nonneg hvp.le hJp.le))
      nlinarith only [h,hmonor]
    have h := (le_div_iff₀ (mul_pos hv_J hJp)).2 hM
    have hd := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hJ_U)
    have hId : (s*Lmax/(vmax*J*Jmax))*(Jmax-J) = s*Lmax/(vmax*J)-s*Lmax/(vmax*Jmax) := by
      field_simp [hvp.ne',hJ.ne',hJp.ne']
    rw [hId] at hd
    unfold bound
    linarith only [hd]
  exact hLmono.trans (hEmono.trans hJmono)

theorem Setting.exists_height_band (S : Setting a h b c e f X) :
    ∃ u v : ℚ, (u,v) ∈ heightBands ∧ (u : ℝ) ≤ e ∧ e ≤ (v : ℝ) := by
  have hl := S.ear_bounds.e_floor
  have hh := S.ear_bounds.e_upper
  have h₀ : ((3720/8963 : ℚ) : ℝ) ≤ e := by norm_num at hl ⊢; exact hl
  have h₁ : e ≤ (heightEndpoints.getLast (by decide) : ℝ) := by
    have he : heightEndpoints.getLast (by decide) = (907/1000 : ℚ) := by decide +kernel
    rw [he]
    norm_num at hh ⊢
    exact hh
  rcases consecutive_cover (3720/8963) ((List.range 18).map (fun i => (890+i)/1000)) h₀ h₁ with he | hb
  · exact ⟨3720/8963,89/100,by decide +kernel,h₀,by rw [he]; norm_num⟩
  · exact hb

theorem Setting.right_cap_ceilings (S : Setting a h b c e f X) :
    sarea (b,0) (c,0) (1,e) < 347/500 ∧ sarea (X 3) (1,e) (f,1) < 347/500 := by
  obtain ⟨u,v,huv,he₀,he₁⟩ := S.exists_height_band
  have hcheck := List.all_eq_true.mp height_bands_checked (u,v) huv
  cases hB : bandBox u v 4 with
  | none => simp [checkBand,hB] at hcheck
  | some B =>
    have hD := bandBox_sound S ⟨he₀,he₁⟩ hB
    exact BandBox.ceilings_sound S he₁ hD (by simpa [checkBand,hB] using hcheck)

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
