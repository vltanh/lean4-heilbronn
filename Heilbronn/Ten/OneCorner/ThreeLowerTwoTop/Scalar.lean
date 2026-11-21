module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Bernstein

/-! The scalar reduction of the cap-pair discriminant to the anchor box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (823/1000 : ℝ)

def sideA (c d f : ℝ) : ℝ := 1-c+d*(c-f)
def sideU (h d f : ℝ) : ℝ := 1-h+f*(h-d)
def delta (h c d f : ℝ) : ℝ := d*f-(1-h)*(1-c)
def budget (a u : ℝ) : ℝ := a*u-s*(a+u)

structure AnchorBox (h c d f : ℝ) : Prop where
  d_pos : 0 < d
  f_pos : 0 < f
  dh : d ≤ h
  fc : f ≤ c
  h_le : h ≤ 1
  c_le : c ≤ 1
  hc : ρ ≤ h*c
  hf : s ≤ h*f
  cd : s ≤ c*d

private theorem gap_bound {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (hh₁ : h ≤ 1) (hc₁ : c ≤ 1)
    (hprod : ρ ≤ h*c) : (1-h)*(1-c) < s^2 := by
  have ht : (907/500 : ℝ) < h+c := by
    by_contra! hn
    nlinarith only [hprod,sq_nonneg (h-c),mul_nonneg (sub_nonneg.mpr hn)
      (by linarith only [hh,hc] : 0 ≤ 907/500+(h+c))]
  have ht' : (2-h-c)^2 < (2*s)^2 := by
    have h₁ : 0 ≤ 2-h-c := by linarith only [hh₁,hc₁]
    have h₂ : 2-h-c < 2*s := by linarith only [ht]
    exact (sq_lt_sq₀ h₁ (by norm_num)).mpr h₂
  nlinarith only [ht',sq_nonneg (h-c)]

theorem AnchorBox.delta_pos {h c d f : ℝ} (ha : AnchorBox h c d f) : 0 < delta h c d f := by
  have h₀ := ha.d_pos.trans_le ha.dh
  have c₀ := ha.f_pos.trans_le ha.fc
  have hgap := gap_bound h₀ c₀ ha.h_le ha.c_le ha.hc
  have hprod : s^2 ≤ (h*c)*(d*f) := by
    have e := mul_le_mul ha.hf ha.cd (by norm_num : 0 ≤ s) (mul_nonneg h₀.le ha.f_pos.le)
    nlinarith only [e]
  have hd : h*c ≤ 1 := by
    have h := mul_le_mul ha.h_le ha.c_le c₀.le (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  unfold delta
  nlinarith only [hgap,hprod,mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg ha.d_pos.le ha.f_pos.le)]

private theorem anchor_bounds {h c d f : ℝ} (ha : AnchorBox h c d f) :
    0 ≤ sideA c d f ∧ 0 ≤ sideU h d f ∧ sideA c d f ≤ 1-f ∧ sideU h d f ≤ 1-d := by
  unfold sideA sideU
  exact ⟨add_nonneg (sub_nonneg.mpr ha.c_le) (mul_nonneg ha.d_pos.le (sub_nonneg.mpr ha.fc)),
    add_nonneg (sub_nonneg.mpr ha.h_le) (mul_nonneg ha.f_pos.le (sub_nonneg.mpr ha.dh)),
    by nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.dh.trans ha.h_le)) (sub_nonneg.mpr ha.fc)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.fc.trans ha.c_le)) (sub_nonneg.mpr ha.dh)]⟩

private theorem df_bounds {h c d f : ℝ} (ha : AnchorBox h c d f)
    (hb : 0 < budget (sideA c d f) (sideU h d f)) :
    s^2/ρ < d*f ∧ d*f < ρ := by
  let A := sideA c d f
  let U := sideU h d f
  obtain ⟨ha₀,hu₀,ha₁,hu₁⟩ := anchor_bounds ha
  have hs : 4*s < A+U := by
    have hsum : 0 ≤ A+U := add_nonneg ha₀ hu₀
    have hB : 0 < A*U-s*(A+U) := hb
    by_contra! hh
    nlinarith only [hB,sq_nonneg (A-U),mul_nonneg hsum (sub_nonneg.mpr hh)]
  have dh := ha.d_pos.trans_le ha.dh
  have fc := ha.f_pos.trans_le ha.fc
  have hgap := gap_bound dh fc ha.h_le ha.c_le ha.hc
  constructor
  · by_contra! hsmall
    have hsum := mul_nonneg (sub_nonneg.mpr ha.hf) (sub_nonneg.mpr ha.cd)
    have hineq : s*(A+U) ≤ s*(2-h-c+s) + (d*f)*(h*c-2*s) := by
      dsimp [A,U,sideA,sideU]
      nlinarith only [hsum]
    have hmul : (d*f)*(h*c-2*s) ≤ (s^2/ρ)*(h*c-2*s) :=
      mul_le_mul_of_nonneg_right hsmall (by linarith only [ha.hc])
    nlinarith only [hineq,hmul,hs,hgap,ha.hc]
  · by_contra! hlarge
    have hx : (907/500 : ℝ) < d+f := by
      by_contra! ht
      nlinarith only [hlarge,sq_nonneg (d-f),mul_nonneg (sub_nonneg.mpr ht)
        (by linarith only [ha.d_pos,ha.f_pos] : 0 ≤ 907/500+(d+f))]
    linarith only [ha₁,hu₁,hs,hx]

private theorem reach_boundary {h c d f : ℝ} (ha : AnchorBox h c d f)
    (hdf₀ : s^2/ρ < d*f) (hdf₁ : d*f < ρ) :
    ∃ h' c', h' ≤ h ∧ c' ≤ c ∧ h'*c' = ρ ∧ AnchorBox h' c' d f := by
  let h₀ := max d (s/f)
  let c₀ := max f (s/d)
  have h₀h : h₀ ≤ h := max_le ha.dh ((div_le_iff₀ ha.f_pos).2 ha.hf)
  have c₀c : c₀ ≤ c := max_le ha.fc ((div_le_iff₀ ha.d_pos).2 ha.cd)
  have hprod : h₀*c₀ ≤ ρ := by
    rcases le_or_gt s (d*f) with hw | hw
    · have eh : s/f ≤ d := (div_le_iff₀ ha.f_pos).2 hw
      have ec : s/d ≤ f := (div_le_iff₀ ha.d_pos).2 (by simpa [mul_comm] using hw)
      simpa [h₀,c₀,max_eq_left eh,max_eq_left ec] using hdf₁.le
    · have eh : d ≤ s/f := (le_div_iff₀ ha.f_pos).2 hw.le
      have ec : f ≤ s/d := (le_div_iff₀ ha.d_pos).2 (by simpa [mul_comm] using hw.le)
      dsimp [h₀,c₀]
      rw [max_eq_right eh,max_eq_right ec,div_mul_div_comm]
      apply (div_le_iff₀ (mul_pos ha.f_pos ha.d_pos)).2
      have hl := (div_lt_iff₀ (by norm_num : 0 < ρ)).1 hdf₀
      nlinarith only [hl]
  have hC := ha.f_pos.trans_le ha.fc
  let h' := max h₀ (ρ/c)
  let c' := ρ/h'
  have heh : h' ≤ h := max_le h₀h ((div_le_iff₀ hC).2 ha.hc)
  have h'pos : 0 < h' := ha.d_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have h'c : ρ ≤ h'*c := (div_le_iff₀ hC).1 (le_max_right h₀ (ρ/c))
  have hec : c' ≤ c := (div_le_iff₀ h'pos).2 (by simpa only [mul_comm] using h'c)
  have hc₀ : c₀ ≤ c' := by
    apply (le_div_iff₀ h'pos).2
    rcases le_total h₀ (ρ/c) with hx | hx
    · have hq : 0 ≤ ρ/c := div_nonneg (by norm_num) hC.le
      have he : ρ/c*c = ρ := div_mul_cancel₀ _ hC.ne'
      have hz := mul_le_mul_of_nonneg_left c₀c hq
      rw [he] at hz
      simpa [h',max_eq_right hx,mul_comm] using hz
    · simpa [h',max_eq_left hx,mul_comm] using hprod
  have hprod' : h'*c' = ρ := by
    dsimp [c']
    rw [mul_comm,div_mul_cancel₀ _ h'pos.ne']
  refine ⟨h',c',heh,hec,hprod',ha.d_pos,ha.f_pos,?_,?_,heh.trans ha.h_le,hec.trans ha.c_le,
    hprod'.ge,?_,?_⟩
  · exact (le_max_left d (s/f)).trans (le_max_left h₀ (ρ/c))
  · exact (le_max_left f (s/d)).trans hc₀
  · exact (div_le_iff₀ ha.f_pos).1 ((le_max_right d (s/f)).trans (le_max_left h₀ (ρ/c)))
  · exact (div_le_iff₀ ha.d_pos).1 ((le_max_right f (s/d)).trans hc₀)

private theorem budget_mono_a {a u z a' : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (haa : a ≤ a') (hb : 0 < budget a u) (hdisc : 4*s*a*u*z ≤ budget a u ^ 2) :
    0 < budget a' u ∧ 4*s*a'*u*z ≤ budget a' u ^ 2 := by
  let r := a'/a
  have hr : 1 ≤ r := (le_div_iff₀ ha).2 (by simpa using haa)
  have he : r*a = a' := div_mul_cancel₀ _ ha.ne'
  have e : budget a' u - r*budget a u = s*u*(r-1) := by
    unfold budget
    linear_combination -(u-s)*he
  have hs : r*budget a u ≤ budget a' u := by
    linarith only [e,mul_nonneg (mul_nonneg (by norm_num : 0 ≤ s) hu) (sub_nonneg.mpr hr)]
  have hpos : 0 < r*budget a u := mul_pos (by linarith only [hr]) hb
  have hf : 0 < budget a' u := hpos.trans_le hs
  refine ⟨hf,?_⟩
  have hp : r*(budget a u)^2 ≤ (r*budget a u)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r by linarith only [hr])]
  calc
    4*s*a'*u*z = r*(4*s*a*u*z) := by rw [← he]; ring
    _ ≤ r*(budget a u)^2 := mul_le_mul_of_nonneg_left hdisc (by linarith only [hr])
    _ ≤ (r*budget a u)^2 := hp
    _ ≤ budget a' u ^ 2 := (sq_le_sq₀ hpos.le hf.le).mpr hs

private theorem positive_slacks {h c d f : ℝ} (ha : AnchorBox h c d f)
    (heq : h*c = ρ) (horder : h ≤ c) :
    let A := sideA c d f
    let U := sideU h d f
    0 < 2*s*(A+U)-A*U ∧ 0 < 8*s*delta h c d f-budget A U := by
  let u := h*f
  let v := c*d
  have hh₀ := ha.d_pos.trans_le ha.dh
  have hc₀ := ha.f_pos.trans_le ha.fc
  have hlo : ρ ≤ h := by
    nlinarith only [heq,mul_nonneg hh₀.le (sub_nonneg.mpr ha.c_le)]
  have hhi : h ≤ 227/250 := by
    by_contra! hlarge
    nlinarith only [heq,mul_nonneg hh₀.le (sub_nonneg.mpr horder),
      mul_pos (sub_pos.mpr hlarge) (by linarith only [hh₀] : 0 < h+227/250)]
  have hu : u ≤ ρ := by dsimp [u]; rw [← heq]; exact mul_le_mul_of_nonneg_left ha.fc hh₀.le
  have hv : v ≤ ρ := by dsimp [v]; rw [← heq]; nlinarith only [mul_nonneg hc₀.le (sub_nonneg.mpr ha.dh)]
  have hc : ρ/h = c := (div_eq_iff hh₀.ne').2 (by simpa only [mul_comm] using heq.symm)
  have hprod : u*v/ρ = d*f := by
    apply (div_eq_iff (by norm_num : ρ ≠ 0)).2
    dsimp [u,v]
    rw [← heq]
    ring
  have ⟨h₁,h₂⟩ := bernstein_slacks ⟨hlo,hhi⟩ ⟨ha.hf,hu⟩ ⟨ha.cd,hv⟩
  rw [hc,hprod] at h₁ h₂
  have eA : 1-c+v-d*f = sideA c d f := by dsimp [v,sideA]; ring
  have eU : 1-h+u-d*f = sideU h d f := by dsimp [u,sideU]; ring
  have eΔ : d*f-1+h+c-ρ = delta h c d f := by rw [← heq]; unfold delta; ring
  rw [eA,eU] at h₁ h₂
  rw [eΔ] at h₂
  exact ⟨h₁,by unfold budget; linarith only [h₂]⟩

private theorem boundary_false {h c d f : ℝ} (ha : AnchorBox h c d f)
    (heq : h*c = ρ) (hb : 0 < budget (sideA c d f) (sideU h d f))
    (hd : 4*s*(sideA c d f)*(sideU h d f)*delta h c d f ≤ budget (sideA c d f) (sideU h d f)^2) :
    False := by
  let A := sideA c d f
  let U := sideU h d f
  have gap : 0 < 2*s*(A+U)-A*U ∧ 0 < 8*s*delta h c d f-budget A U := by
    rcases le_total h c with hhc | hhc
    · exact positive_slacks ha heq hhc
    · have ht : AnchorBox c h f d :=
        ⟨ha.f_pos,ha.d_pos,ha.fc,ha.dh,ha.c_le,ha.h_le,
          by simpa [mul_comm] using ha.hc,ha.cd,ha.hf⟩
      have eA : sideA h f d = U := by dsimp [A,U,sideA,sideU]
      have eU : sideU c f d = A := by dsimp [A,U,sideA,sideU]
      have eD : delta c h f d = delta h c d f := by unfold delta; ring
      obtain ⟨e₁,e₂⟩ := positive_slacks ht (by simpa [mul_comm] using heq) hhc
      rw [eA,eU] at e₁ e₂
      rw [eD] at e₂
      simpa [budget,mul_comm,add_comm] using And.intro e₁ e₂
  have hA : budget A U < A*U/2 := by unfold budget; linarith only [gap.1]
  have hU : budget A U < 8*s*delta h c d f := by linarith only [gap.2]
  have hB : 0 < budget A U := hb
  have hupper := mul_lt_mul_of_pos' hA hU hB (hB.trans hA)
  nlinarith only [hupper,hd]

/-- The positive budget and the nonnegative discriminant cannot coexist. -/
theorem discriminant_false {h c d f : ℝ} (ha : AnchorBox h c d f)
    (hb : 0 < budget (sideA c d f) (sideU h d f))
    (hd : 4*s*(sideA c d f)*(sideU h d f)*delta h c d f ≤ budget (sideA c d f) (sideU h d f)^2) :
    False := by
  let A := sideA c d f
  let U := sideU h d f
  obtain ⟨a₀,u₀,_,_⟩ := anchor_bounds ha
  have hAU : 0 < A*U := by
    have hp : 0 ≤ s*(A+U) := mul_nonneg (by norm_num) (add_nonneg a₀ u₀)
    change 0 < A*U-s*(A+U) at hb
    linarith only [hb,hp]
  have a : 0 < A := pos_of_mul_pos_left hAU u₀
  have u : 0 < U := pos_of_mul_pos_right hAU a₀
  obtain ⟨hdf₀,hdf₁⟩ := df_bounds ha hb
  obtain ⟨h',c',hh,hc,he,ha'⟩ := reach_boundary ha hdf₀ hdf₁
  let A' := sideA c' d f
  let U' := sideU h' d f
  have hA : A ≤ A' := by
    dsimp [A,A',sideA]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.dh.trans ha.h_le)) (sub_nonneg.mpr hc)]
  have hU : U ≤ U' := by
    dsimp [U,U',sideU]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.fc.trans ha.c_le)) (sub_nonneg.mpr hh)]
  have hz : delta h' c' d f ≤ delta h c d f := by
    unfold delta
    nlinarith only [mul_le_mul (sub_le_sub_left hh 1) (sub_le_sub_left hc 1)
      (sub_nonneg.mpr ha.c_le) (sub_nonneg.mpr (hh.trans ha.h_le))]
  obtain ⟨h₁,h₂⟩ := budget_mono_a a u.le hA hb hd
  have h₁' : 0 < budget U A' := by simpa [budget,mul_comm,add_comm] using h₁
  have h₂' : 4*s*U*A'*delta h c d f ≤ budget U A' ^ 2 := by
    simpa [budget,mul_assoc,mul_comm,mul_left_comm,add_comm] using h₂
  obtain ⟨h₃,h₄⟩ := budget_mono_a u (a.le.trans hA) hU h₁' h₂'
  have h₃' : 0 < budget A' U' := by simpa [budget,mul_comm,add_comm] using h₃
  have h₄' : 4*s*A'*U'*delta h c d f ≤ budget A' U' ^ 2 := by
    simpa [budget,mul_assoc,mul_comm,mul_left_comm,add_comm] using h₄
  exact boundary_false ha' he h₃'
    ((mul_le_mul_of_nonneg_left hz (by have ha := a.trans_le hA; have hu := u.trans_le hU; positivity)).trans h₄')

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
