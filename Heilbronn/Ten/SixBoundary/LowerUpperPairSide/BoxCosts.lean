module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RightCapCeilings
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.CoarseBox

/-! Contact and right-point coordinate bounds used by the interval replay. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem distance_of_clearance {lo span maxSpan distance : ℝ}
    (hlo : 0 < lo) (hspan : 0 < span) (hmax : span ≤ maxSpan)
    (hclearance : lo ≤ span*distance) : lo/maxSpan ≤ distance := by
  have hd := pos_of_mul_pos_right (hlo.trans_le hclearance) hspan.le
  apply (div_le_iff₀ (hspan.trans_le hmax)).2
  nlinarith only [hclearance, mul_le_mul_of_nonneg_right hmax hd.le]

theorem Setting.right_contact_cost (S : Setting a h b c e f X) : 4*s ≤ e*(1-b) := by
  obtain ⟨ha,_,_,_,_,_,hae,_,_,_⟩ := S.anchors
  have hx := (S.free_open 3).2.1.le
  exact S.ear_bounds.right_box_cost.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx b) (ha.trans_le hae).le)

theorem Setting.right_chord_span (S : Setting a h b c e f X) {eU span kL : ℝ}
    (heU : e ≤ eU) (hjU : c-b ≤ span) (hkL : kL ≤ (X 3).2) :
    s+(1-c)*max kL (s/span) ≤ eU*((X 3).1-c) ∧
    s*(1-b) ≤ eU*span*((X 3).1-c) := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  let T := S.ear_bounds
  let j := (X 3).1
  let k := (X 3).2
  have hspan := (sub_pos.mpr hbc).trans_le hjU
  have hk₀ : 0 ≤ k := (S.free_open 3).2.2.1.le
  have hk : s/span ≤ k := (div_le_iff₀ hspan).2 (by
    nlinarith only [T.bcs,mul_le_mul_of_nonneg_right hjU hk₀])
  have hj₀ : 0 ≤ j-c := by
    have h := T.cse.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc.le) hk₀))
    exact (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le h) (ha.trans_le hae).le).le
  have hcost := mul_le_mul_of_nonneg_right heU hj₀
  constructor
  · dsimp [j,k] at *
    nlinarith only [hcost,T.cse,mul_le_mul_of_nonneg_left (max_le hkL hk) (sub_nonneg.mpr hc.le)]
  · have hlo := mul_le_mul_of_nonneg_right T.cse (sub_nonneg.mpr hbc.le)
    have hhi := mul_le_mul_of_nonneg_left T.bcs (sub_nonneg.mpr hc.le)
    have h₁ := mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hbc.le)
    have h₂ := mul_le_mul_of_nonneg_right hjU (mul_nonneg ((ha.trans_le hae).le.trans heU) hj₀)
    dsimp [j,k] at h₁ h₂ ⊢
    nlinarith only [hlo,hhi,h₁,h₂]

def acceptsContactBounds (eLo eHi bLo cHi hHi : ℚ) (uv : ℚ × ℚ) : Bool :=
  if uv.2 < eLo ∨ eHi < uv.1 then true
  else match bandBox uv.1 uv.2 4 with
    | none => false
    | some B => decide (bLo ≤ B.bFloor ∧ B.cCeiling ≤ cHi ∧ B.hCeiling ≤ hHi)

theorem Setting.contact_band_bounds (S : Setting a h b c e f X) {eLo eHi bLo cHi hHi : ℚ}
    (he : (eLo : ℝ) ≤ e ∧ e ≤ (eHi : ℝ))
    (hcheck : heightBands.all (acceptsContactBounds eLo eHi bLo cHi hHi) = true) :
    (bLo : ℝ) ≤ b ∧ c ≤ (cHi : ℝ) ∧ f ≤ (cHi : ℝ) ∧ h ≤ (hHi : ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hfc⟩ := S.anchors
  obtain ⟨u,v,hm,hu,hv⟩ := S.exists_height_band
  have h := List.all_eq_true.mp hcheck (u,v) hm
  have hvalid : ¬ (v < eLo ∨ eHi < u) := by
    rintro (hbad | hbad)
    · exact (not_lt_of_ge (he.1.trans hv)) (by exact_mod_cast hbad)
    · exact (not_lt_of_ge (hu.trans he.2)) (by exact_mod_cast hbad)
  unfold acceptsContactBounds at h
  simp only [hvalid,ite_false] at h
  cases hb : bandBox u v 4 with
  | none => simp [hb] at h
  | some B =>
    rw [hb,decide_eq_true_eq] at h
    have hB := bandBox_sound S ⟨hu,hv⟩ hb
    exact ⟨(Rat.cast_le.mpr h.1).trans hB.2.1,
      hB.2.2.trans (Rat.cast_le.mpr h.2.1),
      hfc.trans (hB.2.2.trans (Rat.cast_le.mpr h.2.1)),
      hB.1.trans (Rat.cast_le.mpr h.2.2)⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
