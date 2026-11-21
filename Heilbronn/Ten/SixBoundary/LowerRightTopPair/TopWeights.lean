module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.MetricFacts

/-! The four affine coordinate factors from the three unit fan costs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "E" => ((1,e) : Point)
local notation "F" => ((f,1) : Point)
local notation "R" => X 2
local notation "T" => X 3
local notation "s" => (93/1000 : ℝ)

theorem Setting.weighted_top (S : Setting a h b c e f X) (ht : sarea F R T < 0) {M : ℝ}
    (hM : sarea F E R ≤ M*s) :
    1+(M-2)*f+R.1 ≤ M*T.1 ∧ M*T.1 ≤ M-2+f+R.1 ∧
      1+(M-2)*e+R.2 ≤ M*T.2 ∧ M*T.2 ≤ M-2+e+R.2 := by
  have hT := S.top_inner ht
  have hR : sarea E F R < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr S.topR.1
  obtain ⟨hRx,hRy,_,_,_,_,_⟩ := SidePairCases.top_signs S.anchors (S.free_open 2).mem hR
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hT)
  have hline (Y Z : Point) : sarea Y Z T = x*sarea Y Z E+y*sarea Y Z R+z*sarea Y Z F := by
    rw [he]
    unfold sarea
    dsimp only
    linear_combination (Y.2*Z.1-Y.1*Z.2)*hs
  have reserve {weight : ℝ} (hw : 0 ≤ weight) (hl : s ≤ weight*sarea F E R) : 0 ≤ M*weight-1 := by
    nlinarith only [hl,mul_le_mul_of_nonneg_left hM hw]
  have hRF := S.domain.abs_clearance (a := 8) (b := 4) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hER := S.domain.abs_clearance (a := 3) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea R F T| at hRF
  change s ≤ |sarea E R T| at hER
  rw [abs_of_pos hT.2.1,hline R F] at hRF
  rw [abs_of_pos hT.1,hline E R] at hER
  have hFE := S.topS_clearance
  rw [hline F E] at hFE
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,add_zero,← sarea_cycle R F E] at hRF
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,zero_add,sarea_cycle F E R] at hER
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,zero_add,add_zero] at hFE
  have hx' := reserve hx hRF
  have hy' := reserve hy hFE
  have hz' := reserve hz hER
  have hTx := congrArg Prod.fst he
  have hTy := congrArg Prod.snd he
  dsimp only at hTx hTy
  have hf₁ := sub_nonneg.mpr (hfc.trans_lt hc).le
  have he₁ := sub_nonneg.mpr (heh.trans_lt hh).le
  have hsum := congrArg (fun v => M*v) hs
  have hsumx := congrArg (fun v => M*f*v) hs
  have hsumy := congrArg (fun v => M*e*v) hs
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [congrArg (fun v => M*v) hTx,hsumx,mul_nonneg hx' hf₁,
      mul_nonneg hy' (sub_pos.mpr hRx).le]
  · nlinarith only [congrArg (fun v => M*v) hTx,hsum,mul_nonneg hz' hf₁,
      mul_nonneg hy' (sub_pos.mpr (S.free_open 2).2.1).le]
  · nlinarith only [congrArg (fun v => M*v) hTy,hsumy,mul_nonneg hz' he₁,
      mul_nonneg hy' (sub_pos.mpr hRy).le]
  · nlinarith only [congrArg (fun v => M*v) hTy,hsum,mul_nonneg hx' he₁,
      mul_nonneg hy' (sub_pos.mpr (S.free_open 2).2.2.2).le]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
