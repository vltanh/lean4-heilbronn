module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.Box
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialGeometry
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Initial signs from the two-lower fan and the three upper-label orders. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels ray_trans lower_upper_signs)
open SidePairOppositeCentral (anchorSigns lower_extra_signs)
open ThreeLowerTwoTop (TopEdges top_edges top_through_y)

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.diagonal_rays (S : Core h c d f Y Z P Q R m)
    (hd : d < 694/1000) (hf : f < 694/1000) :
    0 < sarea O D Z ∧ sarea O F Y < 0 := by
  have hA := S.anchors
  have ⟨hy,hy'⟩ := S.toLowerFrame.corner_legs 0
  have ⟨hz,hz'⟩ := S.toLowerFrame.corner_legs 1
  have hr := S.fan.2.1
  have hx : 0 < Y.1 := by
    have hp : 0 < h*Y.1 := by simpa [sarea] using S.lowerY.2.2
    exact pos_of_mul_pos_right hp (hA.1.trans_le hA.2.1).le
  have hypos : 0 < Z.1 := by
    have hp : 0 < h*Z.1 := by simpa [sarea] using S.lowerZ.2.2
    exact pos_of_mul_pos_right hp (hA.1.trans_le hA.2.1).le
  have hcd {T : Point} (ht : InTriangle T O C H) : 0 < sarea C D T := (lower_extra_signs hA ht).2.2.1
  have hhf {T : Point} (ht : InTriangle T O C H) : 0 < sarea F H T := by
    rw [sarea_swap₁₂ H F T,neg_pos]
    exact (lower_extra_signs hA ht).2.1
  constructor
  · by_contra! hneg
    have hn : sarea O D Z ≠ 0 := S.toLowerFrame.nonzero (i := 0) (j := 3) (k := 6) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hdz : sarea O D Z < 0 := lt_of_le_of_ne hneg hn
    have hzd : 0 < sarea O Z D := by rw [sarea_swap₂₃ O D Z,neg_pos]; exact hdz
    have hyd := ray_trans hx hypos.le (by norm_num : 0 ≤ D.1) hr hzd
    have YI : InTriangle Y O C D := ⟨hy',hcd S.lowerY,by rw [sarea_cycle Y D O,sarea_cycle O Y D]; exact hyd⟩
    have ZI : InTriangle Z O C D := ⟨hz',hcd S.lowerZ,by rw [sarea_cycle Z D O,sarea_cycle O Z D]; exact hzd⟩
    have hm := S.toLowerFrame.selection [0,2,3,5,6] (by decide) (by decide) (by decide)
    have he : atLabels V [0,2,3,5,6] = ![O,C,D,Y,Z] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have h := ThresholdCosts.triangle_two (Or.inl YI) (Or.inl ZI) hm
    rw [abs_of_pos (inTri_pos YI)] at h
    simp only [sarea] at h
    nlinarith only [h,hd,mul_nonneg hA.1.le (sub_nonneg.mpr hA.2.2.2.2.2.le)]
  · by_contra! hneg
    have hn : sarea O F Y ≠ 0 := S.toLowerFrame.nonzero (i := 0) (j := 4) (k := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hfy : 0 < sarea O F Y := lt_of_le_of_ne hneg (Ne.symm hn)
    have hfz := ray_trans hA.2.2.2.1 hx.le hypos.le hfy hr
    have YI : InTriangle Y H O F := ⟨by rw [sarea_swap₁₂ O H Y,neg_pos]; exact hy,hfy,hhf S.lowerY⟩
    have ZI : InTriangle Z H O F := ⟨by rw [sarea_swap₁₂ O H Z,neg_pos]; exact hz,hfz,hhf S.lowerZ⟩
    have hm := S.toLowerFrame.selection [1,0,4,5,6] (by decide) (by decide) (by decide)
    have he : atLabels V [1,0,4,5,6] = ![H,O,F,Y,Z] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have h := ThresholdCosts.triangle_two (Or.inl YI) (Or.inl ZI) hm
    rw [abs_of_pos (inTri_pos YI)] at h
    simp only [sarea] at h
    nlinarith only [h,hf,mul_nonneg hA.2.2.2.1.le (sub_nonneg.mpr hA.2.2.1.le)]

end

def lowerSigns : List SFact :=
  [Bracket.fact (0,1,2) false,
   Bracket.fact (0,1,3) false,
   Bracket.fact (0,1,4) false,
   Bracket.fact (0,2,3) true,
   Bracket.fact (0,2,4) true,
   Bracket.fact (0,3,4) true,
   Bracket.fact (1,2,3) true,
   Bracket.fact (1,2,4) true,
   Bracket.fact (1,3,4) true,
   Bracket.fact (2,3,4) true,
   Bracket.fact (0,5,6) true,
   Bracket.fact (1,5,6) false,
   Bracket.fact (0,7,8) true,
   Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) true,
   Bracket.fact (0,3,6) true,
   Bracket.fact (0,4,5) false,
   Bracket.fact (0,1,5) false,
   Bracket.fact (0,2,5) true,
   Bracket.fact (1,2,5) false,
   Bracket.fact (1,4,5) false,
   Bracket.fact (2,3,5) true,
   Bracket.fact (3,4,5) true,
   Bracket.fact (1,3,5) false,
   Bracket.fact (2,4,5) true,
   Bracket.fact (0,1,6) false,
   Bracket.fact (0,2,6) true,
   Bracket.fact (1,2,6) false,
   Bracket.fact (1,4,6) false,
   Bracket.fact (2,3,6) true,
   Bracket.fact (3,4,6) true,
   Bracket.fact (1,3,6) false,
   Bracket.fact (2,4,6) true]

def sharedUpperSigns (j : ℕ) : List SFact :=
  [Bracket.fact (0,1,j) false, Bracket.fact (0,2,j) true, Bracket.fact (1,2,j) true,
   Bracket.fact (1,4,j) false, Bracket.fact (2,3,j) true,
   Bracket.fact (1,5,j) true, Bracket.fact (2,5,j) false, Bracket.fact (1,6,j) true,
   Bracket.fact (2,6,j) false]

def topSigns (j : ℕ) : List SFact :=
  [Bracket.fact (3,4,j) false, Bracket.fact (0,3,j) true, Bracket.fact (0,4,j) false,
   Bracket.fact (1,3,j) true, Bracket.fact (2,4,j) false,
   Bracket.fact (3,5,j) false, Bracket.fact (4,5,j) true, Bracket.fact (3,6,j) false,
   Bracket.fact (4,6,j) true]

def upperSigns (m i : Fin 3) : List SFact :=
  sharedUpperSigns (7+i.val) ++
    if i = m then [Bracket.fact (3,4,7+i.val) true] else topSigns (7+i.val)

def initial (m : Fin 3) : List SFact :=
  lowerSigns ++ upperSigns m 0 ++ upperSigns m 1 ++ upperSigns m 2

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "H" => ((0,h) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.lower_signs (S : Core h c d f Y Z P Q R m) :
    AllHold (SFact.Holds V) lowerSigns := by
  have a := anchorSigns S.anchors
  have hd : d < 694/1000 := S.anchor_upper.1.trans_lt (by norm_num)
  have hf : f < 694/1000 := S.anchor_upper.2.trans_lt (by norm_num)
  obtain ⟨rayD,rayF⟩ := S.diagonal_rays hd hf
  have hHYZ : sarea H Y Z < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.fan.2.2
  obtain ⟨YHC,YHF,YCD,YDF,YHD,YCF⟩ := lower_extra_signs S.anchors S.lowerY
  obtain ⟨ZHC,ZHF,ZCD,ZDF,ZHD,ZCF⟩ := lower_extra_signs S.anchors S.lowerZ
  have legsY := S.toLowerFrame.corner_legs 0
  have legsZ := S.toLowerFrame.corner_legs 1
  intro t ht
  simp only [lowerSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro _ _ a.ohc
  · exact Bracket.fact_intro _ _ a.ohd
  · exact Bracket.fact_intro _ _ a.ohf
  · exact Bracket.fact_intro _ _ a.ocd
  · exact Bracket.fact_intro _ _ a.ocf
  · exact Bracket.fact_intro _ _ a.odf
  · exact Bracket.fact_intro _ _ a.hcd
  · exact Bracket.fact_intro _ _ a.hcf
  · exact Bracket.fact_intro _ _ a.hdf
  · exact Bracket.fact_intro _ _ a.cdf
  · exact Bracket.fact_intro _ _ S.fan.2.1
  · exact Bracket.fact_intro _ _ hHYZ
  · exact Bracket.fact_intro _ _ S.rayPQ
  · exact Bracket.fact_intro _ _ S.rayPR
  · exact Bracket.fact_intro _ _ S.rayQR
  · exact Bracket.fact_intro _ _ rayD
  · exact Bracket.fact_intro _ _ rayF
  · exact Bracket.fact_intro _ _ legsY.1
  · exact Bracket.fact_intro _ _ legsY.2
  · exact Bracket.fact_intro _ _ YHC
  · exact Bracket.fact_intro _ _ YHF
  · exact Bracket.fact_intro _ _ YCD
  · exact Bracket.fact_intro _ _ YDF
  · exact Bracket.fact_intro _ _ YHD
  · exact Bracket.fact_intro _ _ YCF
  · exact Bracket.fact_intro _ _ legsZ.1
  · exact Bracket.fact_intro _ _ legsZ.2
  · exact Bracket.fact_intro _ _ ZHC
  · exact Bracket.fact_intro _ _ ZHF
  · exact Bracket.fact_intro _ _ ZCD
  · exact Bracket.fact_intro _ _ ZDF
  · exact Bracket.fact_intro _ _ ZHD
  · exact Bracket.fact_intro _ _ ZCF

theorem Core.upper_signs (S : Core h c d f Y Z P Q R m) (i : Fin 3) :
    AllHold (SFact.Holds V) (upperSigns m i) := by
  let T := (![P,Q,R] : Fin 3 → Point) i
  let j := 7+i.val
  have eT : V (7+i.val) = T := by fin_cases i <;> rfl
  have ts := S.upper_square i
  have hlegs : sarea (0,0) H T < 0 ∧ 0 < sarea (0,0) (c,0) T := by
    fin_cases i
    exacts [S.toLowerFrame.corner_legs 2,S.toLowerFrame.corner_legs 3,S.toLowerFrame.corner_legs 4]
  have shared (hhc : 0 < sarea H (c,0) T) (hcd : 0 < sarea (c,0) (1,d) T)
      (hfh : 0 < sarea F H T) : AllHold (SFact.Holds V) (sharedUpperSigns j) := by
    have hHF : sarea H F T < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact hfh
    have crossY := lower_upper_signs S.anchors S.lowerY ts hhc
    have crossZ := lower_upper_signs S.anchors S.lowerZ ts hhc
    intro t ht
    simp only [sharedUpperSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hlegs.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hlegs.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hhc)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hHF)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hcd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.2)

  by_cases ee : i = m
  · subst m
    have hC := S.central_mem
    rw [upperSigns,ite_eq_left rfl]
    refine (shared hC.1 hC.2.1 hC.2.2.2).append ?_
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hC.2.2.1)
  · have e := top_edges S.anchors ts (S.top_mem ee)
    rw [upperSigns,ite_eq_right ee]
    refine (shared e.hc e.cd e.fh).append ?_
    have crossY := top_through_y S.anchors S.lowerY ts e
    have crossZ := top_through_y S.anchors S.lowerZ ts e
    intro t ht
    simp only [topSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.df)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.od)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.of_line)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.1)

theorem Core.initial_signs (S : Core h c d f Y Z P Q R m) :
    AllHold (SFact.Holds V) (initial m) :=
  (((S.lower_signs.append (S.upper_signs 0)).append (S.upper_signs 1)).append (S.upper_signs 2))

end

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
