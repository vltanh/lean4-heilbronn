module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmpp
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.ScalarBounds
/-! The fixed sign and coordinate row `rmpp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X


def scalarSigns : List SFact :=
  [Bracket.fact (3,7,6) true, Bracket.fact (7,9,6) false, Bracket.fact (7,8,6) false, Bracket.fact (0,4,6) true,
    Bracket.fact (9,0,6) false, Bracket.fact (8,0,6) false, Bracket.fact (1,6,7) true, Bracket.fact (5,6,7) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,7) false, Bracket.fact (3,6,9) false,
    Bracket.fact (3,6,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (7,9,1) false,
    Bracket.fact (7,9,5) false, Bracket.fact (7,9,3) false, Bracket.fact (7,9,2) false, Bracket.fact (7,9,0) false,
    Bracket.fact (7,8,9) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) false, Bracket.fact (7,8,3) false,
    Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (0,5,6) false, Bracket.fact (6,8,9) false,
    Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true,
    Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true,
    Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true,
    Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true,
    Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true,
    Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true,
    Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) false,
    Bracket.fact (0,2,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false, Bracket.fact (2,3,7) true,
    Bracket.fact (2,1,7) false, Bracket.fact (3,1,7) false, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true,
    Bracket.fact (0,1,8) false, Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false, Bracket.fact (3,1,8) false,
    Bracket.fact (0,2,9) true, Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false, Bracket.fact (2,3,9) true,
    Bracket.fact (2,1,9) false, Bracket.fact (3,1,9) false, Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true,
    Bracket.fact (5,1,6) true, Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true, Bracket.fact (5,1,8) true,
    Bracket.fact (4,5,9) true, Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true, Bracket.fact (4,5,7) false,
    Bracket.fact (4,1,7) false, Bracket.fact (5,1,7) true, Bracket.fact (0,4,7) true, Bracket.fact (0,5,7) false,
    Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (3,4,7) true, Bracket.fact (3,5,7) false,
    Bracket.fact (3,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,4,8) false, Bracket.fact (0,5,8) false,
    Bracket.fact (2,4,8) false, Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false, Bracket.fact (3,5,8) false,
    Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false, Bracket.fact (2,5,9) false,
    Bracket.fact (3,4,9) false, Bracket.fact (3,5,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true,
    Bracket.fact (2,8,9) true, Bracket.fact (4,7,8) true, Bracket.fact (4,7,9) true]

theorem scalarSigns_eq : refinedSigns = scalarSigns := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hbox := refined p (signs_hold p ha)
  have hs : AllHold (SFact.Holds W) scalarSigns := scalarSigns_eq ▸ refinedSigns_hold p hbox ha
  have hlo_AEQ : (279/1000) ≤ (sarea (V 0) (V 4) (V 7)) := by
    have hb := p.one_cost 0 4 7 6 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APQ : (93/1000) ≤ (sarea (V 0) (V 6) (V 7)) := by
    have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APR : (279/1000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    have hb := p.one_cost 0 8 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AQR : (347/500) ≤ (-(sarea (V 0) (V 7) (V 8))) := by
    have hb := p.two_cost 0 8 7 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ARS : (93/1000) ≤ (sarea (V 0) (V 8) (V 9)) := by
    have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CPQ : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 7))) := by
    have hb := p.signed_clearance 3 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CPR : (279/1000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hb := p.one_cost 3 8 6 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CQR : (279/1000) ≤ (-(sarea (V 3) (V 7) (V 8))) := by
    have hb := p.one_cost 3 8 7 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EPQ : (93/1000) ≤ (-(sarea (V 4) (V 6) (V 7))) := by
    have hb := p.signed_clearance 4 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PRS : (93/1000) ≤ (-(sarea (V 6) (V 8) (V 9))) := by
    have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACQ : (sarea (V 0) (V 3) (V 7)) ≤ (353617947/500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 7 true
      [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((353617947/500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APR : (-(sarea (V 0) (V 6) (V 8))) ≤ (578563/1000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 8 false
      [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((578563/1000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AQR : (-(sarea (V 0) (V 7) (V 8))) ≤ (49327/62500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 7 8 false
      [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((49327/62500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_QRS : (-(sarea (V 7) (V 8) (V 9))) ≤ (12673549051/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((12673549051/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hr0 : (-(sarea (V 0) (V 7) (V 8))) = (sarea (V 0) (V 6) (V 7)) + (-(sarea (V 0) (V 6) (V 8))) + (-(sarea (V 6) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr1 : (-(sarea (V 0) (V 7) (V 9))) = (sarea (V 0) (V 6) (V 7)) + (-(sarea (V 0) (V 6) (V 9))) + (-(sarea (V 6) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr2 : (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 0) (V 7) (V 9))) = (sarea (V 0) (V 6) (V 7))*(sarea (V 0) (V 8) (V 9)) + (-(sarea (V 0) (V 6) (V 9)))*(-(sarea (V 0) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr3 : (sarea (V 0) (V 3) (V 6))*(-(sarea (V 6) (V 7) (V 8))) = (sarea (V 0) (V 6) (V 7))*(-(sarea (V 3) (V 6) (V 8))) + (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 3) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr4 : (-(sarea (V 0) (V 6) (V 9)))*(-(sarea (V 6) (V 7) (V 8))) = (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) + (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr5 : (sarea (V 0) (V 3) (V 7))*(-(sarea (V 6) (V 7) (V 8))) = (sarea (V 0) (V 6) (V 7))*(-(sarea (V 3) (V 7) (V 8))) + (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 3) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr6 : (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 7) (V 8))) = (sarea (V 0) (V 6) (V 7))*(-(sarea (V 7) (V 8) (V 9))) + (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr7 : (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) = (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr8 : (-(sarea (V 0) (V 6) (V 9)))*(-(sarea (V 7) (V 8) (V 9))) = (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr9 : (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 0) (V 6) (V 7)) + 1*(sarea (V 0) (V 3) (V 7)) + -1*(-(sarea (V 3) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr10 : (0 : ℝ) + -1*(sarea (V 0) (V 6) (V 7)) + 1*(-(sarea (V 0) (V 7) (V 8))) + -1*(-(sarea (V 0) (V 6) (V 8))) + -1*(-(sarea (V 6) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr11 : (0 : ℝ) + -1*(sarea (V 0) (V 6) (V 7)) + 1*(-(sarea (V 0) (V 7) (V 9))) + -1*(-(sarea (V 0) (V 6) (V 9))) + -1*(-(sarea (V 6) (V 7) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr12 : (0 : ℝ) + 1*(-(sarea (V 0) (V 6) (V 8))) + -1*(sarea (V 0) (V 8) (V 9)) + -1*(-(sarea (V 0) (V 6) (V 9))) + -1*(-(sarea (V 6) (V 8) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr13 : (0 : ℝ) + 1*(-(sarea (V 0) (V 7) (V 8))) + -1*(sarea (V 0) (V 8) (V 9)) + -1*(-(sarea (V 0) (V 7) (V 9))) + -1*(-(sarea (V 7) (V 8) (V 9))) = 0 := by
    simp [sarea]; ring
  have hs10 : (-(sarea (V 6) (V 7) (V 8))) ≤ (26077/62500) := by
    linarith only [hr0, hhi_AQR, hlo_APQ, hlo_APR]
  have hs64 : (15547/125000) ≤ (sarea (V 0) (V 3) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_APQ hlo_CPR (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((279/1000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 3) (V 6) (V 7))) :=
      mul_le_mul hlo_APR hlo_CPQ (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs10 (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr3,hp0,hp1,hp2]
  have hs66 : (127947/1000000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 3) (V 7) (V 8))) :=
      mul_le_mul hlo_APQ hlo_CQR (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((347/500) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 3) (V 6) (V 7))) :=
      mul_le_mul hlo_AQR hlo_CPQ (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACQ (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr5,hp0,hp1,hp2]
  have hs84 : (66061/500000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((347/500) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_AQR hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(127947/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) :=
      mul_le_mul hlo_ARS hs66 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_APR (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr7,hp0,hp1,hp2]
  have hs98 : (38797/125000) ≤ (sarea (V 0) (V 3) (V 7)) := by
    linarith only [hr9, hs64, hlo_APQ, hlo_CPQ]
  have hs105 : (-(sarea (V 0) (V 6) (V 8))) ≤ (113657/200000) := by
    linarith only [hr10, hlo_APQ, hhi_AQR, hs66]
  have hs110 : (-(sarea (V 0) (V 7) (V 9))) ≤ (56411/100000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs84]
  have hs138 : (200369/500000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 0) (V 7) ((-38797/125000)) ((-279/1000)) ((-347/500)) ((-279/1000))
      (show sarea (V 0) (V 7) (V 3) ≤ (-38797/125000) from by norm_num [sarea] at hs98 ⊢; nlinarith only [hs98]) (show sarea (V 0) (V 7) (V 4) ≤ (-279/1000) from by norm_num [sarea] at hlo_AEQ ⊢; nlinarith only [hlo_AEQ]) (show sarea (V 0) (V 7) (V 8) ≤ (-347/500) from by norm_num [sarea] at hlo_AQR ⊢; nlinarith only [hlo_AQR])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 0) (V 7) (V 9) ≤ 3*(((-38797/125000))+((-279/1000))+((-347/500)))+2*((-279/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs158 : (102531/1000000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-127947/1000000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-127947/1000000) from by norm_num [sarea] at hs66 ⊢; nlinarith only [hs66])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-127947/1000000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs215 : (147921/1000000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(66061/500000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 7) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hs84 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((347/500) : ℝ)*(102531/1000000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_AQR hs158 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs110 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr6,hp0,hp1,hp2]
  have hs226 : (6889/50000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((347/500) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_AQR hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(147921/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) :=
      mul_le_mul hlo_ARS hs215 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs105 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr7,hp0,hp1,hp2]
  have hs229 : (46163/200000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((200369/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs138 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(102531/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs158 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs233 : (-(sarea (V 0) (V 6) (V 8))) ≤ (548311/1000000) := by
    linarith only [hr10, hlo_APQ, hhi_AQR, hs215]
  have hs241 : (-(sarea (V 0) (V 7) (V 9))) ≤ (139613/250000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs226]
  have hs263 : (53989/500000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-147921/1000000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-147921/1000000) from by norm_num [sarea] at hs215 ⊢; nlinarith only [hs215])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-147921/1000000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs266 : (431793/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs229, hs263]
  have hs311 : (157131/1000000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(6889/50000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 7) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hs226 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((347/500) : ℝ)*(53989/500000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_AQR hs263 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs241 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr6,hp0,hp1,hp2]
  have hs319 : (144361/1000000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((347/500) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_AQR hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(157131/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) :=
      mul_le_mul hlo_ARS hs311 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs233 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr7,hp0,hp1,hp2]
  have hs322 : (61889/250000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((431793/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs266 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(53989/500000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs263 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs338 : (-(sarea (V 0) (V 7) (V 9))) ≤ (551871/1000000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs319]
  have hs363 : (11049/100000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-157131/1000000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-157131/1000000) from by norm_num [sarea] at hs311 ⊢; nlinarith only [hs311])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-157131/1000000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs366 : (225523/500000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs322, hs363]
  have hs368 : (-(sarea (V 0) (V 6) (V 9))) ≤ (348381/1000000) := by
    linarith only [hr1, hs338, hlo_APQ, hs363]
  have hs412 : (20409/125000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(144361/1000000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 7) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hs319 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((347/500) : ℝ)*(11049/100000) ≤ (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_AQR hs363 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs338 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr6,hp0,hp1,hp2]
  have hs423 : (128769/500000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((225523/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs366 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(11049/100000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs363 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs424 : (149901/1000000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((225523/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs366 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(11049/100000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs363 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs368 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs438 : (221769/500000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs423, hlo_ARS, hlo_PRS]
  have hs443 : (-(sarea (V 0) (V 7) (V 9))) ≤ (546331/1000000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs424]
  have hs466 : (22433/200000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-20409/125000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-20409/125000) from by norm_num [sarea] at hs412 ⊢; nlinarith only [hs412])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-20409/125000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs469 : (462703/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs423, hs466]
  have hs471 : (-(sarea (V 0) (V 6) (V 9))) ≤ (170583/500000) := by
    linarith only [hr1, hs443, hlo_APQ, hs466]
  have hs503 : (171173/1000000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((221769/500000) : ℝ)*(22433/200000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs438 hs466 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs471 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs531 : (263653/1000000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((462703/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs469 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(22433/200000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs466 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs532 : (31341/200000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((462703/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs469 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(22433/200000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs466 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs471 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs548 : (449653/1000000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs531, hlo_ARS, hlo_PRS]
  have hs553 : (-(sarea (V 0) (V 7) (V 9))) ≤ (539527/1000000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs532]
  have hs585 : (114319/1000000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-171173/1000000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-171173/1000000) from by norm_num [sarea] at hs503 ⊢; nlinarith only [hs503])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-171173/1000000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs588 : (117743/250000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs531, hs585]
  have hs590 : (-(sarea (V 0) (V 6) (V 9))) ≤ (20763/62500) := by
    linarith only [hr1, hs553, hlo_APQ, hs585]
  have hs625 : (5649/31250) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((449653/1000000) : ℝ)*(114319/1000000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs548 hs585 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs590 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs654 : (268433/1000000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((117743/250000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs588 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(114319/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs585 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs655 : (163849/1000000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((117743/250000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs588 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(114319/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs585 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs590 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs675 : (454433/1000000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs654, hlo_ARS, hlo_PRS]
  have hs680 : (-(sarea (V 0) (V 7) (V 9))) ≤ (532383/1000000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs655]
  have hs711 : (14617/125000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-5649/31250)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-5649/31250) from by norm_num [sarea] at hs625 ⊢; nlinarith only [hs625])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-5649/31250)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs714 : (478369/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs654, hs711]
  have hs716 : (-(sarea (V 0) (V 6) (V 9))) ≤ (322447/1000000) := by
    linarith only [hr1, hs680, hlo_APQ, hs711]
  have hs750 : (191623/1000000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((454433/1000000) : ℝ)*(14617/125000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs675 hs711 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs716 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs788 : (136513/500000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((478369/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs714 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(14617/125000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs711 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs789 : (171697/1000000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((478369/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs714 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(14617/125000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs711 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs716 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs812 : (229513/500000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs788, hlo_ARS, hlo_PRS]
  have hs817 : (-(sarea (V 0) (V 7) (V 9))) ≤ (104907/200000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs789]
  have hs849 : (119897/1000000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-191623/1000000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-191623/1000000) from by norm_num [sarea] at hs750 ⊢; nlinarith only [hs750])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-191623/1000000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs852 : (485923/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs788, hs849]
  have hs854 : (-(sarea (V 0) (V 6) (V 9))) ≤ (155819/500000) := by
    linarith only [hr1, hs817, hlo_APQ, hs849]
  have hs892 : (40871/200000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((229513/500000) : ℝ)*(119897/1000000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs812 hs849 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs854 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs939 : (34731/125000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((485923/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs852 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(119897/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs849 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_QRS (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs940 : (18079/100000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((485923/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs852 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(119897/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs849 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs854 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs970 : (57981/125000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs939, hlo_ARS, hlo_PRS]
  have hs975 : (-(sarea (V 0) (V 7) (V 9))) ≤ (257721/500000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs940]
  have hs1011 : (123369/1000000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-40871/200000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-40871/200000) from by norm_num [sarea] at hs892 ⊢; nlinarith only [hs892])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-40871/200000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs1014 : (-(sarea (V 6) (V 7) (V 8))) ≤ (3631/15625) := by
    linarith only [hr0, hhi_AQR, hlo_APQ, hs970]
  have hs1015 : (494217/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs939, hs1011]
  have hs1017 : (-(sarea (V 0) (V 6) (V 9))) ≤ (299073/1000000) := by
    linarith only [hr1, hs975, hlo_APQ, hs1011]
  have hs1069 : (70867/250000) ≤ (-(sarea (V 0) (V 6) (V 9))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((57981/125000) : ℝ)*(123369/1000000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs970 hs1011 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs1014 (show 0 ≤ (-(sarea (V 0) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs1070 : (110129/500000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 7))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hlo_APQ hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((57981/125000) : ℝ)*(123369/1000000) ≤ (-(sarea (V 0) (V 6) (V 8)))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hs970 hs1011 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs1017 (show 0 ≤ (-(sarea (V 6) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr4,hp0,hp1,hp2]
  have hs1133 : (38409/200000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : ((494217/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 7) (V 9)))*(-(sarea (V 6) (V 8) (V 9))) :=
      mul_le_mul hs1015 hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 7) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(123369/1000000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 9))) :=
      mul_le_mul hlo_ARS hs1011 (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs1017 (show 0 ≤ (-(sarea (V 7) (V 8) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs1168 : (499837/1000000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr11, hlo_APQ, hs1069, hs1011]
  have hs1169 : (117367/250000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    linarith only [hr12, hs1069, hlo_ARS, hlo_PRS]
  have hs1173 : (sarea (V 0) (V 8) (V 9)) ≤ (1947/20000) := by
    linarith only [hr13, hhi_AQR, hs1168, hs1133]
  have hs1174 : (-(sarea (V 0) (V 7) (V 9))) ≤ (504187/1000000) := by
    linarith only [hr13, hhi_AQR, hlo_ARS, hs1133]
  have hs1212 : (63853/500000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hv := p.barycentric_upper (V 6) (V 7) ((-93/1000)) ((-93/1000)) ((-110129/500000)) ((-93/1000))
      (show sarea (V 6) (V 7) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_CPQ ⊢; nlinarith only [hlo_CPQ]) (show sarea (V 6) (V 7) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_EPQ ⊢; nlinarith only [hlo_EPQ]) (show sarea (V 6) (V 7) (V 8) ≤ (-110129/500000) from by norm_num [sarea] at hs1070 ⊢; nlinarith only [hs1070])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 6) (V 7) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-110129/500000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs1218 : (252087/500000) ≤ (-(sarea (V 0) (V 7) (V 9))) := by
    linarith only [hr1, hlo_APQ, hs1069, hs1212]
  have hs1219 : (sarea (V 0) (V 6) (V 7)) ≤ (93013/1000000) := by
    linarith only [hr1, hs1174, hs1069, hs1212]
  have hs1220 : (-(sarea (V 0) (V 6) (V 9))) ≤ (283481/1000000) := by
    linarith only [hr1, hs1174, hlo_APQ, hs1212]
  have hs1259 : (-(sarea (V 0) (V 6) (V 8))) ≤ (11543/25000) := by
    have hp0 : (sarea (V 0) (V 6) (V 7))*(sarea (V 0) (V 8) (V 9)) ≤ ((93013/1000000) : ℝ)*(1947/20000) :=
      mul_le_mul hs1219 hs1173 (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : (-(sarea (V 0) (V 6) (V 9)))*(-(sarea (V 0) (V 7) (V 8))) ≤ ((283481/1000000) : ℝ)*(49327/62500) :=
      mul_le_mul hs1220 hhi_AQR (show 0 ≤ (-(sarea (V 0) (V 7) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp2 := mul_le_mul_of_nonneg_right hs1218 (show 0 ≤ (-(sarea (V 0) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr2,hp0,hp1,hp2]
  linarith only [hs1169, hs1259]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpp
