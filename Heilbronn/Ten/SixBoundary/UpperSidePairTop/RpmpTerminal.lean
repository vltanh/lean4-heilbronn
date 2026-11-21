module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rpmp
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.ScalarBounds
/-! The fixed sign and coordinate row `rpmp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmp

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
  [Bracket.fact (2,5,6) false, Bracket.fact (8,0,9) false, Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false,
    Bracket.fact (1,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,7) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,7) false, Bracket.fact (3,6,7) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false,
    Bracket.fact (0,6,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) true, Bracket.fact (7,9,1) false,
    Bracket.fact (7,9,5) false, Bracket.fact (7,9,3) false, Bracket.fact (7,9,2) false, Bracket.fact (7,9,0) false,
    Bracket.fact (7,8,9) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) false, Bracket.fact (7,8,3) false,
    Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (0,5,6) false, Bracket.fact (2,6,7) false,
    Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true,
    Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true,
    Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true,
    Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true,
    Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true,
    Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false,
    Bracket.fact (3,1,6) false, Bracket.fact (0,2,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false,
    Bracket.fact (2,3,7) true, Bracket.fact (2,1,7) false, Bracket.fact (3,1,7) false, Bracket.fact (0,2,8) true,
    Bracket.fact (0,3,8) true, Bracket.fact (0,1,8) false, Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false,
    Bracket.fact (3,1,8) false, Bracket.fact (0,2,9) true, Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false,
    Bracket.fact (2,3,9) true, Bracket.fact (2,1,9) false, Bracket.fact (3,1,9) false, Bracket.fact (4,5,6) true,
    Bracket.fact (4,1,6) true, Bracket.fact (5,1,6) true, Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true,
    Bracket.fact (5,1,8) true, Bracket.fact (4,5,9) true, Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true,
    Bracket.fact (4,5,7) false, Bracket.fact (4,1,7) false, Bracket.fact (5,1,7) true, Bracket.fact (0,4,7) true,
    Bracket.fact (0,5,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (3,4,7) true,
    Bracket.fact (3,5,7) false, Bracket.fact (3,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,4,8) false,
    Bracket.fact (0,5,8) false, Bracket.fact (2,4,8) false, Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false,
    Bracket.fact (3,5,8) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false,
    Bracket.fact (2,5,9) false, Bracket.fact (3,4,9) false, Bracket.fact (3,5,9) false, Bracket.fact (4,8,9) false,
    Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (4,7,8) true, Bracket.fact (4,7,9) true]

theorem scalarSigns_eq : refinedSigns = scalarSigns := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hbox := refined p (signs_hold p ha)
  have hs : AllHold (SFact.Holds W) scalarSigns := scalarSigns_eq ▸ refinedSigns_hold p hbox ha
  have hlo_AFQ : (279/1000) ≤ (-(sarea (V 0) (V 5) (V 7))) := by
    have hb := p.one_cost 0 7 5 6 (by decide) (triangleTests_sound (a := 0) (b := 7) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CFH : (279/1000) ≤ (sarea (V 3) (V 5) (V 1)) := by
    have hb := p.one_cost 3 5 1 6 (by decide) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACF : (sarea (V 0) (V 3) (V 5)) ≤ (260171466849/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 5 true
      [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((260171466849/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_FHQ : (93/1000) ≤ (sarea (V 5) (V 1) (V 7)) := by
    have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFH : (93/1000) ≤ (sarea (V 0) (V 5) (V 1)) := by
    have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CFQ : (-(sarea (V 3) (V 5) (V 7))) ≤ (658427/1000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 7 false
      [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((658427/1000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BEQ : (93/1000) ≤ (sarea (V 2) (V 4) (V 7)) := by
    have hb := p.signed_clearance 2 4 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_FQR : (-(sarea (V 5) (V 7) (V 8))) ≤ (511606338551/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 7 8 false
      [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((511606338551/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BFQ : (279/1000) ≤ (-(sarea (V 2) (V 5) (V 7))) := by
    have hb := p.one_cost 2 7 5 6 (by decide) (triangleTests_sound (a := 2) (b := 7) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EQR : (93/1000) ≤ (sarea (V 4) (V 7) (V 8)) := by
    have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BQR : (279/1000) ≤ (-(sarea (V 2) (V 7) (V 8))) := by
    have hb := p.one_cost 2 8 7 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFQ : (93/1000) ≤ (-(sarea (V 4) (V 5) (V 7))) := by
    have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABR : (93/1000) ≤ (sarea (V 0) (V 2) (V 8)) := by
    have hb := p.signed_clearance 0 2 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCF : (sarea (V 2) (V 3) (V 5)) ≤ (104189/250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 5 true
      [(1,[2]), (-1,[1])] ((104189/250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ABC : (93/1000) ≤ (sarea (V 0) (V 2) (V 3)) := by
    have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BFR : (279/1000) ≤ (-(sarea (V 2) (V 5) (V 8))) := by
    have hb := p.one_cost 2 8 5 6 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABF : (93/1000) ≤ (sarea (V 0) (V 2) (V 5)) := by
    have hb := p.signed_clearance 0 2 5 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,5)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCR : (93/1000) ≤ (sarea (V 2) (V 3) (V 8)) := by
    have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CRS : (93/1000) ≤ (sarea (V 3) (V 8) (V 9)) := by
    have hb := p.signed_clearance 3 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_PQR : (-(sarea (V 6) (V 7) (V 8))) ≤ (318205581949/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 7 8 false
      [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10])] ((318205581949/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CPR : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hb := p.signed_clearance 3 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_QRS : (93/1000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hb := p.signed_clearance 7 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CQR : (279/1000) ≤ (-(sarea (V 3) (V 7) (V 8))) := by
    have hb := p.one_cost 3 8 7 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PRS : (93/1000) ≤ (sarea (V 6) (V 8) (V 9)) := by
    have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BRS : (93/1000) ≤ (sarea (V 2) (V 8) (V 9)) := by
    have hb := p.signed_clearance 2 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BPR : (93/1000) ≤ (-(sarea (V 2) (V 6) (V 8))) := by
    have hb := p.signed_clearance 2 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EFR : (sarea (V 4) (V 5) (V 8)) ≤ (499621167/976562500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 8 true
      [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((499621167/976562500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EPQ : (93/1000) ≤ (-(sarea (V 4) (V 6) (V 7))) := by
    have hb := p.signed_clearance 4 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFP : (93/1000) ≤ (sarea (V 4) (V 5) (V 6)) := by
    have hb := p.signed_clearance 4 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EPR : (279/1000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    have hb := p.one_cost 4 6 8 9 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EPR : (sarea (V 4) (V 6) (V 8)) ≤ (425527857/781250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 8 true
      [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((425527857/781250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CER : (279/1000) ≤ (-(sarea (V 3) (V 4) (V 8))) := by
    have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ERS : (93/1000) ≤ (-(sarea (V 4) (V 8) (V 9))) := by
    have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BES : (-(sarea (V 2) (V 4) (V 9))) ≤ (299832621039/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 9 false
      [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((299832621039/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BCS : (93/1000) ≤ (sarea (V 2) (V 3) (V 9)) := by
    have hb := p.signed_clearance 2 3 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CES : (93/1000) ≤ (-(sarea (V 3) (V 4) (V 9))) := by
    have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CQR : (-(sarea (V 3) (V 7) (V 8))) ≤ (255913962961/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((255913962961/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BCE : (93/1000) ≤ (sarea (V 2) (V 3) (V 4)) := by
    have hb := p.signed_clearance 2 3 4 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BFR : (-(sarea (V 2) (V 5) (V 8))) ≤ (841150636101/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 8 false
      [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((841150636101/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BER : (-(sarea (V 2) (V 4) (V 8))) ≤ (425527857/781250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((425527857/781250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BEF : (279/1000) ≤ (sarea (V 2) (V 4) (V 5)) := by
    have hb := p.one_cost 2 4 5 6 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACQ : (93/1000) ≤ (sarea (V 0) (V 3) (V 7)) := by
    have hb := p.signed_clearance 0 3 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AFR : (-(sarea (V 0) (V 5) (V 8))) ≤ (31081306933/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 8 false
      [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((31081306933/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AQR : (-(sarea (V 0) (V 7) (V 8))) ≤ (31080817377/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 7 8 false
      [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((31080817377/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACR : (sarea (V 0) (V 3) (V 8)) ≤ (372348803117/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((372348803117/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AFQ : (-(sarea (V 0) (V 5) (V 7))) ≤ (520310606151/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 7 false
      [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((520310606151/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFQ : (93/1000) ≤ (-(sarea (V 3) (V 5) (V 7))) := by
    have hb := p.signed_clearance 3 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CFR : (-(sarea (V 3) (V 5) (V 8))) ≤ (20268413903/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((20268413903/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFR : (93/1000) ≤ (-(sarea (V 3) (V 5) (V 8))) := by
    have hb := p.signed_clearance 3 5 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFR : (93/1000) ≤ (sarea (V 4) (V 5) (V 8)) := by
    have hb := p.signed_clearance 4 5 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CER : (-(sarea (V 3) (V 4) (V 8))) ≤ (341/1000) := by
    have hb := p.outer_ceiling
    change sarea (V 4) (V 3) (V 8) < 341/1000 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AQR : (279/1000) ≤ (-(sarea (V 0) (V 7) (V 8))) := by
    have hb := p.one_cost 0 8 7 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABR : (sarea (V 0) (V 2) (V 8)) ≤ (38230165217/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((38230165217/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BQR : (-(sarea (V 2) (V 7) (V 8))) ≤ (731986012329/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 7 8 false
      [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((731986012329/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCH : (sarea (V 2) (V 3) (V 1)) ≤ (1816951971/5000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 1 true
      [(1,[2, 5]), (-1,[1, 5])] ((1816951971/5000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BFH : (93/1000) ≤ (sarea (V 2) (V 5) (V 1)) := by
    have hb := p.signed_clearance 2 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABH : (93/1000) ≤ (sarea (V 0) (V 2) (V 1)) := by
    have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCF : (279/1000) ≤ (sarea (V 2) (V 3) (V 5)) := by
    have hb := p.one_cost 2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABQ : (93/1000) ≤ (sarea (V 0) (V 2) (V 7)) := by
    have hb := p.signed_clearance 0 2 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BHQ : (279/1000) ≤ (-(sarea (V 2) (V 1) (V 7))) := by
    have hb := p.one_cost 2 7 1 6 (by decide) (triangleTests_sound (a := 2) (b := 7) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCQ : (93/1000) ≤ (sarea (V 2) (V 3) (V 7)) := by
    have hb := p.signed_clearance 2 3 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACH : (sarea (V 0) (V 3) (V 1)) ≤ (45432891681/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 1 true
      [(1,[2, 5]), (-1,[0, 2])] ((45432891681/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AHQ : (279/1000) ≤ (-(sarea (V 0) (V 1) (V 7))) := by
    have hb := p.one_cost 0 7 1 6 (by decide) (triangleTests_sound (a := 0) (b := 7) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFP : (93/1000) ≤ (-(sarea (V 0) (V 5) (V 6))) := by
    have hb := p.signed_clearance 0 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CFP : (93/1000) ≤ (sarea (V 3) (V 5) (V 6)) := by
    have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACF : (279/1000) ≤ (sarea (V 0) (V 3) (V 5)) := by
    have hb := p.one_cost 0 3 5 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BFP : (93/1000) ≤ (-(sarea (V 2) (V 5) (V 6))) := by
    have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FPQ : (93/1000) ≤ (sarea (V 5) (V 6) (V 7)) := by
    have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHP : (93/1000) ≤ (sarea (V 5) (V 1) (V 6)) := by
    have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CEF : (93/1000) ≤ (sarea (V 3) (V 4) (V 5)) := by
    have hb := p.signed_clearance 3 4 5 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCE : (sarea (V 2) (V 3) (V 4)) ≤ (89473658207/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 4 true
      [(1,[2, 3]), (-1,[1, 3])] ((89473658207/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BEF : (sarea (V 2) (V 4) (V 5)) ≤ (32007415869/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 5 true
      [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((32007415869/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_APQ : (93/1000) ≤ (-(sarea (V 0) (V 6) (V 7))) := by
    have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BEP : (sarea (V 2) (V 4) (V 6)) ≤ (65505857753/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 6 true
      [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((65505857753/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BER : (279/1000) ≤ (-(sarea (V 2) (V 4) (V 8))) := by
    have hb := p.one_cost 2 8 4 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AFP : (-(sarea (V 0) (V 5) (V 6))) ≤ (252084989897/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 6 false
      [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((252084989897/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFP : (sarea (V 3) (V 5) (V 6)) ≤ (336497797661/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 6 true
      [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((336497797661/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APQ : (-(sarea (V 0) (V 6) (V 7))) ≤ (22601408139/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 7 false
      [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((22601408139/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FPQ : (sarea (V 5) (V 6) (V 7)) ≤ (11391036951/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 6 7 true
      [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8])] ((11391036951/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BES : (93/1000) ≤ (-(sarea (V 2) (V 4) (V 9))) := by
    have hb := p.signed_clearance 2 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BRS : (sarea (V 2) (V 8) (V 9)) ≤ (33491845647/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 8 9 true
      [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((33491845647/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ERS : (-(sarea (V 4) (V 8) (V 9))) ≤ (277441719/1953125000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 8 9 false
      [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((277441719/1953125000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CES : (-(sarea (V 3) (V 4) (V 9))) ≤ (31/200) := by
    have hb := p.fan_ceiling.2.2
    change sarea (V 4) (V 3) (V 9) ≤ 31/200 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CRS : (sarea (V 3) (V 8) (V 9)) ≤ (31/200) := by
    have hb := p.fan_ceiling.1
    change sarea (V 3) (V 8) (V 9) ≤ 31/200 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CFH : (sarea (V 3) (V 5) (V 1)) ≤ (25987674483/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((25987674483/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CHP : (93/1000) ≤ (-(sarea (V 3) (V 1) (V 6))) := by
    have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CHP : (-(sarea (V 3) (V 1) (V 6))) ≤ (291587133343/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 6 false
      [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((291587133343/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHP : (sarea (V 5) (V 1) (V 6)) ≤ (210744753181/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 6 true
      [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((210744753181/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABC : (sarea (V 0) (V 2) (V 3)) ≤ (8071209263/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 3 true
      [(-1,[0, 1]), (1,[0, 2])] ((8071209263/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABF : (sarea (V 0) (V 2) (V 5)) ≤ (26549880619/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((26549880619/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABQ : (sarea (V 0) (V 2) (V 7)) ≤ (91021329611/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 7 true
      [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((91021329611/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACQ : (sarea (V 0) (V 3) (V 7)) ≤ (17017017777/25000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 7 true
      [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((17017017777/25000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCQ : (sarea (V 2) (V 3) (V 7)) ≤ (104189/250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 7 true
      [(1,[2, 9]), (-1,[1, 9])] ((104189/250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ACR : (93/1000) ≤ (sarea (V 0) (V 3) (V 8)) := by
    have hb := p.signed_clearance 0 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCR : (sarea (V 2) (V 3) (V 8)) ≤ (279/2000) := by
    have hb := p.bottom_ear_ceiling
    norm_num [sixConfig,nConfig,sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BFP : (-(sarea (V 2) (V 5) (V 6))) ≤ (212127878107/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 6 false
      [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((212127878107/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BFQ : (-(sarea (V 2) (V 5) (V 7))) ≤ (26450886287/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 7 false
      [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((26450886287/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABH : (sarea (V 0) (V 2) (V 1)) ≤ (31128871667/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 1 true
      [(1,[1, 5]), (-1,[0, 1])] ((31128871667/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AHQ : (-(sarea (V 0) (V 1) (V 7))) ≤ (70698643509/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 7 false
      [(1,[5, 8]), (-1,[0, 8])] ((70698643509/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BHQ : (-(sarea (V 2) (V 1) (V 7))) ≤ (15689339887/20000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 1 7 false
      [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((15689339887/20000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ACH : (93/1000) ≤ (sarea (V 0) (V 3) (V 1)) := by
    have hb := p.signed_clearance 0 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AFH : (sarea (V 0) (V 5) (V 1)) ≤ (2478971913/10000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((2478971913/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AFR : (279/1000) ≤ (-(sarea (V 0) (V 5) (V 8))) := by
    have hb := p.one_cost 0 8 5 6 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_FHQ : (sarea (V 5) (V 1) (V 7)) ≤ (133767867261/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 7 true
      [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((133767867261/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BEQ : (sarea (V 2) (V 4) (V 7)) ≤ (16144332801/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 7 true
      [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((16144332801/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BCH : (93/1000) ≤ (sarea (V 2) (V 3) (V 1)) := by
    have hb := p.signed_clearance 2 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BFH : (sarea (V 2) (V 5) (V 1)) ≤ (3576309023/10000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 1 true
      [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((3576309023/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BPR : (-(sarea (V 2) (V 6) (V 8))) ≤ (65021119173/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 6 8 false
      [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((65021119173/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CPR : (-(sarea (V 3) (V 6) (V 8))) ≤ (106992327357/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 8 false
      [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((106992327357/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCS : (sarea (V 2) (V 3) (V 9)) ≤ (49758686809/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 9 true
      [(1,[2, 13]), (-1,[1, 13])] ((49758686809/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EFQ : (-(sarea (V 4) (V 5) (V 7))) ≤ (5002069919/40000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 7 false
      [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((5002069919/40000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BEP : (93/1000) ≤ (sarea (V 2) (V 4) (V 6)) := by
    have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EPQ : (-(sarea (V 4) (V 6) (V 7))) ≤ (67394457433/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 7 false
      [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8])] ((67394457433/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EQR : (sarea (V 4) (V 7) (V 8)) ≤ (391336171/1953125000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CEF : (sarea (V 3) (V 4) (V 5)) ≤ (378385071903/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 5 true
      [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((378385071903/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_FQR : (93/1000) ≤ (-(sarea (V 5) (V 7) (V 8))) := by
    have hb := p.signed_clearance 5 7 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PQR : (279/1000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hb := p.one_cost 6 8 7 9 (by decide) (triangleTests_sound (a := 6) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EQS : (93/1000) ≤ (sarea (V 4) (V 7) (V 9)) := by
    have hb := p.signed_clearance 4 7 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EQS : (sarea (V 4) (V 7) (V 9)) ≤ (179236395029/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_QRS : (-(sarea (V 7) (V 8) (V 9))) ≤ (77861333031/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((77861333031/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_PRS : (sarea (V 6) (V 8) (V 9)) ≤ (92401367373/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 8 9 true
      [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((92401367373/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EFP : (sarea (V 4) (V 5) (V 6)) ≤ (111376902807/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 6 true
      [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((111376902807/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hr0 : (sarea (V 0) (V 3) (V 5)) = (sarea (V 0) (V 3) (V 6)) + (-(sarea (V 0) (V 5) (V 6))) + (sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr4 : (-(sarea (V 0) (V 5) (V 7))) = (-(sarea (V 0) (V 5) (V 6))) + (-(sarea (V 0) (V 6) (V 7))) + (sarea (V 5) (V 6) (V 7)) := by
    simp [sarea]; ring
  have hr12 : (-(sarea (V 2) (V 4) (V 8))) = (-(sarea (V 2) (V 4) (V 9))) + (sarea (V 2) (V 8) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr19 : (-(sarea (V 3) (V 4) (V 8))) = (-(sarea (V 3) (V 4) (V 9))) + (sarea (V 3) (V 8) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr20 : (sarea (V 3) (V 5) (V 1)) = (sarea (V 3) (V 5) (V 6)) + (-(sarea (V 3) (V 1) (V 6))) + (sarea (V 5) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr37 : (sarea (V 0) (V 2) (V 7))*(sarea (V 0) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 0) (V 1) (V 7))) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 7)) := by
    simp [sarea]; ring
  have hr103 : (sarea (V 0) (V 3) (V 7))*(-(sarea (V 0) (V 5) (V 8))) = (sarea (V 0) (V 3) (V 5))*(-(sarea (V 0) (V 7) (V 8))) + (sarea (V 0) (V 3) (V 8))*(-(sarea (V 0) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr157 : (sarea (V 0) (V 2) (V 5))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(sarea (V 2) (V 5) (V 1)) + (sarea (V 0) (V 2) (V 1))*(sarea (V 2) (V 3) (V 5)) := by
    simp [sarea]; ring
  have hr160 : (sarea (V 0) (V 2) (V 8))*(sarea (V 2) (V 3) (V 5)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 2) (V 5) (V 8))) + (sarea (V 0) (V 2) (V 5))*(sarea (V 2) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr163 : (sarea (V 0) (V 2) (V 7))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 2) (V 1) (V 7))) + (sarea (V 0) (V 2) (V 1))*(sarea (V 2) (V 3) (V 7)) := by
    simp [sarea]; ring
  have hr210 : (sarea (V 2) (V 3) (V 4))*(-(sarea (V 2) (V 5) (V 8))) = (sarea (V 2) (V 3) (V 5))*(-(sarea (V 2) (V 4) (V 8))) + (sarea (V 2) (V 3) (V 8))*(sarea (V 2) (V 4) (V 5)) := by
    simp [sarea]; ring
  have hr247 : (sarea (V 2) (V 4) (V 5))*(-(sarea (V 2) (V 6) (V 8))) = (sarea (V 2) (V 4) (V 6))*(-(sarea (V 2) (V 5) (V 8))) + (-(sarea (V 2) (V 4) (V 8)))*(-(sarea (V 2) (V 5) (V 6))) := by
    simp [sarea]; ring
  have hr462 : (-(sarea (V 2) (V 4) (V 8)))*(sarea (V 3) (V 4) (V 5)) = (sarea (V 2) (V 3) (V 4))*(sarea (V 4) (V 5) (V 8)) + (sarea (V 2) (V 4) (V 5))*(-(sarea (V 3) (V 4) (V 8))) := by
    simp [sarea]; ring
  have hr520 : (sarea (V 4) (V 5) (V 8))*(-(sarea (V 4) (V 6) (V 7))) = (sarea (V 4) (V 5) (V 6))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 4) (V 5) (V 7)))*(sarea (V 4) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr531 : (-(sarea (V 0) (V 5) (V 6)))*(sarea (V 2) (V 3) (V 5)) = (sarea (V 0) (V 2) (V 5))*(sarea (V 3) (V 5) (V 6)) + (sarea (V 0) (V 3) (V 5))*(-(sarea (V 2) (V 5) (V 6))) := by
    simp [sarea]; ring
  have hr555 : (-(sarea (V 0) (V 5) (V 7)))*(sarea (V 3) (V 5) (V 1)) = (sarea (V 0) (V 3) (V 5))*(sarea (V 5) (V 1) (V 7)) + (sarea (V 0) (V 5) (V 1))*(-(sarea (V 3) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr561 : (-(sarea (V 0) (V 5) (V 8)))*(-(sarea (V 3) (V 5) (V 7))) = (sarea (V 0) (V 3) (V 5))*(-(sarea (V 5) (V 7) (V 8))) + (-(sarea (V 0) (V 5) (V 7)))*(-(sarea (V 3) (V 5) (V 8))) := by
    simp [sarea]; ring
  have hr584 : (sarea (V 2) (V 3) (V 5))*(sarea (V 5) (V 1) (V 6)) = (sarea (V 2) (V 5) (V 1))*(sarea (V 3) (V 5) (V 6)) + (-(sarea (V 2) (V 5) (V 6)))*(sarea (V 3) (V 5) (V 1)) := by
    simp [sarea]; ring
  have hr588 : (sarea (V 2) (V 3) (V 5))*(sarea (V 5) (V 6) (V 7)) = (-(sarea (V 2) (V 5) (V 6)))*(-(sarea (V 3) (V 5) (V 7))) + (-(sarea (V 2) (V 5) (V 7)))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr848 : (-(sarea (V 0) (V 5) (V 7)))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 0) (V 6) (V 7)))*(-(sarea (V 5) (V 7) (V 8))) + (-(sarea (V 0) (V 7) (V 8)))*(sarea (V 5) (V 6) (V 7)) := by
    simp [sarea]; ring
  have hr872 : (sarea (V 2) (V 4) (V 7))*(-(sarea (V 5) (V 7) (V 8))) = (-(sarea (V 2) (V 5) (V 7)))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 2) (V 7) (V 8)))*(-(sarea (V 4) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr938 : (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 2) (V 5) (V 8))) = (sarea (V 0) (V 2) (V 8))*(-(sarea (V 5) (V 7) (V 8))) + (-(sarea (V 0) (V 5) (V 8)))*(-(sarea (V 2) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr965 : (-(sarea (V 2) (V 4) (V 8)))*(-(sarea (V 3) (V 5) (V 8))) = (sarea (V 2) (V 3) (V 8))*(sarea (V 4) (V 5) (V 8)) + (-(sarea (V 2) (V 5) (V 8)))*(-(sarea (V 3) (V 4) (V 8))) := by
    simp [sarea]; ring
  have hr986 : (sarea (V 2) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 2) (V 6) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (-(sarea (V 2) (V 7) (V 8)))*(sarea (V 6) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr992 : (sarea (V 3) (V 8) (V 9))*(sarea (V 4) (V 6) (V 8)) = (-(sarea (V 3) (V 4) (V 8)))*(sarea (V 6) (V 8) (V 9)) + (-(sarea (V 3) (V 6) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr993 : (-(sarea (V 3) (V 7) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) = (-(sarea (V 3) (V 4) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 3) (V 8) (V 9))*(sarea (V 4) (V 7) (V 8)) := by
    simp [sarea]; ring
  have hr996 : (sarea (V 3) (V 8) (V 9))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 3) (V 6) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (-(sarea (V 3) (V 7) (V 8)))*(sarea (V 6) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr1044 : (-(sarea (V 2) (V 4) (V 9)))*(sarea (V 3) (V 8) (V 9)) = (sarea (V 2) (V 3) (V 9))*(-(sarea (V 4) (V 8) (V 9))) + (sarea (V 2) (V 8) (V 9))*(-(sarea (V 3) (V 4) (V 9))) := by
    simp [sarea]; ring
  have hr1077 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 2) (V 5)) + -1*(sarea (V 2) (V 3) (V 5)) = 0 := by
    simp [sarea]; ring
  have hr1081 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(sarea (V 2) (V 3) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr1083 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 7)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(sarea (V 2) (V 3) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1085 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 8)) + -1*(sarea (V 0) (V 2) (V 8)) + -1*(sarea (V 2) (V 3) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1103 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(-(sarea (V 0) (V 5) (V 6))) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(-(sarea (V 2) (V 5) (V 6))) = 0 := by
    simp [sarea]; ring
  have hr1105 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(-(sarea (V 0) (V 5) (V 7))) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 2) (V 5) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1113 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(-(sarea (V 0) (V 1) (V 7))) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 2) (V 1) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1119 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 6)) + -1*(-(sarea (V 0) (V 6) (V 7))) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 2) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1143 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 0) (V 3) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) = 0 := by
    simp [sarea]; ring
  have hr1149 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(-(sarea (V 0) (V 5) (V 8))) + -1*(sarea (V 0) (V 3) (V 8)) + 1*(-(sarea (V 3) (V 5) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1161 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(-(sarea (V 0) (V 6) (V 7))) + -1*(sarea (V 0) (V 3) (V 7)) + 1*(-(sarea (V 3) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1206 : (0 : ℝ) + -1*(sarea (V 0) (V 5) (V 1)) + 1*(-(sarea (V 0) (V 1) (V 7))) + -1*(-(sarea (V 0) (V 5) (V 7))) + 1*(sarea (V 5) (V 1) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1242 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(sarea (V 2) (V 3) (V 7)) + 1*(sarea (V 3) (V 4) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1244 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(-(sarea (V 2) (V 4) (V 8))) + 1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 4) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1247 : (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 5)) + 1*(sarea (V 2) (V 5) (V 1)) + -1*(sarea (V 2) (V 3) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) = 0 := by
    simp [sarea]; ring
  have hr1267 : (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(-(sarea (V 2) (V 6) (V 8))) + -1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 3) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1276 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 8)) + -1*(sarea (V 2) (V 8) (V 9)) + 1*(sarea (V 2) (V 3) (V 9)) + 1*(sarea (V 3) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1281 : (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 5)) + -1*(-(sarea (V 2) (V 5) (V 7))) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(-(sarea (V 4) (V 5) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1295 : (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 6)) + -1*(-(sarea (V 2) (V 6) (V 7))) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(-(sarea (V 4) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1302 : (0 : ℝ) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(-(sarea (V 2) (V 7) (V 8))) + -1*(-(sarea (V 2) (V 4) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1346 : (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 5)) + 1*(-(sarea (V 3) (V 5) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(sarea (V 4) (V 5) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1364 : (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 7)) + 1*(-(sarea (V 3) (V 7) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1383 : (0 : ℝ) + -1*(-(sarea (V 3) (V 5) (V 7))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 3) (V 5) (V 8))) + 1*(-(sarea (V 5) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1393 : (0 : ℝ) + -1*(-(sarea (V 3) (V 6) (V 7))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 3) (V 6) (V 8))) + 1*(-(sarea (V 6) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1415 : (0 : ℝ) + -1*(-(sarea (V 4) (V 5) (V 7))) + 1*(sarea (V 4) (V 7) (V 8)) + -1*(sarea (V 4) (V 5) (V 8)) + 1*(-(sarea (V 5) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1425 : (0 : ℝ) + -1*(-(sarea (V 4) (V 6) (V 7))) + 1*(sarea (V 4) (V 7) (V 8)) + -1*(sarea (V 4) (V 6) (V 8)) + 1*(-(sarea (V 6) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1431 : (0 : ℝ) + 1*(sarea (V 4) (V 7) (V 8)) + -1*(-(sarea (V 4) (V 8) (V 9))) + -1*(sarea (V 4) (V 7) (V 9)) + 1*(-(sarea (V 7) (V 8) (V 9))) = 0 := by
    simp [sarea]; ring
  have hc0 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 3) (V 6)) + -1*(-(sarea (V 0) (V 5) (V 6))) + -1*(sarea (V 3) (V 5) (V 6)) := by
    linear_combination (-1) * hr0
  have hc8 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 0) (V 5) (V 6))) + 1*(-(sarea (V 0) (V 5) (V 7))) + -1*(-(sarea (V 0) (V 6) (V 7))) + -1*(sarea (V 5) (V 6) (V 7)) := by
    linear_combination (-1) * hr4
  have hc24 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 2) (V 4) (V 8))) + -1*(-(sarea (V 2) (V 4) (V 9))) + -1*(sarea (V 2) (V 8) (V 9)) + -1*(-(sarea (V 4) (V 8) (V 9))) := by
    linear_combination (-1) * hr12
  have hc38 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 9))) + -1*(sarea (V 3) (V 8) (V 9)) + -1*(-(sarea (V 4) (V 8) (V 9))) := by
    linear_combination (-1) * hr19
  have hc40 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 5) (V 1)) + -1*(sarea (V 3) (V 5) (V 6)) + -1*(-(sarea (V 3) (V 1) (V 6))) + -1*(sarea (V 5) (V 1) (V 6)) := by
    linear_combination (-1) * hr20
  have hc52 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 5)) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 2) (V 3) (V 5)) := by
    linear_combination -hr1077
  have hc56 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 2) (V 3) (V 6)) := by
    linear_combination -hr1081
  have hc58 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(sarea (V 0) (V 3) (V 7)) + -1*(sarea (V 2) (V 3) (V 7)) := by
    linear_combination -hr1083
  have hc60 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 8)) + 1*(sarea (V 0) (V 3) (V 8)) + -1*(sarea (V 2) (V 3) (V 8)) := by
    linear_combination -hr1085
  have hc78 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(-(sarea (V 0) (V 5) (V 6))) + 1*(-(sarea (V 2) (V 5) (V 6))) := by
    linear_combination -hr1103
  have hc80 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(-(sarea (V 0) (V 5) (V 7))) + 1*(-(sarea (V 2) (V 5) (V 7))) := by
    linear_combination -hr1105
  have hc88 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(-(sarea (V 0) (V 1) (V 7))) + 1*(-(sarea (V 2) (V 1) (V 7))) := by
    linear_combination -hr1113
  have hc94 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 6)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(-(sarea (V 0) (V 6) (V 7))) + 1*(-(sarea (V 2) (V 6) (V 7))) := by
    linear_combination -hr1119
  have hc118 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) := by
    linear_combination -hr1143
  have hc122 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 3) (V 8)) + -1*(-(sarea (V 0) (V 5) (V 8))) + 1*(-(sarea (V 3) (V 5) (V 8))) := by
    linear_combination -hr1149
  have hc134 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 0) (V 3) (V 7)) + -1*(-(sarea (V 0) (V 6) (V 7))) + 1*(-(sarea (V 3) (V 6) (V 7))) := by
    linear_combination -hr1161
  have hc173 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 5) (V 1)) + -1*(-(sarea (V 0) (V 5) (V 7))) + 1*(-(sarea (V 0) (V 1) (V 7))) + 1*(sarea (V 5) (V 1) (V 7)) := by
    linear_combination -hr1206
  have hc199 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 7)) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(sarea (V 3) (V 4) (V 7)) := by
    linear_combination -hr1242
  have hc201 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 2) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) := by
    linear_combination -hr1244
  have hc204 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 5)) + -1*(sarea (V 2) (V 3) (V 1)) + 1*(sarea (V 2) (V 5) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) := by
    linear_combination -hr1247
  have hc222 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 2) (V 6) (V 8))) + 1*(-(sarea (V 3) (V 6) (V 8))) := by
    linear_combination -hr1267
  have hc231 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 8)) + 1*(sarea (V 2) (V 3) (V 9)) + -1*(sarea (V 2) (V 8) (V 9)) + 1*(sarea (V 3) (V 8) (V 9)) := by
    linear_combination -hr1276
  have hc234 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 5)) + -1*(sarea (V 2) (V 4) (V 7)) + -1*(-(sarea (V 2) (V 5) (V 7))) + 1*(-(sarea (V 4) (V 5) (V 7))) := by
    linear_combination -hr1281
  have hc246 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 6)) + -1*(sarea (V 2) (V 4) (V 7)) + -1*(-(sarea (V 2) (V 6) (V 7))) + 1*(-(sarea (V 4) (V 6) (V 7))) := by
    linear_combination -hr1295
  have hc253 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 4) (V 7)) + -1*(-(sarea (V 2) (V 4) (V 8))) + 1*(-(sarea (V 2) (V 7) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) := by
    linear_combination -hr1302
  have hc285 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 5)) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(-(sarea (V 3) (V 5) (V 8))) + 1*(sarea (V 4) (V 5) (V 8)) := by
    linear_combination -hr1346
  have hc301 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 7)) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(-(sarea (V 3) (V 7) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) := by
    linear_combination -hr1364
  have hc316 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 5) (V 7))) + 1*(-(sarea (V 3) (V 5) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 5) (V 7) (V 8))) := by
    linear_combination -hr1383
  have hc324 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 6) (V 7))) + 1*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 6) (V 7) (V 8))) := by
    linear_combination -hr1393
  have hc344 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 4) (V 5) (V 7))) + -1*(sarea (V 4) (V 5) (V 8)) + 1*(sarea (V 4) (V 7) (V 8)) + 1*(-(sarea (V 5) (V 7) (V 8))) := by
    linear_combination -hr1415
  have hc354 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 4) (V 6) (V 7))) + -1*(sarea (V 4) (V 6) (V 8)) + 1*(sarea (V 4) (V 7) (V 8)) + 1*(-(sarea (V 6) (V 7) (V 8))) := by
    linear_combination -hr1425
  have hc358 : 0 ≤ (0 : ℝ) + 1*(sarea (V 4) (V 7) (V 8)) + -1*(sarea (V 4) (V 7) (V 9)) + -1*(-(sarea (V 4) (V 8) (V 9))) + 1*(-(sarea (V 7) (V 8) (V 9))) := by
    linear_combination -hr1431
  have hc633 : 0 ≤ ((-15892301916957/500000000000000) : ℝ) + (93/1000)*(sarea (V 0) (V 3) (V 5)) + (658427/1000000)*(sarea (V 0) (V 5) (V 1)) + (-279/1000)*(-(sarea (V 0) (V 5) (V 7))) + (-279/1000)*(sarea (V 3) (V 5) (V 1)) + (93/1000)*(-(sarea (V 3) (V 5) (V 7))) + (260171466849/500000000000)*(sarea (V 5) (V 1) (V 7)) := by
    have hp0 : 0 ≤ ((-(sarea (V 0) (V 5) (V 7)))-(279/1000))*((sarea (V 3) (V 5) (V 1))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFQ) (sub_nonneg.mpr hlo_CFH)
    have hp1 : 0 ≤ ((260171466849/500000000000)-(sarea (V 0) (V 3) (V 5)))*((sarea (V 5) (V 1) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACF) (sub_nonneg.mpr hlo_FHQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 5) (V 1))-(93/1000))*((658427/1000000)-(-(sarea (V 3) (V 5) (V 7)))) := mul_nonneg (sub_nonneg.mpr hlo_AFH) (sub_nonneg.mpr hhi_CFQ)
    linear_combination hp0 + hp1 + hp2 + (1)*hr555
  have hc654 : 0 ≤ ((4314610514757/1000000000000000) : ℝ) + (511606338551/1000000000000)*(sarea (V 2) (V 4) (V 7)) + (-93/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-93/1000)*(-(sarea (V 2) (V 7) (V 8))) + (-279/1000)*(-(sarea (V 4) (V 5) (V 7))) + (-279/1000)*(sarea (V 4) (V 7) (V 8)) + (93/1000)*(-(sarea (V 5) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 4) (V 7))-(93/1000))*((511606338551/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_BEQ) (sub_nonneg.mpr hhi_FQR)
    have hp1 : 0 ≤ ((-(sarea (V 2) (V 5) (V 7)))-(279/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFQ) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 7) (V 8)))-(279/1000))*((-(sarea (V 4) (V 5) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BQR) (sub_nonneg.mpr hlo_EFQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr872
  have hc709 : 0 ≤ ((-1040577/250000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 5)) + (104189/250000)*(sarea (V 0) (V 2) (V 8)) + (93/1000)*(sarea (V 2) (V 3) (V 5)) + (-93/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(-(sarea (V 2) (V 5) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 8))-(93/1000))*((104189/250000)-(sarea (V 2) (V 3) (V 5))) := mul_nonneg (sub_nonneg.mpr hlo_ABR) (sub_nonneg.mpr hhi_BCF)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 2) (V 5) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_BFR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((sarea (V 2) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hlo_BCR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr160
  have hc812 : 0 ≤ ((-12295119121257/500000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 6) (V 8))) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (318205581949/500000000000)*(sarea (V 3) (V 8) (V 9)) + (93/1000)*(-(sarea (V 6) (V 7) (V 8))) + (-279/1000)*(sarea (V 6) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((318205581949/500000000000)-(-(sarea (V 6) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hhi_PQR)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 6) (V 8)))-(93/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 7) (V 8)))-(279/1000))*((sarea (V 6) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CQR) (sub_nonneg.mpr hlo_PRS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr996
  have hc817 : 0 ≤ ((-12295119121257/500000000000000) : ℝ) + (-93/1000)*(-(sarea (V 2) (V 6) (V 8))) + (-93/1000)*(-(sarea (V 2) (V 7) (V 8))) + (318205581949/500000000000)*(sarea (V 2) (V 8) (V 9)) + (93/1000)*(-(sarea (V 6) (V 7) (V 8))) + (-279/1000)*(sarea (V 6) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 8) (V 9))-(93/1000))*((318205581949/500000000000)-(-(sarea (V 6) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_BRS) (sub_nonneg.mpr hhi_PQR)
    have hp1 : 0 ≤ ((-(sarea (V 2) (V 6) (V 8)))-(93/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BPR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 7) (V 8)))-(279/1000))*((sarea (V 6) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BQR) (sub_nonneg.mpr hlo_PRS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr986
  have hc824 : 0 ≤ ((-12679612281/976562500000) : ℝ) + (-93/1000)*(sarea (V 4) (V 5) (V 6)) + (-279/1000)*(-(sarea (V 4) (V 5) (V 7))) + (93/1000)*(sarea (V 4) (V 5) (V 8)) + (499621167/976562500)*(-(sarea (V 4) (V 6) (V 7))) + (-93/1000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) := by
    have hp0 : 0 ≤ ((499621167/976562500)-(sarea (V 4) (V 5) (V 8)))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_EFR) (sub_nonneg.mpr hlo_EPQ)
    have hp1 : 0 ≤ ((sarea (V 4) (V 5) (V 6))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_EFP) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 4) (V 5) (V 7)))-(93/1000))*((sarea (V 4) (V 6) (V 8))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_EFQ) (sub_nonneg.mpr hlo_EPR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr520
  have hc960 : 0 ≤ ((-12545965701/781250000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (-93/1000)*(-(sarea (V 3) (V 6) (V 8))) + (425527857/781250000)*(sarea (V 3) (V 8) (V 9)) + (93/1000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(sarea (V 6) (V 8) (V 9)) := by
    have hp0 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((425527857/781250000)-(sarea (V 4) (V 6) (V 8))) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hhi_EPR)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 4) (V 8)))-(279/1000))*((sarea (V 6) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CER) (sub_nonneg.mpr hlo_PRS)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 6) (V 8)))-(93/1000))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPR) (sub_nonneg.mpr hlo_ERS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr992
  have hc1139 : 0 ≤ ((-10586433756627/1000000000000000) : ℝ) + (-93/1000)*(sarea (V 2) (V 3) (V 9)) + (93/1000)*(-(sarea (V 2) (V 4) (V 9))) + (-93/1000)*(sarea (V 2) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 3) (V 4) (V 9))) + (299832621039/1000000000000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 4) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((299832621039/1000000000000)-(-(sarea (V 2) (V 4) (V 9))))*((sarea (V 3) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BES) (sub_nonneg.mpr hlo_CRS)
    have hp1 : 0 ≤ ((sarea (V 2) (V 3) (V 9))-(93/1000))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCS) (sub_nonneg.mpr hlo_ERS)
    have hp2 : 0 ≤ ((sarea (V 2) (V 8) (V 9))-(93/1000))*((-(sarea (V 3) (V 4) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BRS) (sub_nonneg.mpr hlo_CES)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1044
  have hc1155 : 0 ≤ ((-6501998555373/500000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (-93/1000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (255913962961/500000000000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((255913962961/500000000000)-(-(sarea (V 3) (V 7) (V 8))))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CQR) (sub_nonneg.mpr hlo_ERS)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 4) (V 8)))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CER) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hlo_EQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr993
  have hc1185 : 0 ≤ ((4367920973365719/25000000000000000) : ℝ) + (841150636101/1000000000000)*(sarea (V 2) (V 3) (V 4)) + (-425527857/781250000)*(sarea (V 2) (V 3) (V 5)) + (-279/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(sarea (V 2) (V 4) (V 5)) + (-104189/250000)*(-(sarea (V 2) (V 4) (V 8))) + (93/1000)*(-(sarea (V 2) (V 5) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 3) (V 4))-(93/1000))*((841150636101/1000000000000)-(-(sarea (V 2) (V 5) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_BCE) (sub_nonneg.mpr hhi_BFR)
    have hp1 : 0 ≤ ((104189/250000)-(sarea (V 2) (V 3) (V 5)))*((425527857/781250000)-(-(sarea (V 2) (V 4) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_BCF) (sub_nonneg.mpr hhi_BER)
    have hp2 : 0 ≤ ((sarea (V 2) (V 3) (V 8))-(93/1000))*((sarea (V 2) (V 4) (V 5))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCR) (sub_nonneg.mpr hlo_BEF)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr210
  have hc1189 : 0 ≤ ((525790085222179559926317/1000000000000000000000000) : ℝ) + (-31080817377/40000000000)*(sarea (V 0) (V 3) (V 5)) + (31081306933/40000000000)*(sarea (V 0) (V 3) (V 7)) + (-520310606151/1000000000000)*(sarea (V 0) (V 3) (V 8)) + (-372348803117/1000000000000)*(-(sarea (V 0) (V 5) (V 7))) + (93/1000)*(-(sarea (V 0) (V 5) (V 8))) + (-260171466849/500000000000)*(-(sarea (V 0) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 3) (V 7))-(93/1000))*((31081306933/40000000000)-(-(sarea (V 0) (V 5) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_ACQ) (sub_nonneg.mpr hhi_AFR)
    have hp1 : 0 ≤ ((260171466849/500000000000)-(sarea (V 0) (V 3) (V 5)))*((31080817377/40000000000)-(-(sarea (V 0) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_ACF) (sub_nonneg.mpr hhi_AQR)
    have hp2 : 0 ≤ ((372348803117/1000000000000)-(sarea (V 0) (V 3) (V 8)))*((520310606151/1000000000000)-(-(sarea (V 0) (V 5) (V 7)))) := mul_nonneg (sub_nonneg.mpr hhi_ACR) (sub_nonneg.mpr hhi_AFQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr103
  have hc1190 : 0 ≤ ((265707283817875838673447/500000000000000000000000) : ℝ) + (-511606338551/1000000000000)*(sarea (V 0) (V 3) (V 5)) + (-20268413903/31250000000)*(-(sarea (V 0) (V 5) (V 7))) + (93/1000)*(-(sarea (V 0) (V 5) (V 8))) + (31081306933/40000000000)*(-(sarea (V 3) (V 5) (V 7))) + (-520310606151/1000000000000)*(-(sarea (V 3) (V 5) (V 8))) + (-260171466849/500000000000)*(-(sarea (V 5) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((31081306933/40000000000)-(-(sarea (V 0) (V 5) (V 8))))*((-(sarea (V 3) (V 5) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AFR) (sub_nonneg.mpr hlo_CFQ)
    have hp1 : 0 ≤ ((260171466849/500000000000)-(sarea (V 0) (V 3) (V 5)))*((511606338551/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_ACF) (sub_nonneg.mpr hhi_FQR)
    have hp2 : 0 ≤ ((520310606151/1000000000000)-(-(sarea (V 0) (V 5) (V 7))))*((20268413903/31250000000)-(-(sarea (V 3) (V 5) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_AFQ) (sub_nonneg.mpr hhi_CFR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr561
  have hc1195 : 0 ≤ ((244826530813161/1000000000000000) : ℝ) + (-93/1000)*(sarea (V 2) (V 3) (V 8)) + (93/1000)*(-(sarea (V 2) (V 4) (V 8))) + (-341/1000)*(-(sarea (V 2) (V 5) (V 8))) + (-841150636101/1000000000000)*(-(sarea (V 3) (V 4) (V 8))) + (425527857/781250000)*(-(sarea (V 3) (V 5) (V 8))) + (-93/1000)*(sarea (V 4) (V 5) (V 8)) := by
    have hp0 : 0 ≤ ((425527857/781250000)-(-(sarea (V 2) (V 4) (V 8))))*((-(sarea (V 3) (V 5) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BER) (sub_nonneg.mpr hlo_CFR)
    have hp1 : 0 ≤ ((sarea (V 2) (V 3) (V 8))-(93/1000))*((sarea (V 4) (V 5) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCR) (sub_nonneg.mpr hlo_EFR)
    have hp2 : 0 ≤ ((841150636101/1000000000000)-(-(sarea (V 2) (V 5) (V 8))))*((341/1000)-(-(sarea (V 3) (V 4) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_BFR) (sub_nonneg.mpr hhi_CER)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr965
  have hc1196 : 0 ≤ ((105936793802604388645919/200000000000000000000000) : ℝ) + (-511606338551/1000000000000)*(sarea (V 0) (V 2) (V 8)) + (-731986012329/1000000000000)*(-(sarea (V 0) (V 5) (V 8))) + (841150636101/1000000000000)*(-(sarea (V 0) (V 7) (V 8))) + (279/1000)*(-(sarea (V 2) (V 5) (V 8))) + (-31081306933/40000000000)*(-(sarea (V 2) (V 7) (V 8))) + (-38230165217/100000000000)*(-(sarea (V 5) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((-(sarea (V 0) (V 7) (V 8)))-(279/1000))*((841150636101/1000000000000)-(-(sarea (V 2) (V 5) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_AQR) (sub_nonneg.mpr hhi_BFR)
    have hp1 : 0 ≤ ((38230165217/100000000000)-(sarea (V 0) (V 2) (V 8)))*((511606338551/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_ABR) (sub_nonneg.mpr hhi_FQR)
    have hp2 : 0 ≤ ((31081306933/40000000000)-(-(sarea (V 0) (V 5) (V 8))))*((731986012329/1000000000000)-(-(sarea (V 2) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_AFR) (sub_nonneg.mpr hhi_BQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr938
  have hc1200 : 0 ≤ ((4003466697/5000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 3)) + (1816951971/5000000000)*(sarea (V 0) (V 2) (V 5)) + (-279/1000)*(sarea (V 0) (V 2) (V 1)) + (-93/1000)*(sarea (V 2) (V 3) (V 5)) + (93/1000)*(sarea (V 2) (V 3) (V 1)) + (-93/1000)*(sarea (V 2) (V 5) (V 1)) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((1816951971/5000000000)-(sarea (V 2) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hhi_BCH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((sarea (V 2) (V 5) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_BFH)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 2) (V 3) (V 5))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_BCF)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr157
  have hc1203 : 0 ≤ ((4003466697/5000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (1816951971/5000000000)*(sarea (V 0) (V 2) (V 7)) + (93/1000)*(sarea (V 2) (V 3) (V 1)) + (-93/1000)*(sarea (V 2) (V 3) (V 7)) + (-93/1000)*(-(sarea (V 2) (V 1) (V 7))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 7))-(93/1000))*((1816951971/5000000000)-(sarea (V 2) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABQ) (sub_nonneg.mpr hhi_BCH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 2) (V 1) (V 7)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_BHQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 2) (V 3) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_BCQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr163
  have hc1204 : 0 ≤ ((99241073667/125000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (45432891681/125000000000)*(sarea (V 0) (V 2) (V 7)) + (93/1000)*(sarea (V 0) (V 3) (V 1)) + (-93/1000)*(sarea (V 0) (V 3) (V 7)) + (-93/1000)*(-(sarea (V 0) (V 1) (V 7))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 7))-(93/1000))*((45432891681/125000000000)-(sarea (V 0) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABQ) (sub_nonneg.mpr hhi_ACH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 0) (V 1) (V 7)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_AHQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 0) (V 3) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_ACQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr37
  have hc1210 : 0 ≤ ((-1040577/250000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 5)) + (-93/1000)*(sarea (V 0) (V 3) (V 5)) + (104189/250000)*(-(sarea (V 0) (V 5) (V 6))) + (93/1000)*(sarea (V 2) (V 3) (V 5)) + (-279/1000)*(-(sarea (V 2) (V 5) (V 6))) + (-93/1000)*(sarea (V 3) (V 5) (V 6)) := by
    have hp0 : 0 ≤ ((-(sarea (V 0) (V 5) (V 6)))-(93/1000))*((104189/250000)-(sarea (V 2) (V 3) (V 5))) := mul_nonneg (sub_nonneg.mpr hlo_AFP) (sub_nonneg.mpr hhi_BCF)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((sarea (V 3) (V 5) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hlo_CFP)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 5))-(279/1000))*((-(sarea (V 2) (V 5) (V 6)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACF) (sub_nonneg.mpr hlo_BFP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr531
  have hc1215 : 0 ≤ ((-1040577/250000000) : ℝ) + (93/1000)*(sarea (V 2) (V 3) (V 5)) + (-93/1000)*(-(sarea (V 2) (V 5) (V 6))) + (-93/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-279/1000)*(sarea (V 3) (V 5) (V 6)) + (-93/1000)*(-(sarea (V 3) (V 5) (V 7))) + (104189/250000)*(sarea (V 5) (V 6) (V 7)) := by
    have hp0 : 0 ≤ ((104189/250000)-(sarea (V 2) (V 3) (V 5)))*((sarea (V 5) (V 6) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BCF) (sub_nonneg.mpr hlo_FPQ)
    have hp1 : 0 ≤ ((-(sarea (V 2) (V 5) (V 6)))-(93/1000))*((-(sarea (V 3) (V 5) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFP) (sub_nonneg.mpr hlo_CFQ)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 5) (V 7)))-(279/1000))*((sarea (V 3) (V 5) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFQ) (sub_nonneg.mpr hlo_CFP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr588
  have hc1253 : 0 ≤ ((-1040577/250000000) : ℝ) + (93/1000)*(sarea (V 2) (V 3) (V 5)) + (-93/1000)*(sarea (V 2) (V 5) (V 1)) + (-279/1000)*(-(sarea (V 2) (V 5) (V 6))) + (-93/1000)*(sarea (V 3) (V 5) (V 1)) + (-93/1000)*(sarea (V 3) (V 5) (V 6)) + (104189/250000)*(sarea (V 5) (V 1) (V 6)) := by
    have hp0 : 0 ≤ ((104189/250000)-(sarea (V 2) (V 3) (V 5)))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BCF) (sub_nonneg.mpr hlo_FHP)
    have hp1 : 0 ≤ ((sarea (V 2) (V 5) (V 1))-(93/1000))*((sarea (V 3) (V 5) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFH) (sub_nonneg.mpr hlo_CFP)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 5) (V 6)))-(93/1000))*((sarea (V 3) (V 5) (V 1))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFP) (sub_nonneg.mpr hlo_CFH)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr584
  have hc1255 : 0 ≤ ((791624218596297568677/1953125000000000000000) : ℝ) + (-499621167/976562500)*(sarea (V 2) (V 3) (V 4)) + (-341/1000)*(sarea (V 2) (V 4) (V 5)) + (93/1000)*(-(sarea (V 2) (V 4) (V 8))) + (425527857/781250000)*(sarea (V 3) (V 4) (V 5)) + (-32007415869/40000000000)*(-(sarea (V 3) (V 4) (V 8))) + (-89473658207/250000000000)*(sarea (V 4) (V 5) (V 8)) := by
    have hp0 : 0 ≤ ((425527857/781250000)-(-(sarea (V 2) (V 4) (V 8))))*((sarea (V 3) (V 4) (V 5))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BER) (sub_nonneg.mpr hlo_CEF)
    have hp1 : 0 ≤ ((89473658207/250000000000)-(sarea (V 2) (V 3) (V 4)))*((499621167/976562500)-(sarea (V 4) (V 5) (V 8))) := mul_nonneg (sub_nonneg.mpr hhi_BCE) (sub_nonneg.mpr hhi_EFR)
    have hp2 : 0 ≤ ((32007415869/40000000000)-(sarea (V 2) (V 4) (V 5)))*((341/1000)-(-(sarea (V 3) (V 4) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_BEF) (sub_nonneg.mpr hhi_CER)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr462
  have hc1271 : 0 ≤ ((105644594281131893968299/500000000000000000000000) : ℝ) + (-318205581949/500000000000)*(-(sarea (V 0) (V 5) (V 7))) + (511606338551/1000000000000)*(-(sarea (V 0) (V 6) (V 7))) + (93/1000)*(-(sarea (V 0) (V 7) (V 8))) + (31080817377/40000000000)*(sarea (V 5) (V 6) (V 7)) + (93/1000)*(-(sarea (V 5) (V 7) (V 8))) + (-520310606151/1000000000000)*(-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((520310606151/1000000000000)-(-(sarea (V 0) (V 5) (V 7))))*((318205581949/500000000000)-(-(sarea (V 6) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_AFQ) (sub_nonneg.mpr hhi_PQR)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 6) (V 7)))-(93/1000))*((511606338551/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_APQ) (sub_nonneg.mpr hhi_FQR)
    have hp2 : 0 ≤ ((31080817377/40000000000)-(-(sarea (V 0) (V 7) (V 8))))*((sarea (V 5) (V 6) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AQR) (sub_nonneg.mpr hlo_FPQ)
    linear_combination hp0 + hp1 + hp2 + (1)*hr848
  have hc1282 : 0 ≤ ((50253269727735072541053/100000000000000000000000) : ℝ) + (93/1000)*(sarea (V 2) (V 4) (V 5)) + (-841150636101/1000000000000)*(sarea (V 2) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 2) (V 4) (V 8))) + (-279/1000)*(-(sarea (V 2) (V 5) (V 6))) + (-65505857753/100000000000)*(-(sarea (V 2) (V 5) (V 8))) + (32007415869/40000000000)*(-(sarea (V 2) (V 6) (V 8))) := by
    have hp0 : 0 ≤ ((32007415869/40000000000)-(sarea (V 2) (V 4) (V 5)))*((-(sarea (V 2) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BEF) (sub_nonneg.mpr hlo_BPR)
    have hp1 : 0 ≤ ((65505857753/100000000000)-(sarea (V 2) (V 4) (V 6)))*((841150636101/1000000000000)-(-(sarea (V 2) (V 5) (V 8)))) := mul_nonneg (sub_nonneg.mpr hhi_BEP) (sub_nonneg.mpr hhi_BFR)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 4) (V 8)))-(279/1000))*((-(sarea (V 2) (V 5) (V 6)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BER) (sub_nonneg.mpr hlo_BFP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr247
  have hsum : 0 ≤ ((129033986126693503575375311/1000000000000000000000000) : ℝ) + (151556002623/100000000000)*(sarea (V 0) (V 3) (V 5)) + (-61/250)*(-(sarea (V 0) (V 5) (V 6))) + (-105517/250)*(sarea (V 3) (V 5) (V 6)) + (57818812730689/1000000000000)*(-(sarea (V 0) (V 5) (V 7))) + (-338724230201697/1000000000000)*(-(sarea (V 0) (V 6) (V 7))) + (24232898681/40000000000)*(sarea (V 5) (V 6) (V 7)) + (25559/250000)*(-(sarea (V 2) (V 4) (V 8))) + (29/125)*(-(sarea (V 2) (V 4) (V 9))) + (384261401439/500000000000)*(sarea (V 2) (V 8) (V 9)) + (30254527713/31250000000)*(-(sarea (V 4) (V 8) (V 9))) + (500827435177/1000000000000)*(-(sarea (V 3) (V 4) (V 8))) + (-29529/125)*(-(sarea (V 3) (V 4) (V 9))) + (-121581023703/250000000000)*(sarea (V 3) (V 8) (V 9)) + (-33/250)*(sarea (V 3) (V 5) (V 1)) + -95*(-(sarea (V 3) (V 1) (V 6))) + (1273/62500)*(sarea (V 5) (V 1) (V 6)) + (613/500)*(sarea (V 0) (V 2) (V 3)) + (-1042752379/2500000000)*(sarea (V 0) (V 2) (V 5)) + (-377489083/781250000)*(sarea (V 2) (V 3) (V 5)) + (-56080854573/125000000000)*(sarea (V 0) (V 2) (V 7)) + (13093584253/40000000000)*(sarea (V 0) (V 3) (V 7)) + (-51/250)*(sarea (V 2) (V 3) (V 7)) + (-329838551/125000000000)*(sarea (V 0) (V 2) (V 8)) + (-332734852191/1000000000000)*(sarea (V 0) (V 3) (V 8)) + (-451/1000)*(sarea (V 2) (V 3) (V 8)) + (-80059/200)*(-(sarea (V 2) (V 5) (V 6))) + (693/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-99993/1000)*(sarea (V 0) (V 2) (V 1)) + (469/1000)*(-(sarea (V 0) (V 1) (V 7))) + (-51/250)*(-(sarea (V 2) (V 1) (V 7))) + (-469/1000)*(sarea (V 0) (V 3) (V 1)) + (2177/31250)*(sarea (V 0) (V 5) (V 1)) + (-25986012329/125000000000)*(-(sarea (V 0) (V 5) (V 8))) + (19606505147/200000000000)*(-(sarea (V 3) (V 5) (V 8))) + (838296466849/15625000000)*(sarea (V 5) (V 1) (V 7)) + (-77783999091/1000000000000)*(sarea (V 2) (V 3) (V 4)) + (623959954833/1000000000000)*(sarea (V 2) (V 4) (V 7)) + (29/100)*(sarea (V 2) (V 3) (V 1)) + (-29/100)*(sarea (V 2) (V 5) (V 1)) + (-176584131/8000000000)*(-(sarea (V 2) (V 6) (V 8))) + (173/1000)*(-(sarea (V 3) (V 6) (V 8))) + (-29/125)*(sarea (V 2) (V 3) (V 9)) + (-9/125)*(sarea (V 2) (V 4) (V 5)) + (-32173/1000)*(-(sarea (V 4) (V 5) (V 7))) + (-41150636101/200000000000)*(sarea (V 2) (V 4) (V 6)) + (11339917/244140625)*(-(sarea (V 4) (V 6) (V 7))) + (-1291306933/5000000000)*(-(sarea (V 2) (V 7) (V 8))) + (-533/1000)*(sarea (V 4) (V 7) (V 8)) + (-4159643/39062500)*(sarea (V 3) (V 4) (V 5)) + (938841793/12500000000)*(sarea (V 4) (V 5) (V 8)) + (161/500)*(-(sarea (V 3) (V 7) (V 8))) + (4048831727/8000000000)*(-(sarea (V 3) (V 5) (V 7))) + (-24299191867/100000000000)*(-(sarea (V 5) (V 7) (V 8))) + (197477258897/1000000000000)*(-(sarea (V 6) (V 7) (V 8))) + (-327/1000)*(sarea (V 4) (V 6) (V 8)) + -25*(sarea (V 4) (V 7) (V 9)) + (-158117/1000)*(-(sarea (V 7) (V 8) (V 9))) + (-6605857753/20000000000)*(-(sarea (V 2) (V 5) (V 8))) + (-2511/20)*(sarea (V 6) (V 8) (V 9)) + (-93/250)*(sarea (V 4) (V 5) (V 6)) + (-37585519281/100000000000)*(-(sarea (V 0) (V 7) (V 8))) := by
    linear_combination 41*hc0 + 375*hc8 + 2*hc24 + 234*hc38 + 95*hc40 +
      108*hc52 + 3*hc56 + 22*hc58 + 28*hc60 + 1*hc78 +
      97*hc80 + 21*hc88 + 4*hc94 + 16*hc118 + 7*hc122 +
      38*hc134 + 37*hc173 + 43*hc199 + 89*hc201 + 49*hc204 +
      3*hc222 + 2*hc231 + 22*hc234 + 4*hc246 + 24*hc253 +
      11*hc285 + 43*hc301 + 19*hc316 + 38*hc324 + 2*hc344 +
      6*hc354 + 25*hc358 + 32*hc633 + 183*hc654 + 77*hc709 +
      374*hc812 + 11*hc817 + 4*hc824 + 65*hc960 + 24*hc1139 +
      528*hc1155 + 169*hc1185 + 41*hc1189 + 95*hc1190 + 23*hc1195 +
      8*hc1196 + 302*hc1200 + 228*hc1203 + 167*hc1204 + 1000*hc1210 +
      616*hc1215 + 228*hc1253 + 20*hc1255 + 153*hc1271 + 5*hc1282
  have hcap : ((129033986126693503575375311/1000000000000000000000000) : ℝ) + (151556002623/100000000000)*(sarea (V 0) (V 3) (V 5)) + (-61/250)*(-(sarea (V 0) (V 5) (V 6))) + (-105517/250)*(sarea (V 3) (V 5) (V 6)) + (57818812730689/1000000000000)*(-(sarea (V 0) (V 5) (V 7))) + (-338724230201697/1000000000000)*(-(sarea (V 0) (V 6) (V 7))) + (24232898681/40000000000)*(sarea (V 5) (V 6) (V 7)) + (25559/250000)*(-(sarea (V 2) (V 4) (V 8))) + (29/125)*(-(sarea (V 2) (V 4) (V 9))) + (384261401439/500000000000)*(sarea (V 2) (V 8) (V 9)) + (30254527713/31250000000)*(-(sarea (V 4) (V 8) (V 9))) + (500827435177/1000000000000)*(-(sarea (V 3) (V 4) (V 8))) + (-29529/125)*(-(sarea (V 3) (V 4) (V 9))) + (-121581023703/250000000000)*(sarea (V 3) (V 8) (V 9)) + (-33/250)*(sarea (V 3) (V 5) (V 1)) + -95*(-(sarea (V 3) (V 1) (V 6))) + (1273/62500)*(sarea (V 5) (V 1) (V 6)) + (613/500)*(sarea (V 0) (V 2) (V 3)) + (-1042752379/2500000000)*(sarea (V 0) (V 2) (V 5)) + (-377489083/781250000)*(sarea (V 2) (V 3) (V 5)) + (-56080854573/125000000000)*(sarea (V 0) (V 2) (V 7)) + (13093584253/40000000000)*(sarea (V 0) (V 3) (V 7)) + (-51/250)*(sarea (V 2) (V 3) (V 7)) + (-329838551/125000000000)*(sarea (V 0) (V 2) (V 8)) + (-332734852191/1000000000000)*(sarea (V 0) (V 3) (V 8)) + (-451/1000)*(sarea (V 2) (V 3) (V 8)) + (-80059/200)*(-(sarea (V 2) (V 5) (V 6))) + (693/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-99993/1000)*(sarea (V 0) (V 2) (V 1)) + (469/1000)*(-(sarea (V 0) (V 1) (V 7))) + (-51/250)*(-(sarea (V 2) (V 1) (V 7))) + (-469/1000)*(sarea (V 0) (V 3) (V 1)) + (2177/31250)*(sarea (V 0) (V 5) (V 1)) + (-25986012329/125000000000)*(-(sarea (V 0) (V 5) (V 8))) + (19606505147/200000000000)*(-(sarea (V 3) (V 5) (V 8))) + (838296466849/15625000000)*(sarea (V 5) (V 1) (V 7)) + (-77783999091/1000000000000)*(sarea (V 2) (V 3) (V 4)) + (623959954833/1000000000000)*(sarea (V 2) (V 4) (V 7)) + (29/100)*(sarea (V 2) (V 3) (V 1)) + (-29/100)*(sarea (V 2) (V 5) (V 1)) + (-176584131/8000000000)*(-(sarea (V 2) (V 6) (V 8))) + (173/1000)*(-(sarea (V 3) (V 6) (V 8))) + (-29/125)*(sarea (V 2) (V 3) (V 9)) + (-9/125)*(sarea (V 2) (V 4) (V 5)) + (-32173/1000)*(-(sarea (V 4) (V 5) (V 7))) + (-41150636101/200000000000)*(sarea (V 2) (V 4) (V 6)) + (11339917/244140625)*(-(sarea (V 4) (V 6) (V 7))) + (-1291306933/5000000000)*(-(sarea (V 2) (V 7) (V 8))) + (-533/1000)*(sarea (V 4) (V 7) (V 8)) + (-4159643/39062500)*(sarea (V 3) (V 4) (V 5)) + (938841793/12500000000)*(sarea (V 4) (V 5) (V 8)) + (161/500)*(-(sarea (V 3) (V 7) (V 8))) + (4048831727/8000000000)*(-(sarea (V 3) (V 5) (V 7))) + (-24299191867/100000000000)*(-(sarea (V 5) (V 7) (V 8))) + (197477258897/1000000000000)*(-(sarea (V 6) (V 7) (V 8))) + (-327/1000)*(sarea (V 4) (V 6) (V 8)) + -25*(sarea (V 4) (V 7) (V 9)) + (-158117/1000)*(-(sarea (V 7) (V 8) (V 9))) + (-6605857753/20000000000)*(-(sarea (V 2) (V 5) (V 8))) + (-2511/20)*(sarea (V 6) (V 8) (V 9)) + (-93/250)*(sarea (V 4) (V 5) (V 6)) + (-37585519281/100000000000)*(-(sarea (V 0) (V 7) (V 8))) ≤ (-10630660305590951945936803/1000000000000000000000000) := by
    linear_combination (151556002623/100000000000)*hhi_ACF + (61/250)*hlo_AFP + (105517/250)*hlo_CFP + (57818812730689/1000000000000)*hhi_AFQ + (338724230201697/1000000000000)*hlo_APQ +
      (24232898681/40000000000)*hhi_FPQ + (25559/250000)*hhi_BER + (29/125)*hhi_BES + (384261401439/500000000000)*hhi_BRS + (30254527713/31250000000)*hhi_ERS +
      (500827435177/1000000000000)*hhi_CER + (29529/125)*hlo_CES + (121581023703/250000000000)*hlo_CRS + (33/250)*hlo_CFH + 95*hlo_CHP +
      (1273/62500)*hhi_FHP + (613/500)*hhi_ABC + (1042752379/2500000000)*hlo_ABF + (377489083/781250000)*hlo_BCF + (56080854573/125000000000)*hlo_ABQ +
      (13093584253/40000000000)*hhi_ACQ + (51/250)*hlo_BCQ + (329838551/125000000000)*hlo_ABR + (332734852191/1000000000000)*hlo_ACR + (451/1000)*hlo_BCR +
      (80059/200)*hlo_BFP + (693/1000)*hhi_BFQ + (99993/1000)*hlo_ABH + (469/1000)*hhi_AHQ + (51/250)*hlo_BHQ +
      (469/1000)*hlo_ACH + (2177/31250)*hhi_AFH + (25986012329/125000000000)*hlo_AFR + (19606505147/200000000000)*hhi_CFR + (838296466849/15625000000)*hhi_FHQ +
      (77783999091/1000000000000)*hlo_BCE + (623959954833/1000000000000)*hhi_BEQ + (29/100)*hhi_BCH + (29/100)*hlo_BFH + (176584131/8000000000)*hlo_BPR +
      (173/1000)*hhi_CPR + (29/125)*hlo_BCS + (9/125)*hlo_BEF + (32173/1000)*hlo_EFQ + (41150636101/200000000000)*hlo_BEP +
      (11339917/244140625)*hhi_EPQ + (1291306933/5000000000)*hlo_BQR + (533/1000)*hlo_EQR + (4159643/39062500)*hlo_CEF + (938841793/12500000000)*hhi_EFR +
      (161/500)*hhi_CQR + (4048831727/8000000000)*hhi_CFQ + (24299191867/100000000000)*hlo_FQR + (197477258897/1000000000000)*hhi_PQR + (327/1000)*hlo_EPR +
      25*hlo_EQS + (158117/1000)*hlo_QRS + (6605857753/20000000000)*hlo_BFR + (2511/20)*hlo_PRS + (93/250)*hlo_EFP +
      (37585519281/100000000000)*hlo_AQR
  linarith only [hsum,hcap]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmp
