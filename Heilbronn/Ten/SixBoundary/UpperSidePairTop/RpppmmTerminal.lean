module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rpppmm
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.ScalarBounds
/-! The fixed sign and coordinate row `rpppmm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmm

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
  [Bracket.fact (1,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (6,1,9) false, Bracket.fact (6,1,8) false,
    Bracket.fact (6,5,9) false, Bracket.fact (6,5,8) false, Bracket.fact (9,6,0) false, Bracket.fact (3,7,6) true,
    Bracket.fact (8,0,6) true, Bracket.fact (9,6,7) false, Bracket.fact (8,6,7) false, Bracket.fact (1,6,7) true,
    Bracket.fact (5,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,7) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false,
    Bracket.fact (7,9,1) false, Bracket.fact (7,9,5) false, Bracket.fact (7,9,3) false, Bracket.fact (7,9,2) false,
    Bracket.fact (7,9,0) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) false,
    Bracket.fact (7,8,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,2,5) false,
    Bracket.fact (0,5,6) false, Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true,
    Bracket.fact (3,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true,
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
  have hhi_AHQ : (-(sarea (V 0) (V 1) (V 7))) ≤ (117598913091/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 7 false
      [(1,[5, 8]), (-1,[0, 8])] ((117598913091/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_FHR : (93/1000) ≤ (sarea (V 5) (V 1) (V 8)) := by
    have hb := p.signed_clearance 5 1 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFH : (93/1000) ≤ (sarea (V 0) (V 5) (V 1)) := by
    have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_HQR : (279/1000) ≤ (-(sarea (V 1) (V 7) (V 8))) := by
    have hb := p.one_cost 1 8 7 9 (by decide) (triangleTests_sound (a := 1) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AHR : (93/1000) ≤ (-(sarea (V 0) (V 1) (V 8))) := by
    have hb := p.signed_clearance 0 1 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHQ : (93/1000) ≤ (sarea (V 5) (V 1) (V 7)) := by
    have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CFH : (93/1000) ≤ (sarea (V 3) (V 5) (V 1)) := by
    have hb := p.signed_clearance 3 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACH : (93/1000) ≤ (sarea (V 0) (V 3) (V 1)) := by
    have hb := p.signed_clearance 0 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CHQ : (279/1000) ≤ (-(sarea (V 3) (V 1) (V 7))) := by
    have hb := p.one_cost 3 7 1 6 (by decide) (triangleTests_sound (a := 3) (b := 7) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AFQ : (-(sarea (V 0) (V 5) (V 7))) ≤ (58799611209/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 7 false
      [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((58799611209/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BFH : (93/1000) ≤ (sarea (V 2) (V 5) (V 1)) := by
    have hb := p.signed_clearance 2 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABF : (93/1000) ≤ (sarea (V 0) (V 2) (V 5)) := by
    have hb := p.signed_clearance 0 2 5 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,5)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BFQ : (93/1000) ≤ (-(sarea (V 2) (V 5) (V 7))) := by
    have hb := p.signed_clearance 2 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABH : (93/1000) ≤ (sarea (V 0) (V 2) (V 1)) := by
    have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFQ : (93/1000) ≤ (-(sarea (V 0) (V 5) (V 7))) := by
    have hb := p.signed_clearance 0 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,5,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABQ : (93/1000) ≤ (sarea (V 0) (V 2) (V 7)) := by
    have hb := p.signed_clearance 0 2 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACR : (sarea (V 0) (V 3) (V 8)) ≤ (415582573247/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((415582573247/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BCQ : (93/1000) ≤ (sarea (V 2) (V 3) (V 7)) := by
    have hb := p.signed_clearance 2 3 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABC : (93/1000) ≤ (sarea (V 0) (V 2) (V 3)) := by
    have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CQR : (279/1000) ≤ (-(sarea (V 3) (V 7) (V 8))) := by
    have hb := p.one_cost 3 8 7 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACQ : (279/1000) ≤ (sarea (V 0) (V 3) (V 7)) := by
    have hb := p.one_cost 0 3 7 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 7) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCR : (93/1000) ≤ (sarea (V 2) (V 3) (V 8)) := by
    have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BFQ : (-(sarea (V 2) (V 5) (V 7))) ≤ (736311/1000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 7 false
      [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((736311/1000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_FQR : (279/1000) ≤ (-(sarea (V 5) (V 7) (V 8))) := by
    have hb := p.one_cost 5 8 7 9 (by decide) (triangleTests_sound (a := 5) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BFR : (279/1000) ≤ (-(sarea (V 2) (V 5) (V 8))) := by
    have hb := p.one_cost 2 8 5 6 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABQ : (sarea (V 0) (V 2) (V 7)) ≤ (123752852687/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 7 true
      [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((123752852687/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AQR : (279/1000) ≤ (-(sarea (V 0) (V 7) (V 8))) := by
    have hb := p.one_cost 0 8 7 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABR : (279/1000) ≤ (sarea (V 0) (V 2) (V 8)) := by
    have hb := p.one_cost 0 2 8 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AHQ : (93/1000) ≤ (-(sarea (V 0) (V 1) (V 7))) := by
    have hb := p.signed_clearance 0 1 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CRS : (93/1000) ≤ (sarea (V 3) (V 8) (V 9)) := by
    have hb := p.signed_clearance 3 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_FQR : (-(sarea (V 5) (V 7) (V 8))) ≤ (579917807289/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 7 8 false
      [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((579917807289/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFR : (279/1000) ≤ (-(sarea (V 3) (V 5) (V 8))) := by
    have hb := p.one_cost 3 8 5 6 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_QRS : (93/1000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hb := p.signed_clearance 7 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FRS : (93/1000) ≤ (sarea (V 5) (V 8) (V 9)) := by
    have hb := p.signed_clearance 5 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AEP : (-(sarea (V 0) (V 4) (V 6))) ≤ (53562333147/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 6 false
      [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((53562333147/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_HPR : (93/1000) ≤ (sarea (V 1) (V 6) (V 8)) := by
    have hb := p.signed_clearance 1 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AHP : (93/1000) ≤ (-(sarea (V 0) (V 1) (V 6))) := by
    have hb := p.signed_clearance 0 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EPR : (279/1000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    have hb := p.one_cost 4 6 8 9 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APR : (93/1000) ≤ (sarea (V 0) (V 6) (V 8)) := by
    have hb := p.signed_clearance 0 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EHP : (93/1000) ≤ (sarea (V 4) (V 1) (V 6)) := by
    have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CHP : (93/1000) ≤ (-(sarea (V 3) (V 1) (V 6))) := by
    have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EFP : (sarea (V 4) (V 5) (V 6)) ≤ (19132667783/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 6 true
      [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((19132667783/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CEP : (93/1000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hb := p.signed_clearance 3 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHP : (93/1000) ≤ (sarea (V 5) (V 1) (V 6)) := by
    have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CFP : (93/1000) ≤ (-(sarea (V 3) (V 5) (V 6))) := by
    have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CPR : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hb := p.signed_clearance 3 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACP : (93/1000) ≤ (sarea (V 0) (V 3) (V 6)) := by
    have hb := p.signed_clearance 0 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_FPQ : (sarea (V 5) (V 6) (V 7)) ≤ (272780399859/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 6 7 true
      [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8])] ((272780399859/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_HPQ : (93/1000) ≤ (sarea (V 1) (V 6) (V 7)) := by
    have hb := p.signed_clearance 1 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CPQ : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 7))) := by
    have hb := p.signed_clearance 3 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APS : (93/1000) ≤ (sarea (V 0) (V 6) (V 9)) := by
    have hb := p.signed_clearance 0 6 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ARS : (93/1000) ≤ (sarea (V 0) (V 8) (V 9)) := by
    have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACS : (279/1000) ≤ (sarea (V 0) (V 3) (V 9)) := by
    have hb := p.one_cost 0 3 9 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BRS : (93/1000) ≤ (sarea (V 2) (V 8) (V 9)) := by
    have hb := p.signed_clearance 2 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BQR : (279/1000) ≤ (-(sarea (V 2) (V 7) (V 8))) := by
    have hb := p.one_cost 2 8 7 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_HRS : (93/1000) ≤ (sarea (V 1) (V 8) (V 9)) := by
    have hb := p.signed_clearance 1 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AQR : (-(sarea (V 0) (V 7) (V 8))) ≤ (787601686257/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 7 8 false
      [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((787601686257/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ERS : (93/1000) ≤ (-(sarea (V 4) (V 8) (V 9))) := by
    have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AER : (279/1000) ≤ (-(sarea (V 0) (V 4) (V 8))) := by
    have hb := p.one_cost 0 8 4 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EQR : (93/1000) ≤ (sarea (V 4) (V 7) (V 8)) := by
    have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACR : (279/1000) ≤ (sarea (V 0) (V 3) (V 8)) := by
    have hb := p.one_cost 0 3 8 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCP : (93/1000) ≤ (sarea (V 2) (V 3) (V 6)) := by
    have hb := p.signed_clearance 2 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CPR : (-(sarea (V 3) (V 6) (V 8))) ≤ (74778082361/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 8 false
      [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((74778082361/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACP : (sarea (V 0) (V 3) (V 6)) ≤ (171700629771/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 6 true
      [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((171700629771/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABR : (sarea (V 0) (V 2) (V 8)) ≤ (13341892531/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((13341892531/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCE : (sarea (V 2) (V 3) (V 4)) ≤ (19122606239/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 4 true
      [(1,[2, 3]), (-1,[1, 3])] ((19122606239/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BPR : (93/1000) ≤ (-(sarea (V 2) (V 6) (V 8))) := by
    have hb := p.signed_clearance 2 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BER : (279/1000) ≤ (-(sarea (V 2) (V 4) (V 8))) := by
    have hb := p.one_cost 2 8 4 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BEP : (93/1000) ≤ (sarea (V 2) (V 4) (V 6)) := by
    have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACE : (sarea (V 0) (V 3) (V 4)) ≤ (42916676143/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 4 true
      [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((42916676143/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ACF : (93/1000) ≤ (sarea (V 0) (V 3) (V 5)) := by
    have hb := p.signed_clearance 0 3 5 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CER : (279/1000) ≤ (-(sarea (V 3) (V 4) (V 8))) := by
    have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CEF : (sarea (V 3) (V 4) (V 5)) ≤ (165205142801/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 5 true
      [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((165205142801/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EQS : (93/1000) ≤ (sarea (V 4) (V 7) (V 9)) := by
    have hb := p.signed_clearance 4 7 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PQR : (279/1000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hb := p.one_cost 6 8 7 9 (by decide) (triangleTests_sound (a := 6) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EPQ : (-(sarea (V 4) (V 6) (V 7))) ≤ (16848710783/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 7 false
      [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8])] ((16848710783/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_PQS : (-(sarea (V 6) (V 7) (V 9))) ≤ (352032453089/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 7 9 false
      [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12])] ((352032453089/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_PQR : (-(sarea (V 6) (V 7) (V 8))) ≤ (101890975319/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 7 8 false
      [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10])] ((101890975319/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_PRS : (93/1000) ≤ (sarea (V 6) (V 8) (V 9)) := by
    have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABE : (sarea (V 0) (V 2) (V 4)) ≤ (5232503419/10000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 4 true
      [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((5232503419/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AEH : (93/1000) ≤ (sarea (V 0) (V 4) (V 1)) := by
    have hb := p.signed_clearance 0 4 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACE : (279/1000) ≤ (sarea (V 0) (V 3) (V 4)) := by
    have hb := p.one_cost 0 3 4 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCH : (93/1000) ≤ (sarea (V 2) (V 3) (V 1)) := by
    have hb := p.signed_clearance 2 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BEH : (279/1000) ≤ (sarea (V 2) (V 4) (V 1)) := by
    have hb := p.one_cost 2 4 1 6 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCE : (93/1000) ≤ (sarea (V 2) (V 3) (V 4)) := by
    have hb := p.signed_clearance 2 3 4 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CPS : (-(sarea (V 3) (V 6) (V 9))) ≤ (4662815729/15625000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 9 false
      [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((4662815729/15625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCS : (sarea (V 2) (V 3) (V 9)) ≤ (2194018541/10000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 9 true
      [(1,[2, 13]), (-1,[1, 13])] ((2194018541/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BPS : (93/1000) ≤ (-(sarea (V 2) (V 6) (V 9))) := by
    have hb := p.signed_clearance 2 6 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BES : (93/1000) ≤ (-(sarea (V 2) (V 4) (V 9))) := by
    have hb := p.signed_clearance 2 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCS : (93/1000) ≤ (sarea (V 2) (V 3) (V 9)) := by
    have hb := p.signed_clearance 2 3 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABP : (93/1000) ≤ (sarea (V 0) (V 2) (V 6)) := by
    have hb := p.signed_clearance 0 2 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACS : (sarea (V 0) (V 3) (V 9)) ≤ (12852008499/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 9 true
      [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12852008499/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ABS : (279/1000) ≤ (sarea (V 0) (V 2) (V 9)) := by
    have hb := p.one_cost 0 2 9 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 9) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CQR : (-(sarea (V 3) (V 7) (V 8))) ≤ (134480482263/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((134480482263/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABS : (sarea (V 0) (V 2) (V 9)) ≤ (192907750431/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 9 true
      [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((192907750431/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CPS : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 9))) := by
    have hb := p.signed_clearance 3 6 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABE : (279/1000) ≤ (sarea (V 0) (V 2) (V 4)) := by
    have hb := p.one_cost 0 2 4 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 4) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABP : (sarea (V 0) (V 2) (V 6)) ≤ (70842221967/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 6 true
      [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((70842221967/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AEP : (93/1000) ≤ (-(sarea (V 0) (V 4) (V 6))) := by
    have hb := p.signed_clearance 0 4 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BEP : (sarea (V 2) (V 4) (V 6)) ≤ (359490934321/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 6 true
      [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((359490934321/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APS : (sarea (V 0) (V 6) (V 9)) ≤ (47193469377/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 9 true
      [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((47193469377/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BPS : (-(sarea (V 2) (V 6) (V 9))) ≤ (8827596151/25000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 6 9 false
      [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((8827596151/25000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BPR : (-(sarea (V 2) (V 6) (V 8))) ≤ (365844139/781250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 6 8 false
      [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((365844139/781250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HPR : (sarea (V 1) (V 6) (V 8)) ≤ (7114992119/15625000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 6 8 true
      [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((7114992119/15625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CEF : (279/1000) ≤ (sarea (V 3) (V 4) (V 5)) := by
    have hb := p.one_cost 3 4 5 6 (by decide) (triangleTests_sound (a := 3) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CEP : (sarea (V 3) (V 4) (V 6)) ≤ (56664045031/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 6 true
      [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((56664045031/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFP : (-(sarea (V 3) (V 5) (V 6))) ≤ (65074302439/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 6 false
      [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((65074302439/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EFP : (93/1000) ≤ (sarea (V 4) (V 5) (V 6)) := by
    have hb := p.signed_clearance 4 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CEH : (279/1000) ≤ (sarea (V 3) (V 4) (V 1)) := by
    have hb := p.one_cost 3 4 1 6 (by decide) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CEH : (sarea (V 3) (V 4) (V 1)) ≤ (440024734019/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 1 true
      [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((440024734019/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CHP : (-(sarea (V 3) (V 1) (V 6))) ≤ (194722944571/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 6 false
      [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((194722944571/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EHP : (sarea (V 4) (V 1) (V 6)) ≤ (9715736401/15625000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 6 true
      [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((9715736401/15625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CER : (-(sarea (V 3) (V 4) (V 8))) ≤ (341/1000) := by
    have hb := p.outer_ceiling
    change sarea (V 4) (V 3) (V 8) < 341/1000 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CES : (93/1000) ≤ (-(sarea (V 3) (V 4) (V 9))) := by
    have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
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
  have hhi_ERS : (-(sarea (V 4) (V 8) (V 9))) ≤ (9559405659/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 8 9 false
      [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((9559405659/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFR : (-(sarea (V 3) (V 5) (V 8))) ≤ (269601529/390625000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((269601529/390625000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CHR : (279/1000) ≤ (-(sarea (V 3) (V 1) (V 8))) := by
    have hb := p.one_cost 3 8 1 6 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CHR : (-(sarea (V 3) (V 1) (V 8))) ≤ (677603046097/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 8 false
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((677603046097/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CHS : (279/1000) ≤ (-(sarea (V 3) (V 1) (V 9))) := by
    have hb := p.one_cost 3 9 1 6 (by decide) (triangleTests_sound (a := 3) (b := 9) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CHS : (-(sarea (V 3) (V 1) (V 9))) ≤ (149752262517/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 9 false
      [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((149752262517/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_QRS : (-(sarea (V 7) (V 8) (V 9))) ≤ (32617553679/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((32617553679/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_PQS : (93/1000) ≤ (-(sarea (V 6) (V 7) (V 9))) := by
    have hb := p.signed_clearance 6 7 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,7,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_PRS : (sarea (V 6) (V 8) (V 9)) ≤ (22800110457/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 8 9 true
      [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((22800110457/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABC : (sarea (V 0) (V 2) (V 3)) ≤ (9466324483/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 3 true
      [(-1,[0, 1]), (1,[0, 2])] ((9466324483/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACQ : (sarea (V 0) (V 3) (V 7)) ≤ (705210644639/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 7 true
      [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((705210644639/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCQ : (sarea (V 2) (V 3) (V 7)) ≤ (21887/50000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 7 true
      [(1,[2, 9]), (-1,[1, 9])] ((21887/50000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCR : (sarea (V 2) (V 3) (V 8)) ≤ (279/2000) := by
    have hb := p.bottom_ear_ceiling
    norm_num [sixConfig,nConfig,sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABF : (sarea (V 0) (V 2) (V 5)) ≤ (288314927139/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((288314927139/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ARS : (sarea (V 0) (V 8) (V 9)) ≤ (288815619023/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 8 9 true
      [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((288815619023/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BRS : (sarea (V 2) (V 8) (V 9)) ≤ (59597328277/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 8 9 true
      [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((59597328277/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACH : (sarea (V 0) (V 3) (V 1)) ≤ (19363786607/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 1 true
      [(1,[2, 5]), (-1,[0, 2])] ((19363786607/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AEH : (sarea (V 0) (V 4) (V 1)) ≤ (134453/200000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 1 true
      [(1,[5]), (-1,[0])] ((134453/200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACF : (sarea (V 0) (V 3) (V 5)) ≤ (26899369199/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 5 true
      [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((26899369199/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AFH : (sarea (V 0) (V 5) (V 1)) ≤ (26671844969/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((26671844969/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFH : (sarea (V 3) (V 5) (V 1)) ≤ (10791072517/25000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((10791072517/25000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AHP : (-(sarea (V 0) (V 1) (V 6))) ≤ (38863774103/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 6 false
      [(1,[5, 6]), (-1,[0, 6])] ((38863774103/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AER : (-(sarea (V 0) (V 4) (V 8))) ≤ (41331/62500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((41331/62500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AHR : (-(sarea (V 0) (V 1) (V 8))) ≤ (134453/200000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 8 false
      [(1,[5, 10]), (-1,[0, 10])] ((134453/200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EHR : (279/1000) ≤ (sarea (V 4) (V 1) (V 8)) := by
    have hb := p.one_cost 4 1 8 9 (by decide) (triangleTests_sound (a := 4) (b := 1) (c := 8) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EHR : (sarea (V 4) (V 1) (V 8)) ≤ (4138581/6250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 8 true
      [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((4138581/6250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APR : (sarea (V 0) (V 6) (V 8)) ≤ (2492662669/15625000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 8 true
      [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((2492662669/15625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EPR : (sarea (V 4) (V 6) (V 8)) ≤ (422526813/976562500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 8 true
      [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((422526813/976562500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCP : (sarea (V 2) (V 3) (V 6)) ≤ (13013638121/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 6 true
      [(1,[2, 7]), (-1,[1, 7])] ((13013638121/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BER : (-(sarea (V 2) (V 4) (V 8))) ≤ (1112919837/1953125000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((1112919837/1953125000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BES : (-(sarea (V 2) (V 4) (V 9))) ≤ (39478008229/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 9 false
      [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((39478008229/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCH : (sarea (V 2) (V 3) (V 1)) ≤ (19362531533/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 1 true
      [(1,[2, 5]), (-1,[1, 5])] ((19362531533/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BQR : (-(sarea (V 2) (V 7) (V 8))) ≤ (760154800887/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 7 8 false
      [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((760154800887/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BFH : (sarea (V 2) (V 5) (V 1)) ≤ (374707679789/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 1 true
      [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((374707679789/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BFR : (-(sarea (V 2) (V 5) (V 8))) ≤ (26927/31250) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 5 8 false
      [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26927/31250))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHR : (sarea (V 5) (V 1) (V 8)) ≤ (214933784119/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 8 true
      [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((214933784119/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EHS : (93/1000) ≤ (sarea (V 4) (V 1) (V 9)) := by
    have hb := p.signed_clearance 4 1 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EHS : (sarea (V 4) (V 1) (V 9)) ≤ (255829695009/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 9 true
      [(-1,[13]), (-1,[5, 12]), (1,[5]), (1,[3, 12])] ((255829695009/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CPQ : (-(sarea (V 3) (V 6) (V 7))) ≤ (407873240893/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 7 false
      [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((407873240893/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EPQ : (93/1000) ≤ (-(sarea (V 4) (V 6) (V 7))) := by
    have hb := p.signed_clearance 4 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EQR : (sarea (V 4) (V 7) (V 8)) ≤ (16492327581/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHP : (sarea (V 5) (V 1) (V 6)) ≤ (82313834981/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 6 true
      [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((82313834981/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHQ : (sarea (V 5) (V 1) (V 7)) ≤ (7567816299/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 7 true
      [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((7567816299/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_FPQ : (93/1000) ≤ (sarea (V 5) (V 6) (V 7)) := by
    have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_HPQ : (sarea (V 1) (V 6) (V 7)) ≤ (613855402041/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 6 7 true
      [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8])] ((613855402041/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HQR : (-(sarea (V 1) (V 7) (V 8))) ≤ (713264294941/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 7 8 false
      [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((713264294941/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HRS : (sarea (V 1) (V 8) (V 9)) ≤ (28719240263/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 8 9 true
      [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((28719240263/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CHQ : (-(sarea (V 3) (V 1) (V 7))) ≤ (840209522289/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 7 false
      [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((840209522289/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABH : (sarea (V 0) (V 2) (V 1)) ≤ (1106144831/8000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 1 true
      [(1,[1, 5]), (-1,[0, 1])] ((1106144831/8000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FRS : (sarea (V 5) (V 8) (V 9)) ≤ (22250225491/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 8 9 true
      [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((22250225491/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EQS : (sarea (V 4) (V 7) (V 9)) ≤ (224589338691/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BEH : (sarea (V 2) (V 4) (V 1)) ≤ (862443907/976562500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 1 true
      [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((862443907/976562500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hr0 : (sarea (V 0) (V 2) (V 4)) = (sarea (V 0) (V 2) (V 6)) + (-(sarea (V 0) (V 4) (V 6))) + (sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr2 : (sarea (V 0) (V 2) (V 9)) = (sarea (V 0) (V 2) (V 6)) + (sarea (V 0) (V 6) (V 9)) + (-(sarea (V 2) (V 6) (V 9))) := by
    simp [sarea]; ring
  have hr6 : (sarea (V 0) (V 3) (V 9)) = (sarea (V 0) (V 3) (V 6)) + (sarea (V 0) (V 6) (V 9)) + (-(sarea (V 3) (V 6) (V 9))) := by
    simp [sarea]; ring
  have hr14 : (-(sarea (V 2) (V 1) (V 8))) = (-(sarea (V 2) (V 1) (V 6))) + (-(sarea (V 2) (V 6) (V 8))) + (sarea (V 1) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr17 : (sarea (V 3) (V 4) (V 5)) = (sarea (V 3) (V 4) (V 6)) + (-(sarea (V 3) (V 5) (V 6))) + (sarea (V 4) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr18 : (sarea (V 3) (V 4) (V 1)) = (sarea (V 3) (V 4) (V 6)) + (-(sarea (V 3) (V 1) (V 6))) + (sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr19 : (-(sarea (V 3) (V 4) (V 8))) = (-(sarea (V 3) (V 4) (V 9))) + (sarea (V 3) (V 8) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr21 : (-(sarea (V 3) (V 5) (V 8))) = (-(sarea (V 3) (V 5) (V 6))) + (-(sarea (V 3) (V 6) (V 8))) + (sarea (V 5) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr24 : (-(sarea (V 3) (V 1) (V 8))) = (-(sarea (V 3) (V 1) (V 6))) + (-(sarea (V 3) (V 6) (V 8))) + (sarea (V 1) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr25 : (-(sarea (V 3) (V 1) (V 9))) = (-(sarea (V 3) (V 1) (V 6))) + (-(sarea (V 3) (V 6) (V 9))) + (sarea (V 1) (V 6) (V 9)) := by
    simp [sarea]; ring
  have hr26 : (-(sarea (V 3) (V 7) (V 8))) = (-(sarea (V 3) (V 7) (V 9))) + (sarea (V 3) (V 8) (V 9)) + (-(sarea (V 7) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr32 : (-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 6) (V 7) (V 9))) + (sarea (V 6) (V 8) (V 9)) + (-(sarea (V 7) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr34 : (sarea (V 0) (V 2) (V 4))*(sarea (V 0) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(sarea (V 0) (V 4) (V 1)) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 4)) := by
    simp [sarea]; ring
  have hr50 : (sarea (V 0) (V 2) (V 6))*(sarea (V 0) (V 3) (V 9)) = (sarea (V 0) (V 2) (V 3))*(sarea (V 0) (V 6) (V 9)) + (sarea (V 0) (V 2) (V 9))*(sarea (V 0) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr70 : (sarea (V 0) (V 2) (V 5))*(-(sarea (V 0) (V 1) (V 7))) = (sarea (V 0) (V 2) (V 1))*(-(sarea (V 0) (V 5) (V 7))) + (sarea (V 0) (V 2) (V 7))*(sarea (V 0) (V 5) (V 1)) := by
    simp [sarea]; ring
  have hr82 : (sarea (V 0) (V 2) (V 7))*(-(sarea (V 0) (V 1) (V 8))) = (sarea (V 0) (V 2) (V 1))*(-(sarea (V 0) (V 7) (V 8))) + (sarea (V 0) (V 2) (V 8))*(-(sarea (V 0) (V 1) (V 7))) := by
    simp [sarea]; ring
  have hr122 : (sarea (V 0) (V 3) (V 8))*(sarea (V 0) (V 6) (V 9)) = (sarea (V 0) (V 3) (V 6))*(sarea (V 0) (V 8) (V 9)) + (sarea (V 0) (V 3) (V 9))*(sarea (V 0) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr160 : (sarea (V 0) (V 2) (V 4))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(sarea (V 2) (V 4) (V 1)) + (sarea (V 0) (V 2) (V 1))*(sarea (V 2) (V 3) (V 4)) := by
    simp [sarea]; ring
  have hr199 : (sarea (V 0) (V 2) (V 7))*(-(sarea (V 2) (V 5) (V 8))) = (sarea (V 0) (V 2) (V 5))*(-(sarea (V 2) (V 7) (V 8))) + (sarea (V 0) (V 2) (V 8))*(-(sarea (V 2) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr218 : (sarea (V 2) (V 3) (V 4))*(-(sarea (V 2) (V 6) (V 8))) = (sarea (V 2) (V 3) (V 6))*(-(sarea (V 2) (V 4) (V 8))) + (sarea (V 2) (V 3) (V 8))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr219 : (sarea (V 2) (V 3) (V 4))*(-(sarea (V 2) (V 6) (V 9))) = (sarea (V 2) (V 3) (V 6))*(-(sarea (V 2) (V 4) (V 9))) + (sarea (V 2) (V 3) (V 9))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr268 : (sarea (V 0) (V 3) (V 8))*(sarea (V 2) (V 3) (V 4)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 4) (V 8))) + (sarea (V 0) (V 3) (V 4))*(sarea (V 2) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr280 : (sarea (V 0) (V 3) (V 8))*(sarea (V 2) (V 3) (V 6)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 6) (V 8))) + (sarea (V 0) (V 3) (V 6))*(sarea (V 2) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr281 : (sarea (V 0) (V 3) (V 9))*(sarea (V 2) (V 3) (V 6)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 6) (V 9))) + (sarea (V 0) (V 3) (V 6))*(sarea (V 2) (V 3) (V 9)) := by
    simp [sarea]; ring
  have hr282 : (sarea (V 0) (V 3) (V 8))*(sarea (V 2) (V 3) (V 7)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 7) (V 8))) + (sarea (V 0) (V 3) (V 7))*(sarea (V 2) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr288 : (sarea (V 0) (V 3) (V 4))*(-(sarea (V 3) (V 5) (V 8))) = (sarea (V 0) (V 3) (V 5))*(-(sarea (V 3) (V 4) (V 8))) + (sarea (V 0) (V 3) (V 8))*(sarea (V 3) (V 4) (V 5)) := by
    simp [sarea]; ring
  have hr528 : (-(sarea (V 0) (V 5) (V 7)))*(sarea (V 2) (V 5) (V 1)) = (sarea (V 0) (V 2) (V 5))*(sarea (V 5) (V 1) (V 7)) + (sarea (V 0) (V 5) (V 1))*(-(sarea (V 2) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr600 : (-(sarea (V 2) (V 5) (V 7)))*(sarea (V 5) (V 1) (V 8)) = (sarea (V 2) (V 5) (V 1))*(-(sarea (V 5) (V 7) (V 8))) + (-(sarea (V 2) (V 5) (V 8)))*(sarea (V 5) (V 1) (V 7)) := by
    simp [sarea]; ring
  have hr669 : (-(sarea (V 0) (V 1) (V 7)))*(sarea (V 3) (V 5) (V 1)) = (sarea (V 0) (V 3) (V 1))*(sarea (V 5) (V 1) (V 7)) + (sarea (V 0) (V 5) (V 1))*(-(sarea (V 3) (V 1) (V 7))) := by
    simp [sarea]; ring
  have hr691 : (-(sarea (V 0) (V 1) (V 7)))*(sarea (V 5) (V 1) (V 8)) = (sarea (V 0) (V 5) (V 1))*(-(sarea (V 1) (V 7) (V 8))) + (-(sarea (V 0) (V 1) (V 8)))*(sarea (V 5) (V 1) (V 7)) := by
    simp [sarea]; ring
  have hr786 : (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr803 : (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 1) (V 6) (V 8)) = (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr838 : (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) = (sarea (V 3) (V 4) (V 6))*(sarea (V 5) (V 1) (V 6)) + (-(sarea (V 3) (V 5) (V 6)))*(sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr848 : (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 5) (V 6) (V 7)) = (-(sarea (V 3) (V 5) (V 6)))*(sarea (V 1) (V 6) (V 7)) + (-(sarea (V 3) (V 6) (V 7)))*(sarea (V 5) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr972 : (sarea (V 4) (V 7) (V 9))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 4) (V 6) (V 7)))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 4) (V 7) (V 8))*(-(sarea (V 6) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr1023 : (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) = (-(sarea (V 0) (V 4) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(sarea (V 4) (V 7) (V 8)) := by
    simp [sarea]; ring
  have hr1064 : (sarea (V 2) (V 8) (V 9))*(-(sarea (V 5) (V 7) (V 8))) = (-(sarea (V 2) (V 5) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (-(sarea (V 2) (V 7) (V 8)))*(sarea (V 5) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr1078 : (-(sarea (V 3) (V 7) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) = (-(sarea (V 3) (V 4) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 3) (V 8) (V 9))*(sarea (V 4) (V 7) (V 8)) := by
    simp [sarea]; ring
  have hr1084 : (sarea (V 3) (V 8) (V 9))*(-(sarea (V 5) (V 7) (V 8))) = (-(sarea (V 3) (V 5) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) + (-(sarea (V 3) (V 7) (V 8)))*(sarea (V 5) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr1098 : (-(sarea (V 4) (V 8) (V 9)))*(-(sarea (V 6) (V 7) (V 8))) = (sarea (V 4) (V 6) (V 8))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 4) (V 7) (V 8))*(sarea (V 6) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr1101 : (-(sarea (V 5) (V 7) (V 8)))*(sarea (V 1) (V 8) (V 9)) = (sarea (V 5) (V 1) (V 8))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 5) (V 8) (V 9))*(-(sarea (V 1) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr1107 : (sarea (V 0) (V 2) (V 9))*(-(sarea (V 3) (V 6) (V 9))) = (sarea (V 0) (V 3) (V 9))*(-(sarea (V 2) (V 6) (V 9))) + (sarea (V 0) (V 6) (V 9))*(sarea (V 2) (V 3) (V 9)) := by
    simp [sarea]; ring
  have hr1230 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 4)) + -1*(sarea (V 0) (V 2) (V 4)) + -1*(sarea (V 2) (V 3) (V 4)) = 0 := by
    simp [sarea]; ring
  have hr1238 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 7)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(sarea (V 2) (V 3) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1241 : (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 3) (V 8)) + 1*(sarea (V 0) (V 2) (V 8)) + 1*(sarea (V 2) (V 3) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1260 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(-(sarea (V 0) (V 5) (V 7))) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 2) (V 5) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1282 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 8)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 0) (V 2) (V 9)) + -1*(sarea (V 2) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1286 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 4)) + 1*(sarea (V 0) (V 4) (V 1)) + -1*(sarea (V 0) (V 3) (V 1)) + -1*(sarea (V 3) (V 4) (V 1)) = 0 := by
    simp [sarea]; ring
  have hr1296 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 0) (V 3) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) = 0 := by
    simp [sarea]; ring
  have hr1307 : (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(-(sarea (V 0) (V 1) (V 6))) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(-(sarea (V 3) (V 1) (V 6))) = 0 := by
    simp [sarea]; ring
  have hr1324 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 8)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 0) (V 3) (V 9)) + -1*(sarea (V 3) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1340 : (0 : ℝ) + 1*(sarea (V 0) (V 4) (V 1)) + -1*(-(sarea (V 0) (V 1) (V 8))) + 1*(-(sarea (V 0) (V 4) (V 8))) + -1*(sarea (V 4) (V 1) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1347 : (0 : ℝ) + 1*(-(sarea (V 0) (V 4) (V 6))) + -1*(sarea (V 0) (V 6) (V 8)) + -1*(-(sarea (V 0) (V 4) (V 8))) + 1*(sarea (V 4) (V 6) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1392 : (0 : ℝ) + 1*(sarea (V 0) (V 6) (V 8)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 0) (V 6) (V 9)) + -1*(sarea (V 6) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1401 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + -1*(sarea (V 2) (V 4) (V 6)) + 1*(sarea (V 2) (V 3) (V 6)) + 1*(sarea (V 3) (V 4) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr1405 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(-(sarea (V 2) (V 4) (V 8))) + 1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 4) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1407 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(-(sarea (V 2) (V 4) (V 9))) + 1*(sarea (V 2) (V 3) (V 9)) + -1*(-(sarea (V 3) (V 4) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr1419 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 1)) + 1*(-(sarea (V 2) (V 1) (V 6))) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(-(sarea (V 3) (V 1) (V 6))) = 0 := by
    simp [sarea]; ring
  have hr1431 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 7)) + 1*(-(sarea (V 2) (V 7) (V 8))) + 1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1468 : (0 : ℝ) + 1*(sarea (V 2) (V 5) (V 1)) + -1*(-(sarea (V 2) (V 1) (V 8))) + 1*(-(sarea (V 2) (V 5) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1512 : (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 1)) + -1*(-(sarea (V 3) (V 1) (V 9))) + 1*(-(sarea (V 3) (V 4) (V 9))) + -1*(sarea (V 4) (V 1) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1515 : (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 6)) + 1*(-(sarea (V 3) (V 6) (V 7))) + 1*(sarea (V 3) (V 4) (V 7)) + -1*(-(sarea (V 4) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1521 : (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 7)) + 1*(-(sarea (V 3) (V 7) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1530 : (0 : ℝ) + 1*(sarea (V 3) (V 5) (V 1)) + -1*(-(sarea (V 3) (V 1) (V 8))) + 1*(-(sarea (V 3) (V 5) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1561 : (0 : ℝ) + 1*(-(sarea (V 3) (V 6) (V 7))) + 1*(-(sarea (V 3) (V 7) (V 9))) + -1*(-(sarea (V 3) (V 6) (V 9))) + -1*(-(sarea (V 6) (V 7) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr1588 : (0 : ℝ) + 1*(sarea (V 4) (V 1) (V 6)) + 1*(sarea (V 4) (V 6) (V 8)) + -1*(sarea (V 4) (V 1) (V 8)) + -1*(sarea (V 1) (V 6) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1598 : (0 : ℝ) + -1*(-(sarea (V 4) (V 6) (V 7))) + 1*(sarea (V 4) (V 7) (V 8)) + -1*(sarea (V 4) (V 6) (V 8)) + 1*(-(sarea (V 6) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1607 : (0 : ℝ) + -1*(sarea (V 5) (V 1) (V 6)) + -1*(sarea (V 5) (V 6) (V 7)) + 1*(sarea (V 5) (V 1) (V 7)) + 1*(sarea (V 1) (V 6) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1608 : (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 6)) + 1*(sarea (V 5) (V 6) (V 8)) + -1*(sarea (V 5) (V 1) (V 8)) + -1*(sarea (V 1) (V 6) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1612 : (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 7)) + -1*(-(sarea (V 5) (V 7) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) + 1*(-(sarea (V 1) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1631 : (0 : ℝ) + -1*(sarea (V 1) (V 6) (V 8)) + -1*(sarea (V 1) (V 8) (V 9)) + 1*(sarea (V 1) (V 6) (V 9)) + 1*(sarea (V 6) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1859 : 0 ≤ (0 : ℝ) + 11*(-(sarea (V 2) (V 4) (V 9))) + -3*(sarea (V 2) (V 3) (V 4)) + -3*(-(sarea (V 2) (V 4) (V 8))) := by
    have hb := (p.barycentric_line (V 2) (V 4)).2
    change 11*sarea (V 2) (V 4) (V 9) ≤ max (3*sarea (V 2) (V 4) (V 3)) (5*sarea (V 2) (V 4) (V 3)) + max (3*sarea (V 2) (V 4) (V 4)) (5*sarea (V 2) (V 4) (V 4)) + max (3*sarea (V 2) (V 4) (V 8)) (5*sarea (V 2) (V 4) (V 8)) at hb
    have hcC : 5*Bracket.eval W (2,4,3) ≤ 3*Bracket.eval W (2,4,3) := by
      have hd : Bracket.eval W (2,4,3) < 0 := (show OrientHolds false (Bracket.eval W (2,4,3)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 2) (V 4) (V 3) ≤ 3*sarea (V 2) (V 4) (V 3) at hcC
    have hcR : 5*Bracket.eval W (2,4,8) ≤ 3*Bracket.eval W (2,4,8) := by
      have hd : Bracket.eval W (2,4,8) < 0 := (show OrientHolds false (Bracket.eval W (2,4,8)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 2) (V 4) (V 8) ≤ 3*sarea (V 2) (V 4) (V 8) at hcR
    simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hcC, max_eq_left hcR] at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hr1940 : 0 ≤ (0 : ℝ) + -11*(sarea (V 1) (V 8) (V 9)) + -3*(-(sarea (V 3) (V 1) (V 8))) + 5*(sarea (V 4) (V 1) (V 8)) := by
    have hb := (p.barycentric_line (V 1) (V 8)).2
    change 11*sarea (V 1) (V 8) (V 9) ≤ max (3*sarea (V 1) (V 8) (V 3)) (5*sarea (V 1) (V 8) (V 3)) + max (3*sarea (V 1) (V 8) (V 4)) (5*sarea (V 1) (V 8) (V 4)) + max (3*sarea (V 1) (V 8) (V 8)) (5*sarea (V 1) (V 8) (V 8)) at hb
    have hcC : 5*Bracket.eval W (1,8,3) ≤ 3*Bracket.eval W (1,8,3) := by
      have hd : Bracket.eval W (1,8,3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 1) (V 8) (V 3) ≤ 3*sarea (V 1) (V 8) (V 3) at hcC
    have hcE : 3*Bracket.eval W (1,8,4) ≤ 5*Bracket.eval W (1,8,4) := by
      have hd : 0 < Bracket.eval W (1,8,4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 3*sarea (V 1) (V 8) (V 4) ≤ 5*sarea (V 1) (V 8) (V 4) at hcE
    simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hcC, max_eq_right hcE] at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hr1943 : 0 ≤ (0 : ℝ) + -3*(-(sarea (V 3) (V 1) (V 9))) + 5*(sarea (V 4) (V 1) (V 9)) + -3*(sarea (V 1) (V 8) (V 9)) := by
    have hb := (p.barycentric_line (V 1) (V 9)).2
    change 11*sarea (V 1) (V 9) (V 9) ≤ max (3*sarea (V 1) (V 9) (V 3)) (5*sarea (V 1) (V 9) (V 3)) + max (3*sarea (V 1) (V 9) (V 4)) (5*sarea (V 1) (V 9) (V 4)) + max (3*sarea (V 1) (V 9) (V 8)) (5*sarea (V 1) (V 9) (V 8)) at hb
    have hcC : 5*Bracket.eval W (1,9,3) ≤ 3*Bracket.eval W (1,9,3) := by
      have hd : Bracket.eval W (1,9,3) < 0 := (show OrientHolds false (Bracket.eval W (1,9,3)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 1) (V 9) (V 3) ≤ 3*sarea (V 1) (V 9) (V 3) at hcC
    have hcE : 3*Bracket.eval W (1,9,4) ≤ 5*Bracket.eval W (1,9,4) := by
      have hd : 0 < Bracket.eval W (1,9,4) := (show OrientHolds true (Bracket.eval W (1,9,4)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 3*sarea (V 1) (V 9) (V 4) ≤ 5*sarea (V 1) (V 9) (V 4) at hcE
    have hcR : 5*Bracket.eval W (1,9,8) ≤ 3*Bracket.eval W (1,9,8) := by
      have hd : Bracket.eval W (1,9,8) < 0 := (show OrientHolds false (Bracket.eval W (1,9,8)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 1) (V 9) (V 8) ≤ 3*sarea (V 1) (V 9) (V 8) at hcR
    simp only [max_eq_left hcC, max_eq_right hcE, max_eq_left hcR] at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hc0 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 4)) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(-(sarea (V 0) (V 4) (V 6))) + -1*(sarea (V 2) (V 4) (V 6)) := by
    linear_combination (-1) * hr0
  have hc4 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(sarea (V 0) (V 2) (V 9)) + -1*(sarea (V 0) (V 6) (V 9)) + -1*(-(sarea (V 2) (V 6) (V 9))) := by
    linear_combination (-1) * hr2
  have hc12 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 6)) + 1*(sarea (V 0) (V 3) (V 9)) + -1*(sarea (V 0) (V 6) (V 9)) + -1*(-(sarea (V 3) (V 6) (V 9))) := by
    linear_combination (-1) * hr6
  have hc28 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 2) (V 1) (V 6))) + 1*(-(sarea (V 2) (V 1) (V 8))) + -1*(-(sarea (V 2) (V 6) (V 8))) + -1*(sarea (V 1) (V 6) (V 8)) := by
    linear_combination (-1) * hr14
  have hc34 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 5)) + -1*(sarea (V 3) (V 4) (V 6)) + -1*(-(sarea (V 3) (V 5) (V 6))) + -1*(sarea (V 4) (V 5) (V 6)) := by
    linear_combination (-1) * hr17
  have hc36 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 1)) + -1*(sarea (V 3) (V 4) (V 6)) + -1*(-(sarea (V 3) (V 1) (V 6))) + -1*(sarea (V 4) (V 1) (V 6)) := by
    linear_combination (-1) * hr18
  have hc38 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 9))) + -1*(sarea (V 3) (V 8) (V 9)) + -1*(-(sarea (V 4) (V 8) (V 9))) := by
    linear_combination (-1) * hr19
  have hc42 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 5) (V 6))) + 1*(-(sarea (V 3) (V 5) (V 8))) + -1*(-(sarea (V 3) (V 6) (V 8))) + -1*(sarea (V 5) (V 6) (V 8)) := by
    linear_combination (-1) * hr21
  have hc48 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 1) (V 6))) + 1*(-(sarea (V 3) (V 1) (V 8))) + -1*(-(sarea (V 3) (V 6) (V 8))) + -1*(sarea (V 1) (V 6) (V 8)) := by
    linear_combination (-1) * hr24
  have hc50 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 1) (V 6))) + 1*(-(sarea (V 3) (V 1) (V 9))) + -1*(-(sarea (V 3) (V 6) (V 9))) + -1*(sarea (V 1) (V 6) (V 9)) := by
    linear_combination (-1) * hr25
  have hc52 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 7) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 9))) + -1*(sarea (V 3) (V 8) (V 9)) + -1*(-(sarea (V 7) (V 8) (V 9))) := by
    linear_combination (-1) * hr26
  have hc64 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 6) (V 7) (V 8))) + -1*(-(sarea (V 6) (V 7) (V 9))) + -1*(sarea (V 6) (V 8) (V 9)) + -1*(-(sarea (V 7) (V 8) (V 9))) := by
    linear_combination (-1) * hr32
  have hc66 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 4)) + 1*(sarea (V 0) (V 3) (V 4)) + -1*(sarea (V 2) (V 3) (V 4)) := by
    linear_combination -hr1230
  have hc74 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(sarea (V 0) (V 3) (V 7)) + -1*(sarea (V 2) (V 3) (V 7)) := by
    linear_combination -hr1238
  have hc77 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 2) (V 8)) + -1*(sarea (V 0) (V 3) (V 8)) + 1*(sarea (V 2) (V 3) (V 8)) := by
    linear_combination -hr1241
  have hc94 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 5)) + -1*(sarea (V 0) (V 2) (V 7)) + -1*(-(sarea (V 0) (V 5) (V 7))) + 1*(-(sarea (V 2) (V 5) (V 7))) := by
    linear_combination -hr1260
  have hc112 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 8)) + -1*(sarea (V 0) (V 2) (V 9)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 2) (V 8) (V 9)) := by
    linear_combination -hr1282
  have hc116 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 4)) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(sarea (V 0) (V 4) (V 1)) + -1*(sarea (V 3) (V 4) (V 1)) := by
    linear_combination -hr1286
  have hc124 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) := by
    linear_combination -hr1296
  have hc135 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(sarea (V 0) (V 3) (V 6)) + 1*(-(sarea (V 0) (V 1) (V 6))) + -1*(-(sarea (V 3) (V 1) (V 6))) := by
    linear_combination -hr1307
  have hc146 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 8)) + -1*(sarea (V 0) (V 3) (V 9)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 3) (V 8) (V 9)) := by
    linear_combination -hr1324
  have hc162 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 4) (V 1)) + 1*(-(sarea (V 0) (V 4) (V 8))) + -1*(-(sarea (V 0) (V 1) (V 8))) + -1*(sarea (V 4) (V 1) (V 8)) := by
    linear_combination -hr1340
  have hc169 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 0) (V 4) (V 6))) + -1*(-(sarea (V 0) (V 4) (V 8))) + -1*(sarea (V 0) (V 6) (V 8)) + 1*(sarea (V 4) (V 6) (V 8)) := by
    linear_combination -hr1347
  have hc212 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 6) (V 8)) + -1*(sarea (V 0) (V 6) (V 9)) + 1*(sarea (V 0) (V 8) (V 9)) + -1*(sarea (V 6) (V 8) (V 9)) := by
    linear_combination -hr1392
  have hc219 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(sarea (V 2) (V 4) (V 6)) + 1*(sarea (V 3) (V 4) (V 6)) := by
    linear_combination -hr1401
  have hc223 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 2) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) := by
    linear_combination -hr1405
  have hc225 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 9)) + 1*(-(sarea (V 2) (V 4) (V 9))) + -1*(-(sarea (V 3) (V 4) (V 9))) := by
    linear_combination -hr1407
  have hc237 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 1)) + 1*(sarea (V 2) (V 3) (V 6)) + 1*(-(sarea (V 2) (V 1) (V 6))) + -1*(-(sarea (V 3) (V 1) (V 6))) := by
    linear_combination -hr1419
  have hc249 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 7)) + 1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 2) (V 7) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 8))) := by
    linear_combination -hr1431
  have hc280 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 5) (V 1)) + 1*(-(sarea (V 2) (V 5) (V 8))) + -1*(-(sarea (V 2) (V 1) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) := by
    linear_combination -hr1468
  have hc310 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 1)) + 1*(-(sarea (V 3) (V 4) (V 9))) + -1*(-(sarea (V 3) (V 1) (V 9))) + -1*(sarea (V 4) (V 1) (V 9)) := by
    linear_combination -hr1512
  have hc313 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 6)) + 1*(sarea (V 3) (V 4) (V 7)) + 1*(-(sarea (V 3) (V 6) (V 7))) + -1*(-(sarea (V 4) (V 6) (V 7))) := by
    linear_combination -hr1515
  have hc319 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 4) (V 7)) + -1*(-(sarea (V 3) (V 4) (V 8))) + 1*(-(sarea (V 3) (V 7) (V 8))) + 1*(sarea (V 4) (V 7) (V 8)) := by
    linear_combination -hr1521
  have hc326 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 5) (V 1)) + 1*(-(sarea (V 3) (V 5) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) := by
    linear_combination -hr1530
  have hc345 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 6) (V 7))) + -1*(-(sarea (V 3) (V 6) (V 9))) + 1*(-(sarea (V 3) (V 7) (V 9))) + -1*(-(sarea (V 6) (V 7) (V 9))) := by
    linear_combination -hr1561
  have hc368 : 0 ≤ (0 : ℝ) + 1*(sarea (V 4) (V 1) (V 6)) + -1*(sarea (V 4) (V 1) (V 8)) + 1*(sarea (V 4) (V 6) (V 8)) + -1*(sarea (V 1) (V 6) (V 8)) := by
    linear_combination -hr1588
  have hc376 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 4) (V 6) (V 7))) + -1*(sarea (V 4) (V 6) (V 8)) + 1*(sarea (V 4) (V 7) (V 8)) + 1*(-(sarea (V 6) (V 7) (V 8))) := by
    linear_combination -hr1598
  have hc383 : 0 ≤ (0 : ℝ) + -1*(sarea (V 5) (V 1) (V 6)) + 1*(sarea (V 5) (V 1) (V 7)) + -1*(sarea (V 5) (V 6) (V 7)) + 1*(sarea (V 1) (V 6) (V 7)) := by
    linear_combination -hr1607
  have hc384 : 0 ≤ (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 6)) + -1*(sarea (V 5) (V 1) (V 8)) + 1*(sarea (V 5) (V 6) (V 8)) + -1*(sarea (V 1) (V 6) (V 8)) := by
    linear_combination -hr1608
  have hc388 : 0 ≤ (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 7)) + -1*(sarea (V 5) (V 1) (V 8)) + -1*(-(sarea (V 5) (V 7) (V 8))) + 1*(-(sarea (V 1) (V 7) (V 8))) := by
    linear_combination -hr1612
  have hc405 : 0 ≤ (0 : ℝ) + -1*(sarea (V 1) (V 6) (V 8)) + 1*(sarea (V 1) (V 6) (V 9)) + -1*(sarea (V 1) (V 8) (V 9)) + 1*(sarea (V 6) (V 8) (V 9)) := by
    linear_combination -hr1631
  have hc616 : 0 ≤ (0 : ℝ) + -3*(sarea (V 2) (V 3) (V 4)) + -3*(-(sarea (V 2) (V 4) (V 8))) + 11*(-(sarea (V 2) (V 4) (V 9))) := by
    linear_combination hr1859
  have hc660 : 0 ≤ (0 : ℝ) + -3*(-(sarea (V 3) (V 1) (V 8))) + 5*(sarea (V 4) (V 1) (V 8)) + -11*(sarea (V 1) (V 8) (V 9)) := by
    linear_combination hr1940
  have hc661 : 0 ≤ (0 : ℝ) + -3*(-(sarea (V 3) (V 1) (V 9))) + 5*(sarea (V 4) (V 1) (V 9)) + -3*(sarea (V 1) (V 8) (V 9)) := by
    linear_combination hr1943
  have hc672 : 0 ≤ ((-4017498917463/200000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 5) (V 1)) + (93/1000)*(-(sarea (V 0) (V 1) (V 7))) + (-93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-93/1000)*(sarea (V 5) (V 1) (V 7)) + (117598913091/200000000000)*(sarea (V 5) (V 1) (V 8)) + (-93/1000)*(-(sarea (V 1) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((117598913091/200000000000)-(-(sarea (V 0) (V 1) (V 7))))*((sarea (V 5) (V 1) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHQ) (sub_nonneg.mpr hlo_FHR)
    have hp1 : 0 ≤ ((sarea (V 0) (V 5) (V 1))-(93/1000))*((-(sarea (V 1) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFH) (sub_nonneg.mpr hlo_HQR)
    have hp2 : 0 ≤ ((-(sarea (V 0) (V 1) (V 8)))-(93/1000))*((sarea (V 5) (V 1) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AHR) (sub_nonneg.mpr hlo_FHQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr691
  have hc673 : 0 ≤ ((-4017498917463/200000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 3) (V 1)) + (-279/1000)*(sarea (V 0) (V 5) (V 1)) + (93/1000)*(-(sarea (V 0) (V 1) (V 7))) + (117598913091/200000000000)*(sarea (V 3) (V 5) (V 1)) + (-93/1000)*(-(sarea (V 3) (V 1) (V 7))) + (-93/1000)*(sarea (V 5) (V 1) (V 7)) := by
    have hp0 : 0 ≤ ((117598913091/200000000000)-(-(sarea (V 0) (V 1) (V 7))))*((sarea (V 3) (V 5) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHQ) (sub_nonneg.mpr hlo_CFH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 1))-(93/1000))*((sarea (V 5) (V 1) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACH) (sub_nonneg.mpr hlo_FHQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 5) (V 1))-(93/1000))*((-(sarea (V 3) (V 1) (V 7)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFH) (sub_nonneg.mpr hlo_CHQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr669
  have hc679 : 0 ≤ ((-3738563842437/100000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 5)) + (-93/1000)*(sarea (V 0) (V 5) (V 1)) + (93/1000)*(-(sarea (V 0) (V 5) (V 7))) + (58799611209/100000000000)*(sarea (V 2) (V 5) (V 1)) + (-93/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-93/1000)*(sarea (V 5) (V 1) (V 7)) := by
    have hp0 : 0 ≤ ((58799611209/100000000000)-(-(sarea (V 0) (V 5) (V 7))))*((sarea (V 2) (V 5) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AFQ) (sub_nonneg.mpr hlo_BFH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((sarea (V 5) (V 1) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hlo_FHQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 5) (V 1))-(93/1000))*((-(sarea (V 2) (V 5) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFH) (sub_nonneg.mpr hlo_BFQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr528
  have hc680 : 0 ≤ ((-7477098917463/200000000000000) : ℝ) + (117598913091/200000000000)*(sarea (V 0) (V 2) (V 5)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (-93/1000)*(sarea (V 0) (V 2) (V 7)) + (-93/1000)*(sarea (V 0) (V 5) (V 1)) + (-93/1000)*(-(sarea (V 0) (V 5) (V 7))) + (93/1000)*(-(sarea (V 0) (V 1) (V 7))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((117598913091/200000000000)-(-(sarea (V 0) (V 1) (V 7)))) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hhi_AHQ)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((-(sarea (V 0) (V 5) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_AFQ)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 7))-(93/1000))*((sarea (V 0) (V 5) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABQ) (sub_nonneg.mpr hlo_AFH)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr70
  have hc691 : 0 ≤ ((13244820688029/1000000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 3) (V 7)) + (93/1000)*(sarea (V 0) (V 3) (V 8)) + (415582573247/1000000000000)*(sarea (V 2) (V 3) (V 7)) + (-279/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((415582573247/1000000000000)-(sarea (V 0) (V 3) (V 8)))*((sarea (V 2) (V 3) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACR) (sub_nonneg.mpr hlo_BCQ)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 3) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_CQR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 7))-(279/1000))*((sarea (V 2) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACQ) (sub_nonneg.mpr hlo_BCR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr282
  have hc699 : 0 ≤ ((-16582923/1000000000) : ℝ) + (-279/1000)*(sarea (V 2) (V 5) (V 1)) + (93/1000)*(-(sarea (V 2) (V 5) (V 7))) + (-93/1000)*(-(sarea (V 2) (V 5) (V 8))) + (-279/1000)*(sarea (V 5) (V 1) (V 7)) + (736311/1000000)*(sarea (V 5) (V 1) (V 8)) + (-93/1000)*(-(sarea (V 5) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((736311/1000000)-(-(sarea (V 2) (V 5) (V 7))))*((sarea (V 5) (V 1) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BFQ) (sub_nonneg.mpr hlo_FHR)
    have hp1 : 0 ≤ ((sarea (V 2) (V 5) (V 1))-(93/1000))*((-(sarea (V 5) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFH) (sub_nonneg.mpr hlo_FQR)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 5) (V 8)))-(279/1000))*((sarea (V 5) (V 1) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFR) (sub_nonneg.mpr hlo_FHQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr600
  have hc743 : 0 ≤ ((1464484700109/250000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 1)) + (93/1000)*(sarea (V 0) (V 2) (V 7)) + (-93/1000)*(sarea (V 0) (V 2) (V 8)) + (-279/1000)*(-(sarea (V 0) (V 1) (V 7))) + (123752852687/250000000000)*(-(sarea (V 0) (V 1) (V 8))) + (-93/1000)*(-(sarea (V 0) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((123752852687/250000000000)-(sarea (V 0) (V 2) (V 7)))*((-(sarea (V 0) (V 1) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ABQ) (sub_nonneg.mpr hlo_AHR)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((-(sarea (V 0) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_AQR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 8))-(279/1000))*((-(sarea (V 0) (V 1) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABR) (sub_nonneg.mpr hlo_AHQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr82
  have hc769 : 0 ≤ ((-2038356077877/1000000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 5) (V 8))) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (579917807289/1000000000000)*(sarea (V 3) (V 8) (V 9)) + (93/1000)*(-(sarea (V 5) (V 7) (V 8))) + (-279/1000)*(sarea (V 5) (V 8) (V 9)) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((579917807289/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hhi_FQR)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 5) (V 8)))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CFR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 7) (V 8)))-(279/1000))*((sarea (V 5) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CQR) (sub_nonneg.mpr hlo_FRS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1084
  have hc793 : 0 ≤ ((-656796982671/125000000000000) : ℝ) + (93/1000)*(-(sarea (V 0) (V 4) (V 6))) + (-279/1000)*(-(sarea (V 0) (V 1) (V 6))) + (-93/1000)*(sarea (V 0) (V 6) (V 8)) + (-93/1000)*(sarea (V 4) (V 1) (V 6)) + (-93/1000)*(sarea (V 4) (V 6) (V 8)) + (53562333147/125000000000)*(sarea (V 1) (V 6) (V 8)) := by
    have hp0 : 0 ≤ ((53562333147/125000000000)-(-(sarea (V 0) (V 4) (V 6))))*((sarea (V 1) (V 6) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AEP) (sub_nonneg.mpr hlo_HPR)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 1) (V 6)))-(93/1000))*((sarea (V 4) (V 6) (V 8))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AHP) (sub_nonneg.mpr hlo_EPR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 6) (V 8))-(93/1000))*((sarea (V 4) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_APR) (sub_nonneg.mpr hlo_EHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr803
  have hc831 : 0 ≤ ((-1238775603819/31250000000000) : ℝ) + (-93/1000)*(sarea (V 3) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 3) (V 5) (V 6))) + (19132667783/31250000000)*(-(sarea (V 3) (V 1) (V 6))) + (93/1000)*(sarea (V 4) (V 5) (V 6)) + (-93/1000)*(sarea (V 4) (V 1) (V 6)) + (-93/1000)*(sarea (V 5) (V 1) (V 6)) := by
    have hp0 : 0 ≤ ((-(sarea (V 3) (V 1) (V 6)))-(93/1000))*((19132667783/31250000000)-(sarea (V 4) (V 5) (V 6))) := mul_nonneg (sub_nonneg.mpr hlo_CHP) (sub_nonneg.mpr hhi_EFP)
    have hp1 : 0 ≤ ((sarea (V 3) (V 4) (V 6))-(93/1000))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CEP) (sub_nonneg.mpr hlo_FHP)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 5) (V 6)))-(93/1000))*((sarea (V 4) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CFP) (sub_nonneg.mpr hlo_EHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr838
  have hc871 : 0 ≤ ((-656796982671/125000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 3) (V 6)) + (93/1000)*(-(sarea (V 0) (V 4) (V 6))) + (-93/1000)*(sarea (V 0) (V 6) (V 8)) + (-93/1000)*(sarea (V 3) (V 4) (V 6)) + (53562333147/125000000000)*(-(sarea (V 3) (V 6) (V 8))) + (-93/1000)*(sarea (V 4) (V 6) (V 8)) := by
    have hp0 : 0 ≤ ((53562333147/125000000000)-(-(sarea (V 0) (V 4) (V 6))))*((-(sarea (V 3) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AEP) (sub_nonneg.mpr hlo_CPR)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 6))-(93/1000))*((sarea (V 4) (V 6) (V 8))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACP) (sub_nonneg.mpr hlo_EPR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 6) (V 8))-(93/1000))*((sarea (V 3) (V 4) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_APR) (sub_nonneg.mpr hlo_CEP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr786
  have hc881 : 0 ≤ ((-16719577186887/500000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 5) (V 6))) + (272780399859/500000000000)*(-(sarea (V 3) (V 1) (V 6))) + (-93/1000)*(-(sarea (V 3) (V 6) (V 7))) + (-93/1000)*(sarea (V 5) (V 1) (V 6)) + (93/1000)*(sarea (V 5) (V 6) (V 7)) + (-93/1000)*(sarea (V 1) (V 6) (V 7)) := by
    have hp0 : 0 ≤ ((-(sarea (V 3) (V 1) (V 6)))-(93/1000))*((272780399859/500000000000)-(sarea (V 5) (V 6) (V 7))) := mul_nonneg (sub_nonneg.mpr hlo_CHP) (sub_nonneg.mpr hhi_FPQ)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 5) (V 6)))-(93/1000))*((sarea (V 1) (V 6) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CFP) (sub_nonneg.mpr hlo_HPQ)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 6) (V 7)))-(93/1000))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPQ) (sub_nonneg.mpr hlo_FHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr848
  have hc956 : 0 ≤ ((-4053179311971/1000000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 3) (V 6)) + (93/1000)*(sarea (V 0) (V 3) (V 8)) + (-93/1000)*(sarea (V 0) (V 3) (V 9)) + (-279/1000)*(sarea (V 0) (V 6) (V 8)) + (415582573247/1000000000000)*(sarea (V 0) (V 6) (V 9)) + (-93/1000)*(sarea (V 0) (V 8) (V 9)) := by
    have hp0 : 0 ≤ ((415582573247/1000000000000)-(sarea (V 0) (V 3) (V 8)))*((sarea (V 0) (V 6) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACR) (sub_nonneg.mpr hlo_APS)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 6))-(93/1000))*((sarea (V 0) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACP) (sub_nonneg.mpr hlo_ARS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 9))-(279/1000))*((sarea (V 0) (V 6) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACS) (sub_nonneg.mpr hlo_APR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr122
  have hc976 : 0 ≤ ((-2038356077877/1000000000000000) : ℝ) + (-93/1000)*(-(sarea (V 2) (V 5) (V 8))) + (-93/1000)*(-(sarea (V 2) (V 7) (V 8))) + (579917807289/1000000000000)*(sarea (V 2) (V 8) (V 9)) + (93/1000)*(-(sarea (V 5) (V 7) (V 8))) + (-279/1000)*(sarea (V 5) (V 8) (V 9)) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 8) (V 9))-(93/1000))*((579917807289/1000000000000)-(-(sarea (V 5) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_BRS) (sub_nonneg.mpr hhi_FQR)
    have hp1 : 0 ≤ ((-(sarea (V 2) (V 5) (V 8)))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BFR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 7) (V 8)))-(279/1000))*((sarea (V 5) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BQR) (sub_nonneg.mpr hlo_FRS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1064
  have hc991 : 0 ≤ ((-19336356077877/1000000000000000) : ℝ) + (-93/1000)*(sarea (V 5) (V 1) (V 8)) + (93/1000)*(-(sarea (V 5) (V 7) (V 8))) + (-279/1000)*(sarea (V 5) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 1) (V 7) (V 8))) + (579917807289/1000000000000)*(sarea (V 1) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((579917807289/1000000000000)-(-(sarea (V 5) (V 7) (V 8))))*((sarea (V 1) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_FQR) (sub_nonneg.mpr hlo_HRS)
    have hp1 : 0 ≤ ((sarea (V 5) (V 1) (V 8))-(93/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_FHR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 5) (V 8) (V 9))-(93/1000))*((-(sarea (V 1) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_FRS) (sub_nonneg.mpr hlo_HQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1101
  have hc997 : 0 ≤ ((-38650956821901/1000000000000000) : ℝ) + (-93/1000)*(-(sarea (V 0) (V 4) (V 8))) + (93/1000)*(-(sarea (V 0) (V 7) (V 8))) + (-93/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (787601686257/1000000000000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((787601686257/1000000000000)-(-(sarea (V 0) (V 7) (V 8))))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AQR) (sub_nonneg.mpr hlo_ERS)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 4) (V 8)))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AER) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_EQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1023
  have hc1005 : 0 ≤ ((-40761125435271/1000000000000000) : ℝ) + (74778082361/200000000000)*(sarea (V 0) (V 2) (V 3)) + (93/1000)*(sarea (V 0) (V 3) (V 6)) + (-93/1000)*(sarea (V 0) (V 3) (V 8)) + (-279/1000)*(sarea (V 2) (V 3) (V 6)) + (171700629771/500000000000)*(sarea (V 2) (V 3) (V 8)) + (93/1000)*(-(sarea (V 3) (V 6) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 3) (V 8))-(279/1000))*((sarea (V 2) (V 3) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACR) (sub_nonneg.mpr hlo_BCP)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((74778082361/200000000000)-(-(sarea (V 3) (V 6) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hhi_CPR)
    have hp2 : 0 ≤ ((171700629771/500000000000)-(sarea (V 0) (V 3) (V 6)))*((sarea (V 2) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACP) (sub_nonneg.mpr hlo_BCR)
    linear_combination hp0 + hp1 + hp2 + (1)*hr280
  have hc1084 : 0 ≤ ((98730394436469/488281250000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 5)) + (279/1000)*(sarea (V 0) (V 2) (V 7)) + (-736311/1000000)*(sarea (V 0) (V 2) (V 8)) + (-13341892531/31250000000)*(-(sarea (V 2) (V 5) (V 7))) + (123752852687/250000000000)*(-(sarea (V 2) (V 5) (V 8))) + (-93/1000)*(-(sarea (V 2) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((123752852687/250000000000)-(sarea (V 0) (V 2) (V 7)))*((-(sarea (V 2) (V 5) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ABQ) (sub_nonneg.mpr hlo_BFR)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 5))-(93/1000))*((-(sarea (V 2) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABF) (sub_nonneg.mpr hlo_BQR)
    have hp2 : 0 ≤ ((13341892531/31250000000)-(sarea (V 0) (V 2) (V 8)))*((736311/1000000)-(-(sarea (V 2) (V 5) (V 7)))) := mul_nonneg (sub_nonneg.mpr hhi_ABR) (sub_nonneg.mpr hhi_BFQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr199
  have hc1097 : 0 ≤ ((-48602380227/50000000000000) : ℝ) + (93/1000)*(sarea (V 2) (V 3) (V 4)) + (-279/1000)*(sarea (V 2) (V 3) (V 6)) + (-93/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(sarea (V 2) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 2) (V 4) (V 8))) + (19122606239/50000000000)*(-(sarea (V 2) (V 6) (V 8))) := by
    have hp0 : 0 ≤ ((19122606239/50000000000)-(sarea (V 2) (V 3) (V 4)))*((-(sarea (V 2) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BCE) (sub_nonneg.mpr hlo_BPR)
    have hp1 : 0 ≤ ((sarea (V 2) (V 3) (V 6))-(93/1000))*((-(sarea (V 2) (V 4) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCP) (sub_nonneg.mpr hlo_BER)
    have hp2 : 0 ≤ ((sarea (V 2) (V 3) (V 8))-(93/1000))*((sarea (V 2) (V 4) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCR) (sub_nonneg.mpr hlo_BEP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr218
  have hc1118 : 0 ≤ ((35529769898407277244847/200000000000000000000000) : ℝ) + (279/1000)*(sarea (V 0) (V 3) (V 4)) + (-279/1000)*(sarea (V 0) (V 3) (V 5)) + (-165205142801/200000000000)*(sarea (V 0) (V 3) (V 8)) + (-415582573247/1000000000000)*(sarea (V 3) (V 4) (V 5)) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (42916676143/62500000000)*(-(sarea (V 3) (V 5) (V 8))) := by
    have hp0 : 0 ≤ ((42916676143/62500000000)-(sarea (V 0) (V 3) (V 4)))*((-(sarea (V 3) (V 5) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACE) (sub_nonneg.mpr hlo_CFR)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 5))-(93/1000))*((-(sarea (V 3) (V 4) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACF) (sub_nonneg.mpr hlo_CER)
    have hp2 : 0 ≤ ((415582573247/1000000000000)-(sarea (V 0) (V 3) (V 8)))*((165205142801/200000000000)-(sarea (V 3) (V 4) (V 5))) := mul_nonneg (sub_nonneg.mpr hhi_ACR) (sub_nonneg.mpr hhi_CEF)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr288
  have hc1126 : 0 ≤ ((-38130620193657/1000000000000000) : ℝ) + (93/1000)*(-(sarea (V 4) (V 6) (V 7))) + (352032453089/1000000000000)*(sarea (V 4) (V 7) (V 8)) + (-279/1000)*(sarea (V 4) (V 7) (V 9)) + (-93/1000)*(-(sarea (V 6) (V 7) (V 8))) + (93/1000)*(-(sarea (V 6) (V 7) (V 9))) + (16848710783/50000000000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 4) (V 7) (V 9))-(93/1000))*((-(sarea (V 6) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_EQS) (sub_nonneg.mpr hlo_PQR)
    have hp1 : 0 ≤ ((16848710783/50000000000)-(-(sarea (V 4) (V 6) (V 7))))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_EPQ) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 4) (V 7) (V 8))-(93/1000))*((352032453089/1000000000000)-(-(sarea (V 6) (V 7) (V 9)))) := mul_nonneg (sub_nonneg.mpr hlo_EQR) (sub_nonneg.mpr hhi_PQS)
    linear_combination hp0 + hp1 + hp2 + (1)*hr972
  have hc1128 : 0 ≤ ((-2556660704667/200000000000000) : ℝ) + (-93/1000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (101890975319/200000000000)*(-(sarea (V 4) (V 8) (V 9))) + (93/1000)*(-(sarea (V 6) (V 7) (V 8))) + (-93/1000)*(sarea (V 6) (V 8) (V 9)) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((-(sarea (V 4) (V 8) (V 9)))-(93/1000))*((101890975319/200000000000)-(-(sarea (V 6) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_ERS) (sub_nonneg.mpr hhi_PQR)
    have hp1 : 0 ≤ ((sarea (V 4) (V 6) (V 8))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_EPR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 4) (V 7) (V 8))-(93/1000))*((sarea (V 6) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_EQR) (sub_nonneg.mpr hlo_PRS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1098
  have hc1148 : 0 ≤ ((-140662817967/10000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 3)) + (93/1000)*(sarea (V 0) (V 2) (V 4)) + (-279/1000)*(sarea (V 0) (V 2) (V 1)) + (-93/1000)*(sarea (V 0) (V 3) (V 4)) + (5232503419/10000000000)*(sarea (V 0) (V 3) (V 1)) + (-93/1000)*(sarea (V 0) (V 4) (V 1)) := by
    have hp0 : 0 ≤ ((5232503419/10000000000)-(sarea (V 0) (V 2) (V 4)))*((sarea (V 0) (V 3) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ABE) (sub_nonneg.mpr hlo_ACH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((sarea (V 0) (V 4) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_AEH)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 0) (V 3) (V 4))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_ACE)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr34
  have hc1150 : 0 ≤ ((-140662817967/10000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (93/1000)*(sarea (V 0) (V 2) (V 4)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (-93/1000)*(sarea (V 2) (V 3) (V 4)) + (5232503419/10000000000)*(sarea (V 2) (V 3) (V 1)) + (-93/1000)*(sarea (V 2) (V 4) (V 1)) := by
    have hp0 : 0 ≤ ((5232503419/10000000000)-(sarea (V 0) (V 2) (V 4)))*((sarea (V 2) (V 3) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ABE) (sub_nonneg.mpr hlo_BCH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((sarea (V 2) (V 4) (V 1))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_BEH)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 2) (V 3) (V 4))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_BCE)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr160
  have hc1169 : 0 ≤ ((13244820688029/1000000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 3) (V 4)) + (93/1000)*(sarea (V 0) (V 3) (V 8)) + (415582573247/1000000000000)*(sarea (V 2) (V 3) (V 4)) + (-279/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) := by
    have hp0 : 0 ≤ ((415582573247/1000000000000)-(sarea (V 0) (V 3) (V 8)))*((sarea (V 2) (V 3) (V 4))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ACR) (sub_nonneg.mpr hlo_BCE)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 3) (V 4) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_CER)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 4))-(279/1000))*((sarea (V 2) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACE) (sub_nonneg.mpr hlo_BCR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr268
  have hc1212 : 0 ≤ ((-5552612912577/250000000000000) : ℝ) + (4662815729/15625000000)*(sarea (V 0) (V 2) (V 3)) + (2194018541/10000000000)*(sarea (V 0) (V 3) (V 6)) + (-93/1000)*(sarea (V 0) (V 3) (V 9)) + (-279/1000)*(sarea (V 2) (V 3) (V 6)) + (93/1000)*(sarea (V 2) (V 3) (V 9)) + (93/1000)*(-(sarea (V 3) (V 6) (V 9))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 3) (V 9))-(279/1000))*((sarea (V 2) (V 3) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACS) (sub_nonneg.mpr hlo_BCP)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((4662815729/15625000000)-(-(sarea (V 3) (V 6) (V 9)))) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hhi_CPS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 6))-(93/1000))*((2194018541/10000000000)-(sarea (V 2) (V 3) (V 9))) := mul_nonneg (sub_nonneg.mpr hlo_ACP) (sub_nonneg.mpr hhi_BCS)
    linear_combination hp0 + hp1 + hp2 + (1)*hr281
  have hc1218 : 0 ≤ ((-913502380227/50000000000000) : ℝ) + (93/1000)*(sarea (V 2) (V 3) (V 4)) + (-93/1000)*(sarea (V 2) (V 3) (V 6)) + (-93/1000)*(sarea (V 2) (V 3) (V 9)) + (-93/1000)*(sarea (V 2) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 2) (V 4) (V 9))) + (19122606239/50000000000)*(-(sarea (V 2) (V 6) (V 9))) := by
    have hp0 : 0 ≤ ((19122606239/50000000000)-(sarea (V 2) (V 3) (V 4)))*((-(sarea (V 2) (V 6) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BCE) (sub_nonneg.mpr hlo_BPS)
    have hp1 : 0 ≤ ((sarea (V 2) (V 3) (V 6))-(93/1000))*((-(sarea (V 2) (V 4) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCP) (sub_nonneg.mpr hlo_BES)
    have hp2 : 0 ≤ ((sarea (V 2) (V 3) (V 9))-(93/1000))*((sarea (V 2) (V 4) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCS) (sub_nonneg.mpr hlo_BEP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr219
  have hc1220 : 0 ≤ ((-114111790407/31250000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 3)) + (12852008499/31250000000)*(sarea (V 0) (V 2) (V 6)) + (-93/1000)*(sarea (V 0) (V 2) (V 9)) + (-279/1000)*(sarea (V 0) (V 3) (V 6)) + (93/1000)*(sarea (V 0) (V 3) (V 9)) + (-93/1000)*(sarea (V 0) (V 6) (V 9)) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 6))-(93/1000))*((12852008499/31250000000)-(sarea (V 0) (V 3) (V 9))) := mul_nonneg (sub_nonneg.mpr hlo_ABP) (sub_nonneg.mpr hhi_ACS)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((sarea (V 0) (V 6) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_APS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 9))-(279/1000))*((sarea (V 0) (V 3) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABS) (sub_nonneg.mpr hlo_ACP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr50
  have hc1244 : 0 ≤ ((-3857684850459/250000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (-93/1000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (134480482263/250000000000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134480482263/250000000000)-(-(sarea (V 3) (V 7) (V 8))))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CQR) (sub_nonneg.mpr hlo_ERS)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 4) (V 8)))-(279/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CER) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hlo_EQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1078
  have hc1268 : 0 ≤ ((-642420790083/500000000000000) : ℝ) + (93/1000)*(sarea (V 0) (V 2) (V 9)) + (-93/1000)*(sarea (V 0) (V 3) (V 9)) + (-93/1000)*(sarea (V 0) (V 6) (V 9)) + (-93/1000)*(sarea (V 2) (V 3) (V 9)) + (-279/1000)*(-(sarea (V 2) (V 6) (V 9))) + (192907750431/500000000000)*(-(sarea (V 3) (V 6) (V 9))) := by
    have hp0 : 0 ≤ ((192907750431/500000000000)-(sarea (V 0) (V 2) (V 9)))*((-(sarea (V 3) (V 6) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_ABS) (sub_nonneg.mpr hlo_CPS)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 9))-(279/1000))*((-(sarea (V 2) (V 6) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACS) (sub_nonneg.mpr hlo_BPS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 6) (V 9))-(93/1000))*((sarea (V 2) (V 3) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_APS) (sub_nonneg.mpr hlo_BCS)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1107
  have hsum : 0 ≤ ((-5873601541990183346037601/100000000000000000000000) : ℝ) + (44217/500)*(sarea (V 0) (V 2) (V 4)) + (-848039613/15625000000)*(sarea (V 0) (V 2) (V 6)) + (-1/4)*(-(sarea (V 0) (V 4) (V 6))) + (-167857/1000)*(sarea (V 2) (V 4) (V 6)) + (-21/1000)*(sarea (V 0) (V 2) (V 9)) + (-153213031933/250000000000)*(sarea (V 0) (V 6) (V 9)) + (-3824744553/25000000000)*(-(sarea (V 2) (V 6) (V 9))) + (-1223679947/10000000000)*(sarea (V 0) (V 3) (V 6)) + (33/50)*(sarea (V 0) (V 3) (V 9)) + (-280400194401/500000000000)*(-(sarea (V 3) (V 6) (V 9))) + (7367818717/50000000000)*(-(sarea (V 2) (V 6) (V 8))) + (24520953603/62500000000)*(sarea (V 1) (V 6) (V 8)) + (-64903745199/500000000000)*(sarea (V 3) (V 4) (V 5)) + (67/200)*(sarea (V 3) (V 4) (V 6)) + (-28143/250)*(-(sarea (V 3) (V 5) (V 6))) + (229/1000)*(sarea (V 4) (V 5) (V 6)) + -1*(sarea (V 3) (V 4) (V 1)) + (304651097393/500000000000)*(-(sarea (V 3) (V 1) (V 6))) + (457/1000)*(sarea (V 4) (V 1) (V 6)) + (36749/100)*(-(sarea (V 3) (V 4) (V 8))) + -477*(-(sarea (V 3) (V 4) (V 9))) + (215807289/1000000000)*(sarea (V 3) (V 8) (V 9)) + (-565762537913/1000000000000)*(-(sarea (V 4) (V 8) (V 9))) + (10833494431/31250000000)*(-(sarea (V 3) (V 5) (V 8))) + (-6479261739/31250000000)*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 9))) + (307/1000)*(-(sarea (V 3) (V 7) (V 8))) + (-12991744897181/25000000000)*(-(sarea (V 7) (V 8) (V 9))) + (-253/1000)*(-(sarea (V 6) (V 7) (V 8))) + (149/500)*(-(sarea (V 6) (V 7) (V 9))) + (-9/200)*(sarea (V 6) (V 8) (V 9)) + (-117009549917/1000000000000)*(sarea (V 0) (V 2) (V 3)) + (137/200)*(sarea (V 0) (V 3) (V 4)) + (-581334369583/500000000000)*(sarea (V 2) (V 3) (V 4)) + (367/200)*(sarea (V 0) (V 2) (V 7)) + (-79/200)*(sarea (V 0) (V 3) (V 7)) + (46747719741/200000000000)*(sarea (V 2) (V 3) (V 7)) + (-75287/500000)*(sarea (V 0) (V 2) (V 8)) + (-16287427617/100000000000)*(sarea (V 0) (V 3) (V 8)) + (104979980917/500000000000)*(sarea (V 2) (V 3) (V 8)) + (49179348729/200000000000)*(sarea (V 0) (V 2) (V 5)) + (-327/1000)*(-(sarea (V 0) (V 5) (V 7))) + (2078451973/15625000000)*(-(sarea (V 2) (V 5) (V 7))) + (24/125)*(sarea (V 0) (V 8) (V 9)) + (18438338491/1000000000000)*(sarea (V 2) (V 8) (V 9)) + (-1794270927/2000000000)*(sarea (V 0) (V 3) (V 1)) + (169/200)*(sarea (V 0) (V 4) (V 1)) + (257/500)*(sarea (V 0) (V 3) (V 5)) + (-4229/1000)*(sarea (V 0) (V 5) (V 1)) + (17598913091/100000000000)*(sarea (V 3) (V 5) (V 1)) + (29/500)*(-(sarea (V 0) (V 1) (V 6))) + (221/250)*(-(sarea (V 0) (V 4) (V 8))) + (-34241441939/62500000000)*(-(sarea (V 0) (V 1) (V 8))) + 1*(sarea (V 4) (V 1) (V 8)) + (-68913/500)*(sarea (V 0) (V 6) (V 8)) + (-159/200)*(sarea (V 4) (V 6) (V 8)) + (-6571/200)*(sarea (V 2) (V 3) (V 6)) + (-279/1000)*(-(sarea (V 2) (V 4) (V 8))) + (47/500)*(sarea (V 2) (V 3) (V 9)) + (711/500)*(-(sarea (V 2) (V 4) (V 9))) + (5697510257/10000000000)*(sarea (V 2) (V 3) (V 1)) + (71/1000)*(-(sarea (V 2) (V 7) (V 8))) + (-284138791/1250000000)*(sarea (V 2) (V 5) (V 1)) + (-3201504321/125000000000)*(-(sarea (V 2) (V 5) (V 8))) + (-8341049409/12500000000)*(sarea (V 5) (V 1) (V 8)) + 2*(sarea (V 4) (V 1) (V 9)) + (657/1000)*(-(sarea (V 3) (V 6) (V 7))) + (-351/500)*(-(sarea (V 4) (V 6) (V 7))) + (307518137277/500000000000)*(sarea (V 4) (V 7) (V 8)) + (107/250)*(sarea (V 5) (V 1) (V 6)) + (-381/1000)*(sarea (V 5) (V 1) (V 7)) + (343/1000)*(sarea (V 5) (V 6) (V 7)) + (-343/1000)*(sarea (V 1) (V 6) (V 7)) + (15427/200)*(-(sarea (V 5) (V 7) (V 8))) + (11/200)*(-(sarea (V 1) (V 7) (V 8))) + (-3608685256139/1000000000000)*(sarea (V 1) (V 8) (V 9)) + (93/1000)*(-(sarea (V 0) (V 1) (V 7))) + (-93/500)*(-(sarea (V 3) (V 1) (V 7))) + (-98859/1000)*(sarea (V 0) (V 2) (V 1)) + (-47709/125)*(sarea (V 5) (V 8) (V 9)) + (-25947/500)*(sarea (V 4) (V 7) (V 9)) + (-279/1000)*(sarea (V 2) (V 4) (V 1)) := by
    linear_combination 73*hc0 + 20*hc4 + 46*hc12 + 1*hc28 + 14*hc34 +
      18*hc36 + 481*hc38 + 61*hc42 + 59*hc48 + 13*hc50 +
      13*hc52 + 4*hc64 + 16*hc66 + 1*hc74 + 15*hc77 +
      6*hc94 + 11*hc112 + 27*hc116 + 10*hc124 + 139*hc135 +
      10*hc146 + 5*hc162 + 3*hc169 + 3*hc212 + 81*hc219 +
      3*hc223 + 4*hc225 + 1*hc237 + 5*hc249 + 1*hc280 +
      8*hc310 + 11*hc313 + 11*hc319 + 9*hc326 + 13*hc345 +
      79*hc368 + 7*hc376 + 23*hc383 + 61*hc384 + 34*hc388 +
      13*hc405 + 1*hc616 + 17*hc660 + 2*hc661 + 16*hc672 +
      2*hc673 + 80*hc679 + 19*hc680 + 15*hc691 + 173*hc699 +
      12*hc743 + 1000*hc769 + 498*hc793 + 153*hc831 + 252*hc871 +
      251*hc881 + 244*hc956 + 19*hc976 + 349*hc991 + 12*hc997 +
      127*hc1005 + 34*hc1084 + 3*hc1097 + 34*hc1118 + 186*hc1126 +
      65*hc1128 + 335*hc1148 + 3*hc1150 + 222*hc1169 + 233*hc1212 +
      146*hc1218 + 226*hc1220 + 814*hc1244 + 129*hc1268
  have hcap : ((-5873601541990183346037601/100000000000000000000000) : ℝ) + (44217/500)*(sarea (V 0) (V 2) (V 4)) + (-848039613/15625000000)*(sarea (V 0) (V 2) (V 6)) + (-1/4)*(-(sarea (V 0) (V 4) (V 6))) + (-167857/1000)*(sarea (V 2) (V 4) (V 6)) + (-21/1000)*(sarea (V 0) (V 2) (V 9)) + (-153213031933/250000000000)*(sarea (V 0) (V 6) (V 9)) + (-3824744553/25000000000)*(-(sarea (V 2) (V 6) (V 9))) + (-1223679947/10000000000)*(sarea (V 0) (V 3) (V 6)) + (33/50)*(sarea (V 0) (V 3) (V 9)) + (-280400194401/500000000000)*(-(sarea (V 3) (V 6) (V 9))) + (7367818717/50000000000)*(-(sarea (V 2) (V 6) (V 8))) + (24520953603/62500000000)*(sarea (V 1) (V 6) (V 8)) + (-64903745199/500000000000)*(sarea (V 3) (V 4) (V 5)) + (67/200)*(sarea (V 3) (V 4) (V 6)) + (-28143/250)*(-(sarea (V 3) (V 5) (V 6))) + (229/1000)*(sarea (V 4) (V 5) (V 6)) + -1*(sarea (V 3) (V 4) (V 1)) + (304651097393/500000000000)*(-(sarea (V 3) (V 1) (V 6))) + (457/1000)*(sarea (V 4) (V 1) (V 6)) + (36749/100)*(-(sarea (V 3) (V 4) (V 8))) + -477*(-(sarea (V 3) (V 4) (V 9))) + (215807289/1000000000)*(sarea (V 3) (V 8) (V 9)) + (-565762537913/1000000000000)*(-(sarea (V 4) (V 8) (V 9))) + (10833494431/31250000000)*(-(sarea (V 3) (V 5) (V 8))) + (-6479261739/31250000000)*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 9))) + (307/1000)*(-(sarea (V 3) (V 7) (V 8))) + (-12991744897181/25000000000)*(-(sarea (V 7) (V 8) (V 9))) + (-253/1000)*(-(sarea (V 6) (V 7) (V 8))) + (149/500)*(-(sarea (V 6) (V 7) (V 9))) + (-9/200)*(sarea (V 6) (V 8) (V 9)) + (-117009549917/1000000000000)*(sarea (V 0) (V 2) (V 3)) + (137/200)*(sarea (V 0) (V 3) (V 4)) + (-581334369583/500000000000)*(sarea (V 2) (V 3) (V 4)) + (367/200)*(sarea (V 0) (V 2) (V 7)) + (-79/200)*(sarea (V 0) (V 3) (V 7)) + (46747719741/200000000000)*(sarea (V 2) (V 3) (V 7)) + (-75287/500000)*(sarea (V 0) (V 2) (V 8)) + (-16287427617/100000000000)*(sarea (V 0) (V 3) (V 8)) + (104979980917/500000000000)*(sarea (V 2) (V 3) (V 8)) + (49179348729/200000000000)*(sarea (V 0) (V 2) (V 5)) + (-327/1000)*(-(sarea (V 0) (V 5) (V 7))) + (2078451973/15625000000)*(-(sarea (V 2) (V 5) (V 7))) + (24/125)*(sarea (V 0) (V 8) (V 9)) + (18438338491/1000000000000)*(sarea (V 2) (V 8) (V 9)) + (-1794270927/2000000000)*(sarea (V 0) (V 3) (V 1)) + (169/200)*(sarea (V 0) (V 4) (V 1)) + (257/500)*(sarea (V 0) (V 3) (V 5)) + (-4229/1000)*(sarea (V 0) (V 5) (V 1)) + (17598913091/100000000000)*(sarea (V 3) (V 5) (V 1)) + (29/500)*(-(sarea (V 0) (V 1) (V 6))) + (221/250)*(-(sarea (V 0) (V 4) (V 8))) + (-34241441939/62500000000)*(-(sarea (V 0) (V 1) (V 8))) + 1*(sarea (V 4) (V 1) (V 8)) + (-68913/500)*(sarea (V 0) (V 6) (V 8)) + (-159/200)*(sarea (V 4) (V 6) (V 8)) + (-6571/200)*(sarea (V 2) (V 3) (V 6)) + (-279/1000)*(-(sarea (V 2) (V 4) (V 8))) + (47/500)*(sarea (V 2) (V 3) (V 9)) + (711/500)*(-(sarea (V 2) (V 4) (V 9))) + (5697510257/10000000000)*(sarea (V 2) (V 3) (V 1)) + (71/1000)*(-(sarea (V 2) (V 7) (V 8))) + (-284138791/1250000000)*(sarea (V 2) (V 5) (V 1)) + (-3201504321/125000000000)*(-(sarea (V 2) (V 5) (V 8))) + (-8341049409/12500000000)*(sarea (V 5) (V 1) (V 8)) + 2*(sarea (V 4) (V 1) (V 9)) + (657/1000)*(-(sarea (V 3) (V 6) (V 7))) + (-351/500)*(-(sarea (V 4) (V 6) (V 7))) + (307518137277/500000000000)*(sarea (V 4) (V 7) (V 8)) + (107/250)*(sarea (V 5) (V 1) (V 6)) + (-381/1000)*(sarea (V 5) (V 1) (V 7)) + (343/1000)*(sarea (V 5) (V 6) (V 7)) + (-343/1000)*(sarea (V 1) (V 6) (V 7)) + (15427/200)*(-(sarea (V 5) (V 7) (V 8))) + (11/200)*(-(sarea (V 1) (V 7) (V 8))) + (-3608685256139/1000000000000)*(sarea (V 1) (V 8) (V 9)) + (93/1000)*(-(sarea (V 0) (V 1) (V 7))) + (-93/500)*(-(sarea (V 3) (V 1) (V 7))) + (-98859/1000)*(sarea (V 0) (V 2) (V 1)) + (-47709/125)*(sarea (V 5) (V 8) (V 9)) + (-25947/500)*(sarea (V 4) (V 7) (V 9)) + (-279/1000)*(sarea (V 2) (V 4) (V 1)) ≤ (-5300546386418469431726469/250000000000000000000000) := by
    linear_combination (44217/500)*hhi_ABE + (848039613/15625000000)*hlo_ABP + (1/4)*hlo_AEP + (167857/1000)*hlo_BEP + (21/1000)*hlo_ABS +
      (153213031933/250000000000)*hlo_APS + (3824744553/25000000000)*hlo_BPS + (1223679947/10000000000)*hlo_ACP + (33/50)*hhi_ACS + (280400194401/500000000000)*hlo_CPS +
      (7367818717/50000000000)*hhi_BPR + (24520953603/62500000000)*hhi_HPR + (64903745199/500000000000)*hlo_CEF + (67/200)*hhi_CEP + (28143/250)*hlo_CFP +
      (229/1000)*hhi_EFP + 1*hlo_CEH + (304651097393/500000000000)*hhi_CHP + (457/1000)*hhi_EHP + (36749/100)*hhi_CER +
      477*hlo_CES + (215807289/1000000000)*hhi_CRS + (565762537913/1000000000000)*hlo_ERS + (10833494431/31250000000)*hhi_CFR + (6479261739/31250000000)*hlo_CPR +
      1*hlo_CHR + 1*hlo_CHS + (307/1000)*hhi_CQR + (12991744897181/25000000000)*hlo_QRS + (253/1000)*hlo_PQR +
      (149/500)*hhi_PQS + (9/200)*hlo_PRS + (117009549917/1000000000000)*hlo_ABC + (137/200)*hhi_ACE + (581334369583/500000000000)*hlo_BCE +
      (367/200)*hhi_ABQ + (79/200)*hlo_ACQ + (46747719741/200000000000)*hhi_BCQ + (75287/500000)*hlo_ABR + (16287427617/100000000000)*hlo_ACR +
      (104979980917/500000000000)*hhi_BCR + (49179348729/200000000000)*hhi_ABF + (327/1000)*hlo_AFQ + (2078451973/15625000000)*hhi_BFQ + (24/125)*hhi_ARS +
      (18438338491/1000000000000)*hhi_BRS + (1794270927/2000000000)*hlo_ACH + (169/200)*hhi_AEH + (257/500)*hhi_ACF + (4229/1000)*hlo_AFH +
      (17598913091/100000000000)*hhi_CFH + (29/500)*hhi_AHP + (221/250)*hhi_AER + (34241441939/62500000000)*hlo_AHR + 1*hhi_EHR +
      (68913/500)*hlo_APR + (159/200)*hlo_EPR + (6571/200)*hlo_BCP + (279/1000)*hlo_BER + (47/500)*hhi_BCS +
      (711/500)*hhi_BES + (5697510257/10000000000)*hhi_BCH + (71/1000)*hhi_BQR + (284138791/1250000000)*hlo_BFH + (3201504321/125000000000)*hlo_BFR +
      (8341049409/12500000000)*hlo_FHR + 2*hhi_EHS + (657/1000)*hhi_CPQ + (351/500)*hlo_EPQ + (307518137277/500000000000)*hhi_EQR +
      (107/250)*hhi_FHP + (381/1000)*hlo_FHQ + (343/1000)*hhi_FPQ + (343/1000)*hlo_HPQ + (15427/200)*hhi_FQR +
      (11/200)*hhi_HQR + (3608685256139/1000000000000)*hlo_HRS + (93/1000)*hhi_AHQ + (93/500)*hlo_CHQ + (98859/1000)*hlo_ABH +
      (47709/125)*hlo_FRS + (25947/500)*hlo_EQS + (279/1000)*hlo_BEH
  linarith only [hsum,hcap]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmm
