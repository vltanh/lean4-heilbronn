module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rppppm
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.ScalarBounds
/-! The fixed sign and coordinate row `rppppm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppm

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
  [Bracket.fact (1,8,9) true, Bracket.fact (6,1,9) false, Bracket.fact (6,1,8) false, Bracket.fact (9,6,0) false,
    Bracket.fact (8,0,6) true, Bracket.fact (2,5,6) false, Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false,
    Bracket.fact (1,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,7) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,7) false, Bracket.fact (3,6,7) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false,
    Bracket.fact (7,9,1) false, Bracket.fact (7,9,5) false, Bracket.fact (7,9,3) false, Bracket.fact (7,9,2) false,
    Bracket.fact (7,9,0) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) false,
    Bracket.fact (7,8,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (0,5,6) false,
    Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) true,
    Bracket.fact (0,4,6) false, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
    Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true,
    Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true,
    Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true,
    Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true,
    Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false,
    Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) false, Bracket.fact (0,2,7) true,
    Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false, Bracket.fact (2,3,7) true, Bracket.fact (2,1,7) false,
    Bracket.fact (3,1,7) false, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true, Bracket.fact (0,1,8) false,
    Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false, Bracket.fact (3,1,8) false, Bracket.fact (0,2,9) true,
    Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false, Bracket.fact (2,3,9) true, Bracket.fact (2,1,9) false,
    Bracket.fact (3,1,9) false, Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true, Bracket.fact (5,1,6) true,
    Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true, Bracket.fact (5,1,8) true, Bracket.fact (4,5,9) true,
    Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true, Bracket.fact (4,5,7) false, Bracket.fact (4,1,7) false,
    Bracket.fact (5,1,7) true, Bracket.fact (0,4,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,4,7) true,
    Bracket.fact (2,5,7) false, Bracket.fact (3,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (3,4,6) true,
    Bracket.fact (2,4,6) true, Bracket.fact (0,4,8) false, Bracket.fact (0,5,8) false, Bracket.fact (2,4,8) false,
    Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,4,9) false,
    Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false, Bracket.fact (2,5,9) false, Bracket.fact (3,4,9) false,
    Bracket.fact (3,5,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,7,9) true]

theorem scalarSigns_eq : refinedSigns = scalarSigns := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hbox := refined p (signs_hold p ha)
  have hs : AllHold (SFact.Holds W) scalarSigns := scalarSigns_eq ▸ refinedSigns_hold p hbox ha
  have hlo_ABC : (93/1000) ≤ (sarea (V 0) (V 2) (V 3)) := by
    have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABE : (279/1000) ≤ (sarea (V 0) (V 2) (V 4)) := by
    have hb := p.one_cost 0 2 4 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 4) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABH : (93/1000) ≤ (sarea (V 0) (V 2) (V 1)) := by
    have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABP : (93/1000) ≤ (sarea (V 0) (V 2) (V 6)) := by
    have hb := p.signed_clearance 0 2 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABR : (279/1000) ≤ (sarea (V 0) (V 2) (V 8)) := by
    have hb := p.one_cost 0 2 8 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACF : (279/1000) ≤ (sarea (V 0) (V 3) (V 5)) := by
    have hb := p.one_cost 0 3 5 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACP : (93/1000) ≤ (sarea (V 0) (V 3) (V 6)) := by
    have hb := p.signed_clearance 0 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACR : (279/1000) ≤ (sarea (V 0) (V 3) (V 8)) := by
    have hb := p.one_cost 0 3 8 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACS : (279/1000) ≤ (sarea (V 0) (V 3) (V 9)) := by
    have hb := p.one_cost 0 3 9 6 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AEF : (93/1000) ≤ (sarea (V 0) (V 4) (V 5)) := by
    have hb := p.signed_clearance 0 4 5 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AEQ : (93/1000) ≤ (sarea (V 0) (V 4) (V 7)) := by
    have hb := p.signed_clearance 0 4 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,4,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AER : (279/1000) ≤ (-(sarea (V 0) (V 4) (V 8))) := by
    have hb := p.one_cost 0 8 4 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFH : (93/1000) ≤ (sarea (V 0) (V 5) (V 1)) := by
    have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AHP : (93/1000) ≤ (-(sarea (V 0) (V 1) (V 6))) := by
    have hb := p.signed_clearance 0 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APR : (93/1000) ≤ (sarea (V 0) (V 6) (V 8)) := by
    have hb := p.signed_clearance 0 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
  have hlo_BCF : (279/1000) ≤ (sarea (V 2) (V 3) (V 5)) := by
    have hb := p.one_cost 2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCP : (93/1000) ≤ (sarea (V 2) (V 3) (V 6)) := by
    have hb := p.signed_clearance 2 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCR : (93/1000) ≤ (sarea (V 2) (V 3) (V 8)) := by
    have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BEP : (93/1000) ≤ (sarea (V 2) (V 4) (V 6)) := by
    have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BER : (279/1000) ≤ (-(sarea (V 2) (V 4) (V 8))) := by
    have hb := p.one_cost 2 8 4 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BFP : (93/1000) ≤ (-(sarea (V 2) (V 5) (V 6))) := by
    have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BPS : (93/1000) ≤ (-(sarea (V 2) (V 6) (V 9))) := by
    have hb := p.signed_clearance 2 6 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CEP : (93/1000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hb := p.signed_clearance 3 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CER : (279/1000) ≤ (-(sarea (V 3) (V 4) (V 8))) := by
    have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CES : (93/1000) ≤ (-(sarea (V 3) (V 4) (V 9))) := by
    have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CFP : (93/1000) ≤ (sarea (V 3) (V 5) (V 6)) := by
    have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CHP : (93/1000) ≤ (-(sarea (V 3) (V 1) (V 6))) := by
    have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFQ : (93/1000) ≤ (-(sarea (V 4) (V 5) (V 7))) := by
    have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EHQ : (93/1000) ≤ (-(sarea (V 4) (V 1) (V 7))) := by
    have hb := p.signed_clearance 4 1 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,1,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EPR : (279/1000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    have hb := p.one_cost 4 6 8 9 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ERS : (93/1000) ≤ (-(sarea (V 4) (V 8) (V 9))) := by
    have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHQ : (93/1000) ≤ (sarea (V 5) (V 1) (V 7)) := by
    have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PRS : (93/1000) ≤ (sarea (V 6) (V 8) (V 9)) := by
    have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ABE : (sarea (V 0) (V 2) (V 4)) ≤ (478237912873/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 4 true
      [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((478237912873/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABF : (sarea (V 0) (V 2) (V 5)) ≤ (132964237477/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((132964237477/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABR : (sarea (V 0) (V 2) (V 8)) ≤ (192790856287/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((192790856287/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABS : (sarea (V 0) (V 2) (V 9)) ≤ (348489253661/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 9 true
      [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((348489253661/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACE : (sarea (V 0) (V 3) (V 4)) ≤ (130505892403/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 4 true
      [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((130505892403/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACQ : (sarea (V 0) (V 3) (V 7)) ≤ (341031982269/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 7 true
      [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((341031982269/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACR : (sarea (V 0) (V 3) (V 8)) ≤ (19061055777/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((19061055777/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BER : (-(sarea (V 2) (V 4) (V 8))) ≤ (68224917641/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((68224917641/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFH : (sarea (V 3) (V 5) (V 1)) ≤ (416741677139/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((416741677139/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CRS : (sarea (V 3) (V 8) (V 9)) ≤ (31/200) := by
    have hb := p.fan_ceiling.1
    change sarea (V 3) (V 8) (V 9) ≤ 31/200 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EFH : (sarea (V 4) (V 5) (V 1)) ≤ (190160362323/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 1 true
      [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((190160362323/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EHQ : (-(sarea (V 4) (V 1) (V 7))) ≤ (95079447573/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 7 false
      [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((95079447573/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hr0 : (sarea (V 0) (V 2) (V 4)) = (sarea (V 0) (V 2) (V 6)) + (-(sarea (V 0) (V 4) (V 6))) + (sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr1 : (sarea (V 0) (V 2) (V 8)) = (sarea (V 0) (V 2) (V 6)) + (sarea (V 0) (V 6) (V 8)) + (-(sarea (V 2) (V 6) (V 8))) := by
    simp [sarea]; ring
  have hr2 : (sarea (V 0) (V 2) (V 9)) = (sarea (V 0) (V 2) (V 6)) + (sarea (V 0) (V 6) (V 9)) + (-(sarea (V 2) (V 6) (V 9))) := by
    simp [sarea]; ring
  have hr3 : (sarea (V 0) (V 3) (V 8)) = (sarea (V 0) (V 3) (V 6)) + (sarea (V 0) (V 6) (V 8)) + (-(sarea (V 3) (V 6) (V 8))) := by
    simp [sarea]; ring
  have hr4 : (-(sarea (V 0) (V 4) (V 8))) = (-(sarea (V 0) (V 4) (V 9))) + (sarea (V 0) (V 8) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr5 : (sarea (V 3) (V 5) (V 1)) = (sarea (V 3) (V 5) (V 6)) + (-(sarea (V 3) (V 1) (V 6))) + (sarea (V 5) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr6 : (sarea (V 4) (V 6) (V 8)) = (sarea (V 4) (V 6) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) + (sarea (V 6) (V 8) (V 9)) := by
    simp [sarea]; ring
  have hr7 : (sarea (V 0) (V 2) (V 5))*(sarea (V 0) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(sarea (V 0) (V 5) (V 1)) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 5)) := by
    simp [sarea]; ring
  have hr8 : (sarea (V 0) (V 2) (V 5))*(sarea (V 0) (V 4) (V 1)) = (sarea (V 0) (V 2) (V 4))*(sarea (V 0) (V 5) (V 1)) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 4) (V 5)) := by
    simp [sarea]; ring
  have hr9 : (sarea (V 0) (V 3) (V 7))*(sarea (V 0) (V 4) (V 5)) = (sarea (V 0) (V 3) (V 4))*(-(sarea (V 0) (V 5) (V 7))) + (sarea (V 0) (V 3) (V 5))*(sarea (V 0) (V 4) (V 7)) := by
    simp [sarea]; ring
  have hr10 : (sarea (V 0) (V 3) (V 4))*(-(sarea (V 0) (V 5) (V 8))) = (sarea (V 0) (V 3) (V 5))*(-(sarea (V 0) (V 4) (V 8))) + (sarea (V 0) (V 3) (V 8))*(sarea (V 0) (V 4) (V 5)) := by
    simp [sarea]; ring
  have hr11 : (sarea (V 0) (V 3) (V 8))*(-(sarea (V 0) (V 4) (V 6))) = (sarea (V 0) (V 3) (V 4))*(sarea (V 0) (V 6) (V 8)) + (sarea (V 0) (V 3) (V 6))*(-(sarea (V 0) (V 4) (V 8))) := by
    simp [sarea]; ring
  have hr12 : (sarea (V 0) (V 3) (V 8))*(-(sarea (V 0) (V 5) (V 6))) = (sarea (V 0) (V 3) (V 5))*(sarea (V 0) (V 6) (V 8)) + (sarea (V 0) (V 3) (V 6))*(-(sarea (V 0) (V 5) (V 8))) := by
    simp [sarea]; ring
  have hr13 : (sarea (V 0) (V 2) (V 4))*(-(sarea (V 2) (V 6) (V 8))) = (sarea (V 0) (V 2) (V 6))*(-(sarea (V 2) (V 4) (V 8))) + (sarea (V 0) (V 2) (V 8))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr14 : (sarea (V 0) (V 3) (V 6))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 1) (V 6))) + (sarea (V 0) (V 3) (V 1))*(sarea (V 2) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr15 : (sarea (V 0) (V 3) (V 6))*(sarea (V 3) (V 5) (V 1)) = (sarea (V 0) (V 3) (V 5))*(-(sarea (V 3) (V 1) (V 6))) + (sarea (V 0) (V 3) (V 1))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr16 : (sarea (V 2) (V 3) (V 4))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 2) (V 3) (V 6))*(-(sarea (V 3) (V 4) (V 8))) + (sarea (V 2) (V 3) (V 8))*(sarea (V 3) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr17 : (sarea (V 2) (V 3) (V 6))*(sarea (V 3) (V 5) (V 1)) = (sarea (V 2) (V 3) (V 5))*(-(sarea (V 3) (V 1) (V 6))) + (sarea (V 2) (V 3) (V 1))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr18 : (sarea (V 0) (V 2) (V 4))*(sarea (V 3) (V 4) (V 6)) = (sarea (V 0) (V 3) (V 4))*(sarea (V 2) (V 4) (V 6)) + (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 2) (V 3) (V 4)) := by
    simp [sarea]; ring
  have hr19 : (-(sarea (V 2) (V 4) (V 8)))*(sarea (V 3) (V 4) (V 6)) = (sarea (V 2) (V 3) (V 4))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 4) (V 8))) := by
    simp [sarea]; ring
  have hr20 : (-(sarea (V 0) (V 1) (V 7)))*(sarea (V 4) (V 5) (V 1)) = (sarea (V 0) (V 4) (V 1))*(sarea (V 5) (V 1) (V 7)) + (sarea (V 0) (V 5) (V 1))*(-(sarea (V 4) (V 1) (V 7))) := by
    simp [sarea]; ring
  have hr21 : (sarea (V 0) (V 2) (V 6))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 0) (V 3) (V 6))*(-(sarea (V 2) (V 6) (V 8))) + (sarea (V 0) (V 6) (V 8))*(sarea (V 2) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr22 : (sarea (V 0) (V 2) (V 6))*(-(sarea (V 3) (V 6) (V 9))) = (sarea (V 0) (V 3) (V 6))*(-(sarea (V 2) (V 6) (V 9))) + (sarea (V 0) (V 6) (V 9))*(sarea (V 2) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr23 : (sarea (V 0) (V 2) (V 6))*(sarea (V 4) (V 5) (V 6)) = (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 2) (V 5) (V 6))) + (-(sarea (V 0) (V 5) (V 6)))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr24 : (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 2) (V 6) (V 8))) = (sarea (V 0) (V 2) (V 6))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr25 : (sarea (V 0) (V 2) (V 6))*(sarea (V 5) (V 6) (V 8)) = (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 2) (V 6) (V 8))) + (sarea (V 0) (V 6) (V 8))*(-(sarea (V 2) (V 5) (V 6))) := by
    simp [sarea]; ring
  have hr26 : (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr27 : (sarea (V 0) (V 3) (V 6))*(sarea (V 5) (V 1) (V 6)) = (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 3) (V 1) (V 6))) + (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr28 : (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 0) (V 3) (V 6))*(sarea (V 5) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr29 : (sarea (V 0) (V 6) (V 9))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 0) (V 3) (V 6))*(sarea (V 6) (V 8) (V 9)) + (sarea (V 0) (V 6) (V 8))*(-(sarea (V 3) (V 6) (V 9))) := by
    simp [sarea]; ring
  have hr30 : (-(sarea (V 0) (V 5) (V 6)))*(sarea (V 4) (V 1) (V 6)) = (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 5) (V 1) (V 6)) + (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr31 : (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 1) (V 6) (V 8)) = (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 0) (V 6) (V 8))*(sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr32 : (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 3) (V 4) (V 6)) = (sarea (V 2) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) + (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 6) (V 8))) := by
    simp [sarea]; ring
  have hr33 : (sarea (V 2) (V 3) (V 6))*(sarea (V 5) (V 6) (V 8)) = (-(sarea (V 2) (V 5) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) + (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 3) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr34 : (-(sarea (V 2) (V 1) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) = (sarea (V 2) (V 3) (V 6))*(sarea (V 1) (V 6) (V 8)) + (-(sarea (V 2) (V 6) (V 8)))*(-(sarea (V 3) (V 1) (V 6))) := by
    simp [sarea]; ring
  have hr35 : (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 4) (V 5) (V 6)) = (sarea (V 2) (V 4) (V 6))*(sarea (V 5) (V 6) (V 8)) + (-(sarea (V 2) (V 5) (V 6)))*(sarea (V 4) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr36 : (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 4) (V 1) (V 6)) = (sarea (V 2) (V 4) (V 6))*(sarea (V 1) (V 6) (V 8)) + (-(sarea (V 2) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr37 : (sarea (V 3) (V 4) (V 6))*(sarea (V 5) (V 1) (V 6)) = (sarea (V 3) (V 5) (V 6))*(sarea (V 4) (V 1) (V 6)) + (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr38 : (-(sarea (V 3) (V 6) (V 8)))*(sarea (V 4) (V 1) (V 6)) = (sarea (V 3) (V 4) (V 6))*(sarea (V 1) (V 6) (V 8)) + (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) := by
    simp [sarea]; ring
  have hr39 : (-(sarea (V 0) (V 5) (V 7)))*(-(sarea (V 4) (V 1) (V 7))) = (sarea (V 0) (V 4) (V 7))*(sarea (V 5) (V 1) (V 7)) + (-(sarea (V 0) (V 1) (V 7)))*(-(sarea (V 4) (V 5) (V 7))) := by
    simp [sarea]; ring
  have hr40 : (-(sarea (V 0) (V 4) (V 9)))*(sarea (V 3) (V 8) (V 9)) = (sarea (V 0) (V 3) (V 9))*(-(sarea (V 4) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 3) (V 4) (V 9))) := by
    simp [sarea]; ring
  have hr41 : (sarea (V 3) (V 8) (V 9))*(sarea (V 4) (V 6) (V 9)) = (-(sarea (V 3) (V 4) (V 9)))*(sarea (V 6) (V 8) (V 9)) + (-(sarea (V 3) (V 6) (V 9)))*(-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr42 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 4)) + -1*(-(sarea (V 0) (V 4) (V 6))) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(sarea (V 2) (V 4) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr43 : (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(sarea (V 0) (V 6) (V 8)) + 1*(sarea (V 0) (V 2) (V 8)) + -1*(-(sarea (V 2) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr44 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 4)) + -1*(-(sarea (V 0) (V 4) (V 6))) + -1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 3) (V 4) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr45 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(-(sarea (V 0) (V 5) (V 6))) + -1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 3) (V 5) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr46 : (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 0) (V 6) (V 8)) + 1*(sarea (V 0) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr47 : (0 : ℝ) + 1*(-(sarea (V 0) (V 4) (V 8))) + -1*(sarea (V 0) (V 8) (V 9)) + -1*(-(sarea (V 0) (V 4) (V 9))) + -1*(-(sarea (V 4) (V 8) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr48 : (0 : ℝ) + 1*(sarea (V 4) (V 6) (V 8)) + -1*(-(sarea (V 4) (V 8) (V 9))) + -1*(sarea (V 4) (V 6) (V 9)) + -1*(sarea (V 6) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hs1 : (-(sarea (V 0) (V 4) (V 6))) ≤ (146119/500000) := by
    linarith only [hr0, hhi_ABE, hlo_ABP, hlo_BEP]
  have hs3 : (-(sarea (V 2) (V 6) (V 8))) ≤ (99791/500000) := by
    linarith only [hr1, hhi_ABR, hlo_ABP, hlo_APR]
  have hs4 : (sarea (V 0) (V 2) (V 6)) ≤ (16249/100000) := by
    linarith only [hr2, hhi_ABS, hlo_APS, hlo_BPS]
  have hs8 : (-(sarea (V 3) (V 6) (V 8))) ≤ (97611/500000) := by
    linarith only [hr3, hhi_ACR, hlo_ACP, hlo_APR]
  have hs13 : (sarea (V 5) (V 1) (V 6)) ≤ (115371/500000) := by
    linarith only [hr5, hhi_CFH, hlo_CFP, hlo_CHP]
  have hs25 : (26019/200000) ≤ (sarea (V 0) (V 4) (V 1)) := by
    have hp0 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 2) (V 4))*(sarea (V 0) (V 5) (V 1)) :=
      mul_le_mul hlo_ABE hlo_AFH (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 4) (V 5)) :=
      mul_le_mul hlo_ABH hlo_AEF (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ABF (show 0 ≤ (sarea (V 0) (V 4) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr8,hp0,hp1,hp2]
  have hs33 : (79527/500000) ≤ (-(sarea (V 0) (V 5) (V 8))) := by
    have hp0 : ((279/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 3) (V 5))*(-(sarea (V 0) (V 4) (V 8))) :=
      mul_le_mul hlo_ACF hlo_AER (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 8))*(sarea (V 0) (V 4) (V 5)) :=
      mul_le_mul hlo_ACR hlo_AEF (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACE (show 0 ≤ (-(sarea (V 0) (V 5) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr10,hp0,hp1,hp2]
  have hs35 : (6679/62500) ≤ (-(sarea (V 0) (V 5) (V 6))) := by
    have hp0 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 5))*(sarea (V 0) (V 6) (V 8)) :=
      mul_le_mul hlo_ACF hlo_APR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(79527/500000) ≤ (sarea (V 0) (V 3) (V 6))*(-(sarea (V 0) (V 5) (V 8))) :=
      mul_le_mul hlo_ACP hs33 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACR (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr12,hp0,hp1,hp2]
  have hs40 : (10851/100000) ≤ (-(sarea (V 2) (V 6) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 2) (V 6))*(-(sarea (V 2) (V 4) (V 8))) :=
      mul_le_mul hlo_ABP hlo_BER (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 2) (V 8))*(sarea (V 2) (V 4) (V 6)) :=
      mul_le_mul hlo_ABR hlo_BEP (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ABE (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr13,hp0,hp1,hp2]
  have hs53 : (177213/1000000) ≤ (sarea (V 2) (V 3) (V 4)) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 2) (V 3) (V 6))*(-(sarea (V 3) (V 4) (V 8))) :=
      mul_le_mul hlo_BCP hlo_CER (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 2) (V 3) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_BCR hlo_CEP (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (sarea (V 2) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr16,hp0,hp1,hp2]
  have hs72 : (69063/500000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hp0 : ((177213/1000000) : ℝ)*(279/1000) ≤ (sarea (V 2) (V 3) (V 4))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs53 hlo_EPR (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 4) (V 8))) :=
      mul_le_mul hlo_BEP hlo_CER (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_BER (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr19,hp0,hp1,hp2]
  have hs95 : (109107/1000000) ≤ (-(sarea (V 0) (V 1) (V 7))) := by
    have hp0 : ((26019/200000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 4) (V 1))*(sarea (V 5) (V 1) (V 7)) :=
      mul_le_mul hs25 hlo_FHQ (by norm_num) (show 0 ≤ (sarea (V 0) (V 4) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 5) (V 1))*(-(sarea (V 4) (V 1) (V 7))) :=
      mul_le_mul hlo_AFH hlo_EHQ (by norm_num) (show 0 ≤ (sarea (V 0) (V 5) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_EFH (show 0 ≤ (-(sarea (V 0) (V 1) (V 7))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,7)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr20,hp0,hp1,hp2]
  have hs101 : (19199/200000) ≤ (sarea (V 0) (V 2) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(10851/100000) ≤ (sarea (V 0) (V 3) (V 6))*(-(sarea (V 2) (V 6) (V 8))) :=
      mul_le_mul hlo_ACP hs40 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 2) (V 3) (V 6)) :=
      mul_le_mul hlo_APR hlo_BCP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (sarea (V 0) (V 2) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr21,hp0,hp1,hp2]
  have hs102 : (21291/200000) ≤ (-(sarea (V 3) (V 6) (V 9))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 6))*(-(sarea (V 2) (V 6) (V 9))) :=
      mul_le_mul hlo_ACP hlo_BPS (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 9))*(sarea (V 2) (V 3) (V 6)) :=
      mul_le_mul hlo_APS hlo_BCP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs4 (show 0 ≤ (-(sarea (V 3) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr22,hp0,hp1,hp2]
  have hs106 : (60621/500000) ≤ (-(sarea (V 2) (V 6) (V 8))) := by
    have hp0 : ((19199/200000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 2) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs101 hlo_EPR (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 2) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hlo_BEP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr24,hp0,hp1,hp2]
  have hs107 : (33241/250000) ≤ (sarea (V 5) (V 6) (V 8)) := by
    have hp0 : ((6679/62500) : ℝ)*(60621/500000) ≤ (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 2) (V 6) (V 8))) :=
      mul_le_mul hs35 hs106 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 8))*(-(sarea (V 2) (V 5) (V 6))) :=
      mul_le_mul hlo_APR hlo_BFP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs4 (show 0 ≤ (sarea (V 5) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr25,hp0,hp1,hp2]
  have hs112 : (19871/100000) ≤ (-(sarea (V 0) (V 4) (V 6))) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_ACP hlo_EPR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(69063/500000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hs72 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs113 : (132743/1000000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_ACP hlo_EPR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(69063/500000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hs72 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs118 : (26911/250000) ≤ (-(sarea (V 0) (V 5) (V 6))) := by
    have hp0 : ((93/1000) : ℝ)*(33241/250000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 5) (V 6) (V 8)) :=
      mul_le_mul hlo_ACP hs107 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hlo_APR hlo_CFP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr28,hp0,hp1,hp2]
  have hs124 : (11877/125000) ≤ (sarea (V 0) (V 6) (V 9)) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 6) (V 8) (V 9)) :=
      mul_le_mul hlo_ACP hlo_PRS (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(21291/200000) ≤ (sarea (V 0) (V 6) (V 8))*(-(sarea (V 3) (V 6) (V 9))) :=
      mul_le_mul hlo_APR hs102 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (sarea (V 0) (V 6) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr29,hp0,hp1,hp2]
  have hs128 : (191861/1000000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 2) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_BCP hlo_EPR (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(132743/1000000) ≤ (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_BEP hs113 (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs3 (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr32,hp0,hp1,hp2]
  have hs149 : (98843/1000000) ≤ (-(sarea (V 0) (V 5) (V 7))) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 4) (V 7))*(sarea (V 5) (V 1) (V 7)) :=
      mul_le_mul hlo_AEQ hlo_FHQ (by norm_num) (show 0 ≤ (sarea (V 0) (V 4) (V 7)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,4,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((109107/1000000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 1) (V 7)))*(-(sarea (V 4) (V 5) (V 7))) :=
      mul_le_mul hs95 hlo_EFQ (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 1) (V 7))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,7)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_EHQ (show 0 ≤ (-(sarea (V 0) (V 5) (V 7))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,7)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr39,hp0,hp1,hp2]
  have hs162 : (279/1250) ≤ (-(sarea (V 0) (V 4) (V 9))) := by
    have hp0 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 9))*(-(sarea (V 4) (V 8) (V 9))) :=
      mul_le_mul hlo_ACS hlo_ERS (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 8) (V 9))*(-(sarea (V 3) (V 4) (V 9))) :=
      mul_le_mul hlo_ARS hlo_CES (by norm_num) (show 0 ≤ (sarea (V 0) (V 8) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_CRS (show 0 ≤ (-(sarea (V 0) (V 4) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr40,hp0,hp1,hp2]
  have hs170 : (119673/1000000) ≤ (sarea (V 4) (V 6) (V 9)) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (-(sarea (V 3) (V 4) (V 9)))*(sarea (V 6) (V 8) (V 9)) :=
      mul_le_mul hlo_CES hlo_PRS (by norm_num) (show 0 ≤ (-(sarea (V 3) (V 4) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((21291/200000) : ℝ)*(93/1000) ≤ (-(sarea (V 3) (V 6) (V 9)))*(-(sarea (V 4) (V 8) (V 9))) :=
      mul_le_mul hs102 hlo_ERS (by norm_num) (show 0 ≤ (-(sarea (V 3) (V 6) (V 9))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_CRS (show 0 ≤ (sarea (V 4) (V 6) (V 9)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr41,hp0,hp1,hp2]
  have hs178 : (-(sarea (V 0) (V 4) (V 6))) ≤ (289243/1000000) := by
    linarith only [hr42, hhi_ABE, hs101, hlo_BEP]
  have hs185 : (-(sarea (V 2) (V 6) (V 8))) ≤ (196587/1000000) := by
    linarith only [hr43, hs101, hhi_ABR, hlo_APR]
  have hs190 : (483571/1000000) ≤ (sarea (V 0) (V 3) (V 4)) := by
    linarith only [hr44, hlo_ACP, hs112, hs128]
  have hs192 : (73411/250000) ≤ (sarea (V 0) (V 3) (V 5)) := by
    linarith only [hr45, hlo_ACP, hs118, hlo_CFP]
  have hs197 : (318743/1000000) ≤ (sarea (V 0) (V 3) (V 8)) := by
    linarith only [hr46, hlo_ACP, hlo_APR, hs113]
  have hs201 : (1023/2500) ≤ (-(sarea (V 0) (V 4) (V 8))) := by
    linarith only [hr47, hs162, hlo_ARS, hlo_ERS]
  have hs234 : (305673/1000000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    linarith only [hr48, hs170, hlo_ERS, hlo_PRS]
  have hs241 : (243483/1000000) ≤ (-(sarea (V 0) (V 4) (V 9))) := by
    have hv := p.barycentric_upper (V 0) (V 4) ((-483571/1000000)) (0) ((-1023/2500)) (0)
      (show sarea (V 0) (V 4) (V 3) ≤ (-483571/1000000) from by norm_num [sarea] at hs190 ⊢; nlinarith only [hs190]) (by change sarea (V 0) (V 4) (V 4) ≤ 0; rw [sarea_self₂₃]) (show sarea (V 0) (V 4) (V 8) ≤ (-1023/2500) from by norm_num [sarea] at hs201 ⊢; nlinarith only [hs201])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 0) (V 4) (V 9) ≤ 3*(((-483571/1000000))+(0)+((-1023/2500)))+2*(0) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs250 : (50351/500000) ≤ (-(sarea (V 2) (V 6) (V 9))) := by
    have hv := p.barycentric_upper (V 2) (V 6) ((-93/1000)) ((-93/1000)) ((-60621/500000)) ((-93/1000))
      (show sarea (V 2) (V 6) (V 3) ≤ (-93/1000) from by norm_num [sarea] at hlo_BCP ⊢; nlinarith only [hlo_BCP]) (show sarea (V 2) (V 6) (V 4) ≤ (-93/1000) from by norm_num [sarea] at hlo_BEP ⊢; nlinarith only [hlo_BEP]) (show sarea (V 2) (V 6) (V 8) ≤ (-60621/500000) from by norm_num [sarea] at hs106 ⊢; nlinarith only [hs106])
      (by norm_num) (by norm_num) (by norm_num)
    change 11*sarea (V 2) (V 6) (V 9) ≤ 3*(((-93/1000))+((-93/1000))+((-60621/500000)))+2*((-93/1000)) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs256 : (135691/1000000) ≤ (sarea (V 4) (V 6) (V 9)) := by
    have hv := p.barycentric_lower (V 4) (V 6) ((191861/1000000)) (0) ((305673/1000000)) (0)
      (show (191861/1000000) ≤ sarea (V 4) (V 6) (V 3) from by norm_num [sarea] at hs128 ⊢; nlinarith only [hs128]) (by change 0 ≤ sarea (V 4) (V 6) (V 4); rw [sarea_self₁₃]) (show (305673/1000000) ≤ sarea (V 4) (V 6) (V 8) from by norm_num [sarea] at hs234 ⊢; nlinarith only [hs234])
      (by norm_num) (by norm_num) (by norm_num)
    change 3*(((191861/1000000))+(0)+((305673/1000000)))+2*(0) ≤ 11*sarea (V 4) (V 6) (V 9) at hv
    norm_num [sarea] at hv ⊢
    nlinarith only [hv]
  have hs267 : (sarea (V 0) (V 2) (V 6)) ≤ (38193/250000) := by
    linarith only [hr2, hhi_ABS, hs124, hs250]
  have hs268 : (429483/1000000) ≤ (-(sarea (V 0) (V 4) (V 8))) := by
    linarith only [hr4, hs241, hlo_ARS, hlo_ERS]
  have hs274 : (321691/1000000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    linarith only [hr6, hs256, hlo_ERS, hlo_PRS]
  have hs279 : (8451/62500) ≤ (sarea (V 0) (V 3) (V 1)) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 2) (V 3))*(sarea (V 0) (V 5) (V 1)) :=
      mul_le_mul hlo_ABC hlo_AFH (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 3)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(73411/250000) ≤ (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 5)) :=
      mul_le_mul hlo_ABH hs192 (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ABF (show 0 ≤ (sarea (V 0) (V 3) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr7,hp0,hp1,hp2]
  have hs291 : (27529/250000) ≤ (sarea (V 0) (V 4) (V 5)) := by
    have hp0 : ((483571/1000000) : ℝ)*(98843/1000000) ≤ (sarea (V 0) (V 3) (V 4))*(-(sarea (V 0) (V 5) (V 7))) :=
      mul_le_mul hs190 hs149 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((73411/250000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 5))*(sarea (V 0) (V 4) (V 7)) :=
      mul_le_mul hs192 hlo_AEQ (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACQ (show 0 ≤ (sarea (V 0) (V 4) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr9,hp0,hp1,hp2]
  have hs292 : (247059/1000000) ≤ (-(sarea (V 0) (V 5) (V 8))) := by
    have hp0 : ((73411/250000) : ℝ)*(429483/1000000) ≤ (sarea (V 0) (V 3) (V 5))*(-(sarea (V 0) (V 4) (V 8))) :=
      mul_le_mul hs192 hs268 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((318743/1000000) : ℝ)*(27529/250000) ≤ (sarea (V 0) (V 3) (V 8))*(sarea (V 0) (V 4) (V 5)) :=
      mul_le_mul hs197 hs291 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACE (show 0 ≤ (-(sarea (V 0) (V 5) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr10,hp0,hp1,hp2]
  have hs293 : (111371/500000) ≤ (-(sarea (V 0) (V 4) (V 6))) := by
    have hp0 : ((483571/1000000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 4))*(sarea (V 0) (V 6) (V 8)) :=
      mul_le_mul hs190 hlo_APR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(429483/1000000) ≤ (sarea (V 0) (V 3) (V 6))*(-(sarea (V 0) (V 4) (V 8))) :=
      mul_le_mul hlo_ACP hs268 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACR (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr11,hp0,hp1,hp2]
  have hs295 : (sarea (V 0) (V 3) (V 6)) ≤ (38007/250000) := by
    have hp0 : (sarea (V 0) (V 3) (V 8))*(-(sarea (V 0) (V 4) (V 6))) ≤ ((19061055777/50000000000) : ℝ)*(289243/1000000) :=
      mul_le_mul hhi_ACR hs178 (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((483571/1000000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 4))*(sarea (V 0) (V 6) (V 8)) :=
      mul_le_mul hs190 hlo_APR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs268 (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr11,hp0,hp1,hp2]
  have hs296 : (65953/500000) ≤ (-(sarea (V 0) (V 5) (V 6))) := by
    have hp0 : ((73411/250000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 5))*(sarea (V 0) (V 6) (V 8)) :=
      mul_le_mul hs192 hlo_APR (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(247059/1000000) ≤ (sarea (V 0) (V 3) (V 6))*(-(sarea (V 0) (V 5) (V 8))) :=
      mul_le_mul hlo_ACP hs292 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ACR (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr12,hp0,hp1,hp2]
  have hs304 : (69803/500000) ≤ (sarea (V 2) (V 3) (V 1)) := by
    have hp0 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 1) (V 6))) :=
      mul_le_mul hlo_ABC hlo_CHP (by norm_num) (show 0 ≤ (sarea (V 0) (V 2) (V 3)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((8451/62500) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 1))*(sarea (V 2) (V 3) (V 6)) :=
      mul_le_mul hs279 hlo_BCP (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs295 (show 0 ≤ (sarea (V 2) (V 3) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,1)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr14,hp0,hp1,hp2]
  have hs311 : (11963/125000) ≤ (sarea (V 0) (V 3) (V 6)) := by
    have hp0 : ((73411/250000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 5))*(-(sarea (V 3) (V 1) (V 6))) :=
      mul_le_mul hs192 hlo_CHP (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((8451/62500) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 1))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hs279 hlo_CFP (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_CFH (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr15,hp0,hp1,hp2]
  have hs318 : (224309/1000000) ≤ (sarea (V 2) (V 3) (V 4)) := by
    have hp0 : ((93/1000) : ℝ)*(279/1000) ≤ (sarea (V 2) (V 3) (V 6))*(-(sarea (V 3) (V 4) (V 8))) :=
      mul_le_mul hlo_BCP hlo_CER (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(191861/1000000) ≤ (sarea (V 2) (V 3) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_BCR hs128 (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (sarea (V 2) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr16,hp0,hp1,hp2]
  have hs319 : (11677/125000) ≤ (sarea (V 2) (V 3) (V 6)) := by
    have hp0 : ((279/1000) : ℝ)*(93/1000) ≤ (sarea (V 2) (V 3) (V 5))*(-(sarea (V 3) (V 1) (V 6))) :=
      mul_le_mul hlo_BCF hlo_CHP (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 5)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((69803/500000) : ℝ)*(93/1000) ≤ (sarea (V 2) (V 3) (V 1))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hs304 hlo_CFP (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 1)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,1)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_CFH (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr17,hp0,hp1,hp2]
  have hs325 : (19851/100000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hp0 : ((483571/1000000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 3) (V 4))*(sarea (V 2) (V 4) (V 6)) :=
      mul_le_mul hs190 hlo_BEP (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 4)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((111371/500000) : ℝ)*(224309/1000000) ≤ (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 2) (V 3) (V 4)) :=
      mul_le_mul hs293 hs318 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hhi_ABE (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr18,hp0,hp1,hp2]
  have hs377 : (53973/250000) ≤ (sarea (V 4) (V 5) (V 6)) := by
    have hp0 : ((111371/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 2) (V 5) (V 6))) :=
      mul_le_mul hs293 hlo_BFP (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((65953/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 5) (V 6)))*(sarea (V 2) (V 4) (V 6)) :=
      mul_le_mul hs296 hlo_BEP (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs267 (show 0 ≤ (sarea (V 4) (V 5) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr23,hp0,hp1,hp2]
  have hs388 : (252269/1000000) ≤ (-(sarea (V 0) (V 4) (V 6))) := by
    have hp0 : ((11963/125000) : ℝ)*(321691/1000000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs311 hs274 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(19851/100000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hs325 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs389 : (170267/1000000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hp0 : ((11963/125000) : ℝ)*(321691/1000000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs311 hs274 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(19851/100000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hs325 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs178 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs390 : (sarea (V 0) (V 3) (V 6)) ≤ (59071/500000) := by
    have hp0 : (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) ≤ ((289243/1000000) : ℝ)*(97611/500000) :=
      mul_le_mul hs178 hs8 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((93/1000) : ℝ)*(19851/100000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 4) (V 6)) :=
      mul_le_mul hlo_APR hs325 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs274 (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs393 : (sarea (V 3) (V 4) (V 6)) ≤ (69031/250000) := by
    have hp0 : (-(sarea (V 0) (V 4) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) ≤ ((289243/1000000) : ℝ)*(97611/500000) :=
      mul_le_mul hs178 hs8 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((11963/125000) : ℝ)*(321691/1000000) ≤ (sarea (V 0) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs311 hs274 (by norm_num) (show 0 ≤ (sarea (V 0) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hlo_APR (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr26,hp0,hp1,hp2]
  have hs394 : (177043/1000000) ≤ (sarea (V 5) (V 1) (V 6)) := by
    have hp0 : ((65953/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 3) (V 1) (V 6))) :=
      mul_le_mul hs296 hlo_CHP (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hlo_AHP hlo_CFP (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs390 (show 0 ≤ (sarea (V 5) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr27,hp0,hp1,hp2]
  have hs395 : (-(sarea (V 0) (V 5) (V 6))) ≤ (100061/500000) := by
    have hp0 : (sarea (V 0) (V 3) (V 6))*(sarea (V 5) (V 1) (V 6)) ≤ ((59071/500000) : ℝ)*(115371/500000) :=
      mul_le_mul hs390 hs13 (show 0 ≤ (sarea (V 5) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hlo_AHP hlo_CFP (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hlo_CHP (show 0 ≤ (-(sarea (V 0) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr27,hp0,hp1,hp2]
  have hs401 : (sarea (V 5) (V 6) (V 8)) ≤ (317847/1000000) := by
    have hp0 : (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) ≤ ((100061/500000) : ℝ)*(97611/500000) :=
      mul_le_mul hs395 hs8 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((93/1000) : ℝ)*(93/1000) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hlo_APR hlo_CFP (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs311 (show 0 ≤ (sarea (V 5) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr28,hp0,hp1,hp2]
  have hs408 : (20219/62500) ≤ (sarea (V 4) (V 1) (V 6)) := by
    have hp0 : ((252269/1000000) : ℝ)*(177043/1000000) ≤ (-(sarea (V 0) (V 4) (V 6)))*(sarea (V 5) (V 1) (V 6)) :=
      mul_le_mul hs388 hs394 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 4) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(53973/250000) ≤ (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) :=
      mul_le_mul hlo_AHP hs377 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs395 (show 0 ≤ (sarea (V 4) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr30,hp0,hp1,hp2]
  have hs411 : (25931/125000) ≤ (sarea (V 1) (V 6) (V 8)) := by
    have hp0 : ((93/1000) : ℝ)*(321691/1000000) ≤ (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_AHP hs274 (by norm_num) (show 0 ≤ (-(sarea (V 0) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(20219/62500) ≤ (sarea (V 0) (V 6) (V 8))*(sarea (V 4) (V 1) (V 6)) :=
      mul_le_mul hlo_APR hs408 (by norm_num) (show 0 ≤ (sarea (V 0) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs178 (show 0 ≤ (sarea (V 1) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr31,hp0,hp1,hp2]
  have hs414 : (83089/500000) ≤ (-(sarea (V 2) (V 6) (V 8))) := by
    have hp0 : ((11677/125000) : ℝ)*(321691/1000000) ≤ (sarea (V 2) (V 3) (V 6))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs319 hs274 (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(170267/1000000) ≤ (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_BEP hs389 (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs393 (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr32,hp0,hp1,hp2]
  have hs416 : (sarea (V 2) (V 3) (V 6)) ≤ (59759/500000) := by
    have hp0 : (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 3) (V 4) (V 6)) ≤ ((196587/1000000) : ℝ)*(69031/250000) :=
      mul_le_mul hs185 hs393 (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((93/1000) : ℝ)*(170267/1000000) ≤ (sarea (V 2) (V 4) (V 6))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_BEP hs389 (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs274 (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr32,hp0,hp1,hp2]
  have hs423 : (98441/1000000) ≤ (sarea (V 2) (V 3) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(170267/1000000) ≤ (-(sarea (V 2) (V 5) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_BFP hs389 (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((83089/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hs414 hlo_CFP (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs401 (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr33,hp0,hp1,hp2]
  have hs424 : (65449/250000) ≤ (sarea (V 5) (V 6) (V 8)) := by
    have hp0 : ((93/1000) : ℝ)*(170267/1000000) ≤ (-(sarea (V 2) (V 5) (V 6)))*(-(sarea (V 3) (V 6) (V 8))) :=
      mul_le_mul hlo_BFP hs389 (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((83089/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 2) (V 6) (V 8)))*(sarea (V 3) (V 5) (V 6)) :=
      mul_le_mul hs414 hlo_CFP (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs416 (show 0 ≤ (sarea (V 5) (V 6) (V 8)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr33,hp0,hp1,hp2]
  have hs428 : (183769/1000000) ≤ (-(sarea (V 2) (V 1) (V 6))) := by
    have hp0 : ((98441/1000000) : ℝ)*(25931/125000) ≤ (sarea (V 2) (V 3) (V 6))*(sarea (V 1) (V 6) (V 8)) :=
      mul_le_mul hs423 hs411 (by norm_num) (show 0 ≤ (sarea (V 2) (V 3) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((83089/500000) : ℝ)*(93/1000) ≤ (-(sarea (V 2) (V 6) (V 8)))*(-(sarea (V 3) (V 1) (V 6))) :=
      mul_le_mul hs414 hlo_CHP (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs8 (show 0 ≤ (-(sarea (V 2) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr34,hp0,hp1,hp2]
  have hs437 : (276031/1000000) ≤ (sarea (V 4) (V 5) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(65449/250000) ≤ (sarea (V 2) (V 4) (V 6))*(sarea (V 5) (V 6) (V 8)) :=
      mul_le_mul hlo_BEP hs424 (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(321691/1000000) ≤ (-(sarea (V 2) (V 5) (V 6)))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_BFP hs274 (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 5) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs185 (show 0 ≤ (sarea (V 4) (V 5) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr35,hp0,hp1,hp2]
  have hs438 : (398853/1000000) ≤ (sarea (V 4) (V 1) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(25931/125000) ≤ (sarea (V 2) (V 4) (V 6))*(sarea (V 1) (V 6) (V 8)) :=
      mul_le_mul hlo_BEP hs411 (by norm_num) (show 0 ≤ (sarea (V 2) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((183769/1000000) : ℝ)*(321691/1000000) ≤ (-(sarea (V 2) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hs428 hs274 (by norm_num) (show 0 ≤ (-(sarea (V 2) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs185 (show 0 ≤ (sarea (V 4) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr36,hp0,hp1,hp2]
  have hs441 : (27201/100000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hp0 : ((93/1000) : ℝ)*(398853/1000000) ≤ (sarea (V 3) (V 5) (V 6))*(sarea (V 4) (V 1) (V 6)) :=
      mul_le_mul hlo_CFP hs438 (by norm_num) (show 0 ≤ (sarea (V 3) (V 5) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(276031/1000000) ≤ (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) :=
      mul_le_mul hlo_CHP hs437 (by norm_num) (show 0 ≤ (-(sarea (V 3) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs13 (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr37,hp0,hp1,hp2]
  have hs444 : (sarea (V 4) (V 1) (V 6)) ≤ (20453/50000) := by
    have hp0 : (sarea (V 3) (V 4) (V 6))*(sarea (V 5) (V 1) (V 6)) ≤ ((69031/250000) : ℝ)*(115371/500000) :=
      mul_le_mul hs393 hs13 (show 0 ≤ (sarea (V 5) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)))) (by norm_num)
    have hp1 : ((93/1000) : ℝ)*(276031/1000000) ≤ (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) :=
      mul_le_mul hlo_CHP hs437 (by norm_num) (show 0 ≤ (-(sarea (V 3) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hlo_CFP (show 0 ≤ (sarea (V 4) (V 1) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr37,hp0,hp1,hp2]
  have hs453 : (211081/1000000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hp0 : ((27201/100000) : ℝ)*(25931/125000) ≤ (sarea (V 3) (V 4) (V 6))*(sarea (V 1) (V 6) (V 8)) :=
      mul_le_mul hs441 hs411 (by norm_num) (show 0 ≤ (sarea (V 3) (V 4) (V 6)) from le_of_lt ((show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp1 : ((93/1000) : ℝ)*(321691/1000000) ≤ (-(sarea (V 3) (V 1) (V 6)))*(sarea (V 4) (V 6) (V 8)) :=
      mul_le_mul hlo_CHP hs274 (by norm_num) (show 0 ≤ (-(sarea (V 3) (V 1) (V 6))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))))
    have hp2 := mul_le_mul_of_nonneg_right hs444 (show 0 ≤ (-(sarea (V 3) (V 6) (V 8))) from le_of_lt (neg_pos.mpr (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))))
    nlinarith only [hr38,hp0,hp1,hp2]
  linarith only [hs453, hs8]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppm
