module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmmpmm
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.ScalarBounds
/-! The fixed sign and coordinate row `rmmpmm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpmm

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
  [Bracket.fact (1,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (6,1,9) true, Bracket.fact (6,5,9) true,
    Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (6,3,7) true, Bracket.fact (6,2,7) true,
    Bracket.fact (1,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true,
    Bracket.fact (4,6,7) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,6,9) false,
    Bracket.fact (2,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) true,
    Bracket.fact (1,6,8) false, Bracket.fact (7,9,1) false, Bracket.fact (7,9,5) false, Bracket.fact (7,9,3) false,
    Bracket.fact (7,9,2) false, Bracket.fact (7,9,0) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,1) false,
    Bracket.fact (7,8,5) false, Bracket.fact (7,8,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false,
    Bracket.fact (2,5,6) false, Bracket.fact (0,5,6) false, Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false,
    Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) false, Bracket.fact (0,2,3) true,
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
  have hlo_ACR : (93/1000) ≤ (sarea (V 0) (V 3) (V 8)) := by
    have hb := p.signed_clearance 0 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCH : (sarea (V 2) (V 3) (V 1)) ≤ (195208328873/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 1 true
      [(1,[2, 5]), (-1,[1, 5])] ((195208328873/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_ABC : (93/1000) ≤ (sarea (V 0) (V 2) (V 3)) := by
    have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CHR : (279/1000) ≤ (-(sarea (V 3) (V 1) (V 8))) := by
    have hb := p.one_cost 3 8 1 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACH : (93/1000) ≤ (sarea (V 0) (V 3) (V 1)) := by
    have hb := p.signed_clearance 0 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCR : (93/1000) ≤ (sarea (V 2) (V 3) (V 8)) := by
    have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABR : (93/1000) ≤ (sarea (V 0) (V 2) (V 8)) := by
    have hb := p.signed_clearance 0 2 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_ACH : (sarea (V 0) (V 3) (V 1)) ≤ (39041630063/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 1 true
      [(1,[2, 5]), (-1,[0, 2])] ((39041630063/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AHR : (279/1000) ≤ (-(sarea (V 0) (V 1) (V 8))) := by
    have hb := p.one_cost 0 8 1 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABH : (93/1000) ≤ (sarea (V 0) (V 2) (V 1)) := by
    have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AFP : (-(sarea (V 0) (V 5) (V 6))) ≤ (46934340129/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 6 false
      [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((46934340129/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_HPR : (93/1000) ≤ (-(sarea (V 1) (V 6) (V 8))) := by
    have hb := p.signed_clearance 1 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AHP : (93/1000) ≤ (-(sarea (V 0) (V 1) (V 6))) := by
    have hb := p.signed_clearance 0 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FPR : (93/1000) ≤ (-(sarea (V 5) (V 6) (V 8))) := by
    have hb := p.signed_clearance 5 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_APR : (279/1000) ≤ (-(sarea (V 0) (V 6) (V 8))) := by
    have hb := p.one_cost 0 8 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHP : (93/1000) ≤ (sarea (V 5) (V 1) (V 6)) := by
    have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BEQ : (93/1000) ≤ (sarea (V 2) (V 4) (V 7)) := by
    have hb := p.signed_clearance 2 4 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_EPR : (sarea (V 4) (V 6) (V 8)) ≤ (44159890727/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 8 true
      [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((44159890727/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BEP : (93/1000) ≤ (sarea (V 2) (V 4) (V 6)) := by
    have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EQR : (93/1000) ≤ (sarea (V 4) (V 7) (V 8)) := by
    have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BER : (279/1000) ≤ (-(sarea (V 2) (V 4) (V 8))) := by
    have hb := p.one_cost 2 8 4 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EPQ : (93/1000) ≤ (-(sarea (V 4) (V 6) (V 7))) := by
    have hb := p.signed_clearance 4 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_PQR : (-(sarea (V 6) (V 7) (V 8))) ≤ (44806967657/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 7 8 false
      [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10])] ((44806967657/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BPQ : (93/1000) ≤ (-(sarea (V 2) (V 6) (V 7))) := by
    have hb := p.signed_clearance 2 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BQR : (279/1000) ≤ (-(sarea (V 2) (V 7) (V 8))) := by
    have hb := p.one_cost 2 8 7 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AHR : (-(sarea (V 0) (V 1) (V 8))) ≤ (134809/200000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 8 false
      [(1,[5, 10]), (-1,[0, 10])] ((134809/200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_QRS : (93/1000) ≤ (-(sarea (V 7) (V 8) (V 9))) := by
    have hb := p.signed_clearance 7 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AQR : (279/1000) ≤ (-(sarea (V 0) (V 7) (V 8))) := by
    have hb := p.one_cost 0 8 7 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_HRS : (93/1000) ≤ (-(sarea (V 1) (V 8) (V 9))) := by
    have hb := p.signed_clearance 1 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (1,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ARS : (93/1000) ≤ (sarea (V 0) (V 8) (V 9)) := by
    have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_HQR : (279/1000) ≤ (-(sarea (V 1) (V 7) (V 8))) := by
    have hb := p.one_cost 1 8 7 6 (by decide) (triangleTests_sound (a := 1) (b := 8) (c := 7) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ERS : (93/1000) ≤ (-(sarea (V 4) (V 8) (V 9))) := by
    have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AER : (279/1000) ≤ (-(sarea (V 0) (V 4) (V 8))) := by
    have hb := p.one_cost 0 8 4 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EHR : (279/1000) ≤ (sarea (V 4) (V 1) (V 8)) := by
    have hb := p.one_cost 4 1 8 6 (by decide) (triangleTests_sound (a := 4) (b := 1) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ABP : (93/1000) ≤ (sarea (V 0) (V 2) (V 6)) := by
    have hb := p.signed_clearance 0 2 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BHP : (93/1000) ≤ (-(sarea (V 2) (V 1) (V 6))) := by
    have hb := p.signed_clearance 2 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCP : (93/1000) ≤ (sarea (V 2) (V 3) (V 6)) := by
    have hb := p.signed_clearance 2 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_ACP : (93/1000) ≤ (sarea (V 0) (V 3) (V 6)) := by
    have hb := p.signed_clearance 0 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CFR : (-(sarea (V 3) (V 5) (V 8))) ≤ (5449545981/8000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5449545981/8000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CER : (279/1000) ≤ (-(sarea (V 3) (V 4) (V 8))) := by
    have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FRS : (93/1000) ≤ (-(sarea (V 5) (V 8) (V 9))) := by
    have hb := p.signed_clearance 5 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CRS : (93/1000) ≤ (sarea (V 3) (V 8) (V 9)) := by
    have hb := p.signed_clearance 3 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFR : (279/1000) ≤ (sarea (V 4) (V 5) (V 8)) := by
    have hb := p.one_cost 4 5 8 6 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 8) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CEP : (sarea (V 3) (V 4) (V 6)) ≤ (857825633/2000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 6 true
      [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((857825633/2000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_HPQ : (93/1000) ≤ (sarea (V 1) (V 6) (V 7)) := by
    have hb := p.signed_clearance 1 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CHP : (93/1000) ≤ (-(sarea (V 3) (V 1) (V 6))) := by
    have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CPQ : (93/1000) ≤ (-(sarea (V 3) (V 6) (V 7))) := by
    have hb := p.signed_clearance 3 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EHP : (93/1000) ≤ (sarea (V 4) (V 1) (V 6)) := by
    have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AHP : (-(sarea (V 0) (V 1) (V 6))) ≤ (75831815017/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 1 6 false
      [(1,[5, 6]), (-1,[0, 6])] ((75831815017/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFH : (93/1000) ≤ (sarea (V 3) (V 5) (V 1)) := by
    have hb := p.signed_clearance 3 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFH : (93/1000) ≤ (sarea (V 0) (V 5) (V 1)) := by
    have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AEP : (sarea (V 0) (V 4) (V 6)) ≤ (14912634417/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 6 true
      [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((14912634417/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_APQ : (93/1000) ≤ (-(sarea (V 0) (V 6) (V 7))) := by
    have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BRS : (93/1000) ≤ (sarea (V 2) (V 8) (V 9)) := by
    have hb := p.signed_clearance 2 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,8,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BHR : (279/1000) ≤ (-(sarea (V 2) (V 1) (V 8))) := by
    have hb := p.one_cost 2 8 1 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFR : (279/1000) ≤ (-(sarea (V 0) (V 5) (V 8))) := by
    have hb := p.one_cost 0 8 5 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_FHR : (93/1000) ≤ (sarea (V 5) (V 1) (V 8)) := by
    have hb := p.signed_clearance 5 1 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_EFP : (93/1000) ≤ (sarea (V 4) (V 5) (V 6)) := by
    have hb := p.signed_clearance 4 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AEP : (93/1000) ≤ (sarea (V 0) (V 4) (V 6)) := by
    have hb := p.signed_clearance 0 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_AFP : (93/1000) ≤ (-(sarea (V 0) (V 5) (V 6))) := by
    have hb := p.signed_clearance 0 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CEQ : (sarea (V 3) (V 4) (V 7)) ≤ (155488621047/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 4 7 true
      [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((155488621047/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_EPR : (93/1000) ≤ (sarea (V 4) (V 6) (V 8)) := by
    have hb := p.signed_clearance 4 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CEP : (93/1000) ≤ (sarea (V 3) (V 4) (V 6)) := by
    have hb := p.signed_clearance 3 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_PQR : (93/1000) ≤ (-(sarea (V 6) (V 7) (V 8))) := by
    have hb := p.signed_clearance 6 7 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_CQR : (279/1000) ≤ (-(sarea (V 3) (V 7) (V 8))) := by
    have hb := p.one_cost 3 8 7 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CFP : (-(sarea (V 3) (V 5) (V 6))) ≤ (36428600467/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 6 false
      [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((36428600467/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CPR : (279/1000) ≤ (-(sarea (V 3) (V 6) (V 8))) := by
    have hb := p.one_cost 3 8 6 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hlo_BCS : (93/1000) ≤ (sarea (V 2) (V 3) (V 9)) := by
    have hb := p.signed_clearance 2 3 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCQ : (sarea (V 2) (V 3) (V 7)) ≤ (220621/500000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 7 true
      [(1,[2, 9]), (-1,[1, 9])] ((220621/500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CQS : (-(sarea (V 3) (V 7) (V 9))) ≤ (41285099183/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 9 false
      [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((41285099183/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BQR : (-(sarea (V 2) (V 7) (V 8))) ≤ (22880550907/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 7 8 false
      [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((22880550907/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_AEH : (279/1000) ≤ (sarea (V 0) (V 4) (V 1)) := by
    have hb := p.one_cost 0 4 1 6 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AEH : (sarea (V 0) (V 4) (V 1)) ≤ (134809/200000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 1 true
      [(1,[5]), (-1,[0])] ((134809/200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EHP : (sarea (V 4) (V 1) (V 6)) ≤ (86291743407/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 6 true
      [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((86291743407/500000000000))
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
  have hhi_ERS : (-(sarea (V 4) (V 8) (V 9))) ≤ (31/200) := by
    have hb := p.fan_ceiling.2.1
    change sarea (V 8) (V 4) (V 9) ≤ 31/200 at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CQR : (-(sarea (V 3) (V 7) (V 8))) ≤ (31828444029/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((31828444029/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CQS : (93/1000) ≤ (-(sarea (V 3) (V 7) (V 9))) := by
    have hb := p.signed_clearance 3 7 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_QRS : (-(sarea (V 7) (V 8) (V 9))) ≤ (12673549051/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((12673549051/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EFP : (sarea (V 4) (V 5) (V 6)) ≤ (1648076291/7812500000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 6 true
      [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((1648076291/7812500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EFR : (sarea (V 4) (V 5) (V 8)) ≤ (36353595827/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 5 8 true
      [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((36353595827/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FPR : (-(sarea (V 5) (V 6) (V 8))) ≤ (21029304673/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 6 8 false
      [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((21029304673/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EHR : (sarea (V 4) (V 1) (V 8)) ≤ (8299051/12500000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 1 8 true
      [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((8299051/12500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HPR : (-(sarea (V 1) (V 6) (V 8))) ≤ (31737542103/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 6 8 false
      [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((31737542103/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HPQ : (sarea (V 1) (V 6) (V 7)) ≤ (220295411903/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 6 7 true
      [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8])] ((220295411903/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HQR : (-(sarea (V 1) (V 7) (V 8))) ≤ (17873046371/25000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 7 8 false
      [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((17873046371/25000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABC : (sarea (V 0) (V 2) (V 3)) ≤ (8417353013/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 3 true
      [(-1,[0, 1]), (1,[0, 2])] ((8417353013/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABP : (sarea (V 0) (V 2) (V 6)) ≤ (148992856033/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 6 true
      [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((148992856033/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACP : (sarea (V 0) (V 3) (V 6)) ≤ (113033139467/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 6 true
      [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((113033139467/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BCP : (sarea (V 2) (V 3) (V 6)) ≤ (86778402277/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 6 true
      [(1,[2, 7]), (-1,[1, 7])] ((86778402277/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABH : (sarea (V 0) (V 2) (V 1)) ≤ (27740861211/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 1 true
      [(1,[1, 5]), (-1,[0, 1])] ((27740861211/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BHP : (-(sarea (V 2) (V 1) (V 6))) ≤ (484178380961/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 1 6 false
      [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((484178380961/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ABR : (sarea (V 0) (V 2) (V 8)) ≤ (18926420957/50000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((18926420957/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BHR : (-(sarea (V 2) (V 1) (V 8))) ≤ (101546557133/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 1 8 false
      [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((101546557133/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APQ : (-(sarea (V 0) (V 6) (V 7))) ≤ (5082268573/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 7 false
      [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((5082268573/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BPQ : (-(sarea (V 2) (V 6) (V 7))) ≤ (140192380819/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 6 7 false
      [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7])] ((140192380819/500000000000))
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
  have hhi_AFH : (sarea (V 0) (V 5) (V 1)) ≤ (36210910681/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((36210910681/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CFH : (sarea (V 3) (V 5) (V 1)) ≤ (32915274781/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((32915274781/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ACR : (sarea (V 0) (V 3) (V 8)) ≤ (74476722123/200000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((74476722123/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_AFR : (-(sarea (V 0) (V 5) (V 8))) ≤ (49327/62500) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 8 false
      [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((49327/62500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFR : (279/1000) ≤ (-(sarea (V 3) (V 5) (V 8))) := by
    have hb := p.one_cost 3 8 5 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 9) hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_AER : (-(sarea (V 0) (V 4) (V 8))) ≤ (165761/250000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((165761/250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHP : (sarea (V 5) (V 1) (V 6)) ≤ (67983308839/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 6 true
      [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((67983308839/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_APR : (-(sarea (V 0) (V 6) (V 8))) ≤ (287953/500000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 6 8 false
      [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((287953/500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BEQ : (sarea (V 2) (V 4) (V 7)) ≤ (91508483901/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 7 true
      [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((91508483901/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CEQ : (93/1000) ≤ (sarea (V 3) (V 4) (V 7)) := by
    have hb := p.signed_clearance 3 4 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,7)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BCR : (sarea (V 2) (V 3) (V 8)) ≤ (279/2000) := by
    have hb := p.bottom_ear_ceiling
    norm_num [sixConfig,nConfig,sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_BER : (-(sarea (V 2) (V 4) (V 8))) ≤ (35722655827/62500000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((35722655827/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_BCH : (93/1000) ≤ (sarea (V 2) (V 3) (V 1)) := by
    have hb := p.signed_clearance 2 3 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,1)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CHR : (-(sarea (V 3) (V 1) (V 8))) ≤ (332036424387/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 8 false
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((332036424387/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CPQ : (-(sarea (V 3) (V 6) (V 7))) ≤ (689373671/2000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 7 false
      [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((689373671/2000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BRS : (sarea (V 2) (V 8) (V 9)) ≤ (28871503211/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 8 9 true
      [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((28871503211/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_BEP : (sarea (V 2) (V 4) (V 6)) ≤ (12948124569/31250000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 4 6 true
      [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((12948124569/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EPQ : (-(sarea (V 4) (V 6) (V 7))) ≤ (31989231789/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 6 7 false
      [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8])] ((31989231789/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hlo_CFP : (93/1000) ≤ (-(sarea (V 3) (V 5) (V 6))) := by
    have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hhi_CHP : (-(sarea (V 3) (V 1) (V 6))) ≤ (114114632429/250000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 6 false
      [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((114114632429/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FHR : (sarea (V 5) (V 1) (V 8)) ≤ (35455901479/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 1 8 true
      [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((35455901479/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_CPR : (-(sarea (V 3) (V 6) (V 8))) ≤ (44607970929/100000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 6 8 false
      [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((44607970929/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_EQR : (sarea (V 4) (V 7) (V 8)) ≤ (21646007453/125000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((21646007453/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_ARS : (sarea (V 0) (V 8) (V 9)) ≤ (100759/500000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 8 9 true
      [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((100759/500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_HRS : (-(sarea (V 1) (V 8) (V 9))) ≤ (99320199097/500000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 1 8 9 false
      [(-1,[10, 13]), (1,[5, 10]), (1,[11, 12]), (-1,[5, 12])] ((99320199097/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hhi_FRS : (-(sarea (V 5) (V 8) (V 9))) ≤ (222205046371/1000000000000) := by
    have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 5 8 9 false
      [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((222205046371/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    norm_num at hb ⊢
    linarith only [hb]
  have hr1 : (sarea (V 0) (V 4) (V 1)) = (sarea (V 0) (V 4) (V 6)) + (-(sarea (V 0) (V 1) (V 6))) + (sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr20 : (-(sarea (V 3) (V 4) (V 8))) = (-(sarea (V 3) (V 4) (V 9))) + (sarea (V 3) (V 8) (V 9)) + (-(sarea (V 4) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr26 : (-(sarea (V 3) (V 7) (V 8))) = (-(sarea (V 3) (V 7) (V 9))) + (sarea (V 3) (V 8) (V 9)) + (-(sarea (V 7) (V 8) (V 9))) := by
    simp [sarea]; ring
  have hr27 : (sarea (V 4) (V 5) (V 8)) = (sarea (V 4) (V 5) (V 6)) + (sarea (V 4) (V 6) (V 8)) + (-(sarea (V 5) (V 6) (V 8))) := by
    simp [sarea]; ring
  have hr29 : (sarea (V 4) (V 1) (V 8)) = (sarea (V 4) (V 1) (V 6)) + (sarea (V 4) (V 6) (V 8)) + (-(sarea (V 1) (V 6) (V 8))) := by
    simp [sarea]; ring
  have hr33 : (-(sarea (V 1) (V 7) (V 8))) = (sarea (V 1) (V 6) (V 7)) + (-(sarea (V 1) (V 6) (V 8))) + (-(sarea (V 6) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr46 : (sarea (V 0) (V 2) (V 6))*(sarea (V 0) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 0) (V 1) (V 6))) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr48 : (sarea (V 0) (V 2) (V 8))*(sarea (V 0) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 0) (V 1) (V 8))) + (sarea (V 0) (V 2) (V 1))*(sarea (V 0) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr172 : (sarea (V 0) (V 2) (V 6))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 2) (V 1) (V 6))) + (sarea (V 0) (V 2) (V 1))*(sarea (V 2) (V 3) (V 6)) := by
    simp [sarea]; ring
  have hr300 : (sarea (V 0) (V 3) (V 8))*(sarea (V 2) (V 3) (V 1)) = (sarea (V 0) (V 2) (V 3))*(-(sarea (V 3) (V 1) (V 8))) + (sarea (V 0) (V 3) (V 1))*(sarea (V 2) (V 3) (V 8)) := by
    simp [sarea]; ring
  have hr377 : (sarea (V 2) (V 3) (V 9))*(-(sarea (V 3) (V 7) (V 8))) = (sarea (V 2) (V 3) (V 7))*(sarea (V 3) (V 8) (V 9)) + (sarea (V 2) (V 3) (V 8))*(-(sarea (V 3) (V 7) (V 9))) := by
    simp [sarea]; ring
  have hr500 : (sarea (V 2) (V 4) (V 7))*(sarea (V 4) (V 6) (V 8)) = (sarea (V 2) (V 4) (V 6))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 2) (V 4) (V 8)))*(-(sarea (V 4) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr520 : (sarea (V 3) (V 4) (V 7))*(sarea (V 4) (V 6) (V 8)) = (sarea (V 3) (V 4) (V 6))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 3) (V 4) (V 8)))*(-(sarea (V 4) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr691 : (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 3) (V 5) (V 1)) = (sarea (V 0) (V 3) (V 1))*(sarea (V 5) (V 1) (V 6)) + (sarea (V 0) (V 5) (V 1))*(-(sarea (V 3) (V 1) (V 6))) := by
    simp [sarea]; ring
  have hr799 : (sarea (V 0) (V 4) (V 6))*(-(sarea (V 2) (V 6) (V 7))) = (sarea (V 0) (V 2) (V 6))*(-(sarea (V 4) (V 6) (V 7))) + (-(sarea (V 0) (V 6) (V 7)))*(sarea (V 2) (V 4) (V 6)) := by
    simp [sarea]; ring
  have hr827 : (-(sarea (V 0) (V 1) (V 6)))*(sarea (V 4) (V 5) (V 6)) = (sarea (V 0) (V 4) (V 6))*(sarea (V 5) (V 1) (V 6)) + (-(sarea (V 0) (V 5) (V 6)))*(sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr838 : (-(sarea (V 0) (V 5) (V 6)))*(-(sarea (V 1) (V 6) (V 8))) = (-(sarea (V 0) (V 1) (V 6)))*(-(sarea (V 5) (V 6) (V 8))) + (-(sarea (V 0) (V 6) (V 8)))*(sarea (V 5) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr884 : (-(sarea (V 3) (V 5) (V 6)))*(sarea (V 4) (V 6) (V 8)) = (sarea (V 3) (V 4) (V 6))*(-(sarea (V 5) (V 6) (V 8))) + (-(sarea (V 3) (V 6) (V 8)))*(sarea (V 4) (V 5) (V 6)) := by
    simp [sarea]; ring
  have hr886 : (sarea (V 3) (V 4) (V 6))*(sarea (V 1) (V 6) (V 7)) = (-(sarea (V 3) (V 1) (V 6)))*(-(sarea (V 4) (V 6) (V 7))) + (-(sarea (V 3) (V 6) (V 7)))*(sarea (V 4) (V 1) (V 6)) := by
    simp [sarea]; ring
  have hr995 : (sarea (V 2) (V 4) (V 7))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 2) (V 6) (V 7)))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 2) (V 7) (V 8)))*(-(sarea (V 4) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr1015 : (sarea (V 3) (V 4) (V 7))*(-(sarea (V 6) (V 7) (V 8))) = (-(sarea (V 3) (V 6) (V 7)))*(sarea (V 4) (V 7) (V 8)) + (-(sarea (V 3) (V 7) (V 8)))*(-(sarea (V 4) (V 6) (V 7))) := by
    simp [sarea]; ring
  have hr1060 : (-(sarea (V 0) (V 1) (V 8)))*(sarea (V 2) (V 8) (V 9)) = (sarea (V 0) (V 2) (V 8))*(-(sarea (V 1) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 2) (V 1) (V 8))) := by
    simp [sarea]; ring
  have hr1075 : (-(sarea (V 0) (V 1) (V 8)))*(sarea (V 3) (V 8) (V 9)) = (sarea (V 0) (V 3) (V 8))*(-(sarea (V 1) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 3) (V 1) (V 8))) := by
    simp [sarea]; ring
  have hr1085 : (-(sarea (V 0) (V 1) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) = (-(sarea (V 0) (V 4) (V 8)))*(-(sarea (V 1) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(sarea (V 4) (V 1) (V 8)) := by
    simp [sarea]; ring
  have hr1091 : (-(sarea (V 0) (V 1) (V 8)))*(-(sarea (V 5) (V 8) (V 9))) = (-(sarea (V 0) (V 5) (V 8)))*(-(sarea (V 1) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(sarea (V 5) (V 1) (V 8)) := by
    simp [sarea]; ring
  have hr1097 : (-(sarea (V 0) (V 1) (V 8)))*(-(sarea (V 7) (V 8) (V 9))) = (-(sarea (V 0) (V 7) (V 8)))*(-(sarea (V 1) (V 8) (V 9))) + (sarea (V 0) (V 8) (V 9))*(-(sarea (V 1) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr1113 : (-(sarea (V 2) (V 7) (V 8)))*(sarea (V 3) (V 8) (V 9)) = (sarea (V 2) (V 3) (V 8))*(-(sarea (V 7) (V 8) (V 9))) + (sarea (V 2) (V 8) (V 9))*(-(sarea (V 3) (V 7) (V 8))) := by
    simp [sarea]; ring
  have hr1137 : (-(sarea (V 3) (V 5) (V 8)))*(-(sarea (V 4) (V 8) (V 9))) = (-(sarea (V 3) (V 4) (V 8)))*(-(sarea (V 5) (V 8) (V 9))) + (sarea (V 3) (V 8) (V 9))*(sarea (V 4) (V 5) (V 8)) := by
    simp [sarea]; ring
  have hr1301 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(sarea (V 2) (V 3) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr1331 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(-(sarea (V 0) (V 1) (V 6))) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(-(sarea (V 2) (V 1) (V 6))) = 0 := by
    simp [sarea]; ring
  have hr1335 : (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(-(sarea (V 0) (V 1) (V 8))) + -1*(sarea (V 0) (V 2) (V 8)) + 1*(-(sarea (V 2) (V 1) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1340 : (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(-(sarea (V 0) (V 6) (V 7))) + 1*(sarea (V 0) (V 2) (V 7)) + -1*(-(sarea (V 2) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1346 : (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 0) (V 7) (V 8))) + 1*(sarea (V 0) (V 2) (V 8)) + -1*(-(sarea (V 2) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1363 : (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 0) (V 3) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) = 0 := by
    simp [sarea]; ring
  have hr1370 : (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 5)) + 1*(-(sarea (V 0) (V 5) (V 8))) + 1*(sarea (V 0) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 5) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1407 : (0 : ℝ) + 1*(sarea (V 0) (V 4) (V 1)) + -1*(-(sarea (V 0) (V 1) (V 8))) + 1*(-(sarea (V 0) (V 4) (V 8))) + -1*(sarea (V 4) (V 1) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1424 : (0 : ℝ) + -1*(sarea (V 0) (V 5) (V 1)) + 1*(-(sarea (V 0) (V 1) (V 6))) + -1*(-(sarea (V 0) (V 5) (V 6))) + 1*(sarea (V 5) (V 1) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr1446 : (0 : ℝ) + 1*(-(sarea (V 0) (V 1) (V 6))) + 1*(-(sarea (V 0) (V 6) (V 8))) + -1*(-(sarea (V 0) (V 1) (V 8))) + -1*(-(sarea (V 1) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1469 : (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 4) (V 7)) + -1*(sarea (V 2) (V 3) (V 7)) + -1*(sarea (V 3) (V 4) (V 7)) = 0 := by
    simp [sarea]; ring
  have hr1472 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(-(sarea (V 2) (V 4) (V 8))) + 1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 4) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1490 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 1)) + 1*(-(sarea (V 2) (V 1) (V 8))) + 1*(sarea (V 2) (V 3) (V 8)) + -1*(-(sarea (V 3) (V 1) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1493 : (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(-(sarea (V 2) (V 6) (V 7))) + -1*(sarea (V 2) (V 3) (V 7)) + 1*(-(sarea (V 3) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1504 : (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 8)) + -1*(sarea (V 2) (V 8) (V 9)) + 1*(sarea (V 2) (V 3) (V 9)) + 1*(sarea (V 3) (V 8) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1523 : (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 6)) + -1*(-(sarea (V 2) (V 6) (V 7))) + -1*(sarea (V 2) (V 4) (V 7)) + 1*(-(sarea (V 4) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1593 : (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 6)) + -1*(-(sarea (V 3) (V 6) (V 7))) + -1*(sarea (V 3) (V 4) (V 7)) + 1*(-(sarea (V 4) (V 6) (V 7))) = 0 := by
    simp [sarea]; ring
  have hr1601 : (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 7)) + -1*(-(sarea (V 3) (V 7) (V 9))) + 1*(-(sarea (V 3) (V 4) (V 9))) + -1*(sarea (V 4) (V 7) (V 9)) = 0 := by
    simp [sarea]; ring
  have hr1606 : (0 : ℝ) + -1*(sarea (V 3) (V 5) (V 1)) + 1*(-(sarea (V 3) (V 1) (V 6))) + -1*(-(sarea (V 3) (V 5) (V 6))) + 1*(sarea (V 5) (V 1) (V 6)) = 0 := by
    simp [sarea]; ring
  have hr1610 : (0 : ℝ) + -1*(sarea (V 3) (V 5) (V 1)) + 1*(-(sarea (V 3) (V 1) (V 8))) + -1*(-(sarea (V 3) (V 5) (V 8))) + 1*(sarea (V 5) (V 1) (V 8)) = 0 := by
    simp [sarea]; ring
  have hr1616 : (0 : ℝ) + 1*(-(sarea (V 3) (V 5) (V 6))) + 1*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 3) (V 5) (V 8))) + -1*(-(sarea (V 5) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1637 : (0 : ℝ) + -1*(-(sarea (V 3) (V 6) (V 7))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 3) (V 6) (V 8))) + 1*(-(sarea (V 6) (V 7) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1684 : (0 : ℝ) + -1*(sarea (V 4) (V 7) (V 8)) + 1*(-(sarea (V 4) (V 8) (V 9))) + 1*(sarea (V 4) (V 7) (V 9)) + -1*(-(sarea (V 7) (V 8) (V 9))) = 0 := by
    simp [sarea]; ring
  have hr1687 : (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 6)) + -1*(-(sarea (V 5) (V 6) (V 8))) + -1*(sarea (V 5) (V 1) (V 8)) + 1*(-(sarea (V 1) (V 6) (V 8))) = 0 := by
    simp [sarea]; ring
  have hr1973 : 0 ≤ (0 : ℝ) + 11*(-(sarea (V 3) (V 7) (V 9))) + -3*(sarea (V 3) (V 4) (V 7)) + -3*(-(sarea (V 3) (V 7) (V 8))) := by
    have hb := (p.barycentric_line (V 3) (V 7)).2
    change 11*sarea (V 3) (V 7) (V 9) ≤ max (3*sarea (V 3) (V 7) (V 3)) (5*sarea (V 3) (V 7) (V 3)) + max (3*sarea (V 3) (V 7) (V 4)) (5*sarea (V 3) (V 7) (V 4)) + max (3*sarea (V 3) (V 7) (V 8)) (5*sarea (V 3) (V 7) (V 8)) at hb
    have hcE : 5*Bracket.eval W (3,7,4) ≤ 3*Bracket.eval W (3,7,4) := by
      have hd : Bracket.eval W (3,7,4) < 0 := (show OrientHolds false (Bracket.eval W (3,7,4)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 3) (V 7) (V 4) ≤ 3*sarea (V 3) (V 7) (V 4) at hcE
    have hcR : 5*Bracket.eval W (3,7,8) ≤ 3*Bracket.eval W (3,7,8) := by
      have hd : Bracket.eval W (3,7,8) < 0 := (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      linarith only [hd]
    change 5*sarea (V 3) (V 7) (V 8) ≤ 3*sarea (V 3) (V 7) (V 8) at hcR
    simp only [sarea_self₁₃, mul_zero, max_self, max_eq_left hcE, max_eq_left hcR] at hb
    norm_num [sarea] at hb ⊢
    nlinarith only [hb]
  have hc2 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 4) (V 1)) + -1*(sarea (V 0) (V 4) (V 6)) + -1*(-(sarea (V 0) (V 1) (V 6))) + -1*(sarea (V 4) (V 1) (V 6)) := by
    linear_combination (-1) * hr1
  have hc40 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 9))) + -1*(sarea (V 3) (V 8) (V 9)) + -1*(-(sarea (V 4) (V 8) (V 9))) := by
    linear_combination (-1) * hr20
  have hc52 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 7) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 9))) + -1*(sarea (V 3) (V 8) (V 9)) + -1*(-(sarea (V 7) (V 8) (V 9))) := by
    linear_combination (-1) * hr26
  have hc54 : 0 ≤ (0 : ℝ) + -1*(sarea (V 4) (V 5) (V 6)) + 1*(sarea (V 4) (V 5) (V 8)) + -1*(sarea (V 4) (V 6) (V 8)) + -1*(-(sarea (V 5) (V 6) (V 8))) := by
    linear_combination (-1) * hr27
  have hc58 : 0 ≤ (0 : ℝ) + -1*(sarea (V 4) (V 1) (V 6)) + 1*(sarea (V 4) (V 1) (V 8)) + -1*(sarea (V 4) (V 6) (V 8)) + -1*(-(sarea (V 1) (V 6) (V 8))) := by
    linear_combination (-1) * hr29
  have hc66 : 0 ≤ (0 : ℝ) + -1*(sarea (V 1) (V 6) (V 7)) + -1*(-(sarea (V 1) (V 6) (V 8))) + 1*(-(sarea (V 1) (V 7) (V 8))) + -1*(-(sarea (V 6) (V 7) (V 8))) := by
    linear_combination (-1) * hr33
  have hc76 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 3)) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(sarea (V 0) (V 3) (V 6)) + -1*(sarea (V 2) (V 3) (V 6)) := by
    linear_combination -hr1301
  have hc106 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(sarea (V 0) (V 2) (V 6)) + -1*(-(sarea (V 0) (V 1) (V 6))) + 1*(-(sarea (V 2) (V 1) (V 6))) := by
    linear_combination -hr1331
  have hc110 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 2) (V 1)) + -1*(sarea (V 0) (V 2) (V 8)) + -1*(-(sarea (V 0) (V 1) (V 8))) + 1*(-(sarea (V 2) (V 1) (V 8))) := by
    linear_combination -hr1335
  have hc115 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 6)) + 1*(sarea (V 0) (V 2) (V 7)) + 1*(-(sarea (V 0) (V 6) (V 7))) + -1*(-(sarea (V 2) (V 6) (V 7))) := by
    linear_combination -hr1340
  have hc121 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 2) (V 7)) + 1*(sarea (V 0) (V 2) (V 8)) + 1*(-(sarea (V 0) (V 7) (V 8))) + -1*(-(sarea (V 2) (V 7) (V 8))) := by
    linear_combination -hr1346
  have hc138 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 3) (V 5)) + -1*(sarea (V 0) (V 3) (V 1)) + 1*(sarea (V 0) (V 5) (V 1)) + -1*(sarea (V 3) (V 5) (V 1)) := by
    linear_combination -hr1363
  have hc145 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 3) (V 5)) + 1*(sarea (V 0) (V 3) (V 8)) + 1*(-(sarea (V 0) (V 5) (V 8))) + -1*(-(sarea (V 3) (V 5) (V 8))) := by
    linear_combination -hr1370
  have hc178 : 0 ≤ (0 : ℝ) + 1*(sarea (V 0) (V 4) (V 1)) + 1*(-(sarea (V 0) (V 4) (V 8))) + -1*(-(sarea (V 0) (V 1) (V 8))) + -1*(sarea (V 4) (V 1) (V 8)) := by
    linear_combination -hr1407
  have hc193 : 0 ≤ (0 : ℝ) + -1*(sarea (V 0) (V 5) (V 1)) + -1*(-(sarea (V 0) (V 5) (V 6))) + 1*(-(sarea (V 0) (V 1) (V 6))) + 1*(sarea (V 5) (V 1) (V 6)) := by
    linear_combination -hr1424
  have hc209 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 0) (V 1) (V 6))) + -1*(-(sarea (V 0) (V 1) (V 8))) + 1*(-(sarea (V 0) (V 6) (V 8))) + -1*(-(sarea (V 1) (V 6) (V 8))) := by
    linear_combination -hr1446
  have hc226 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 4)) + -1*(sarea (V 2) (V 3) (V 7)) + 1*(sarea (V 2) (V 4) (V 7)) + -1*(sarea (V 3) (V 4) (V 7)) := by
    linear_combination -hr1469
  have hc229 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 4)) + 1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 2) (V 4) (V 8))) + -1*(-(sarea (V 3) (V 4) (V 8))) := by
    linear_combination -hr1472
  have hc247 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 1)) + 1*(sarea (V 2) (V 3) (V 8)) + 1*(-(sarea (V 2) (V 1) (V 8))) + -1*(-(sarea (V 3) (V 1) (V 8))) := by
    linear_combination -hr1490
  have hc250 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 3) (V 6)) + -1*(sarea (V 2) (V 3) (V 7)) + -1*(-(sarea (V 2) (V 6) (V 7))) + 1*(-(sarea (V 3) (V 6) (V 7))) := by
    linear_combination -hr1493
  have hc261 : 0 ≤ (0 : ℝ) + -1*(sarea (V 2) (V 3) (V 8)) + 1*(sarea (V 2) (V 3) (V 9)) + -1*(sarea (V 2) (V 8) (V 9)) + 1*(sarea (V 3) (V 8) (V 9)) := by
    linear_combination -hr1504
  have hc276 : 0 ≤ (0 : ℝ) + 1*(sarea (V 2) (V 4) (V 6)) + -1*(sarea (V 2) (V 4) (V 7)) + -1*(-(sarea (V 2) (V 6) (V 7))) + 1*(-(sarea (V 4) (V 6) (V 7))) := by
    linear_combination -hr1523
  have hc328 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 6)) + -1*(sarea (V 3) (V 4) (V 7)) + -1*(-(sarea (V 3) (V 6) (V 7))) + 1*(-(sarea (V 4) (V 6) (V 7))) := by
    linear_combination -hr1593
  have hc336 : 0 ≤ (0 : ℝ) + 1*(sarea (V 3) (V 4) (V 7)) + 1*(-(sarea (V 3) (V 4) (V 9))) + -1*(-(sarea (V 3) (V 7) (V 9))) + -1*(sarea (V 4) (V 7) (V 9)) := by
    linear_combination -hr1601
  have hc339 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 5) (V 1)) + -1*(-(sarea (V 3) (V 5) (V 6))) + 1*(-(sarea (V 3) (V 1) (V 6))) + 1*(sarea (V 5) (V 1) (V 6)) := by
    linear_combination -hr1606
  have hc343 : 0 ≤ (0 : ℝ) + -1*(sarea (V 3) (V 5) (V 1)) + -1*(-(sarea (V 3) (V 5) (V 8))) + 1*(-(sarea (V 3) (V 1) (V 8))) + 1*(sarea (V 5) (V 1) (V 8)) := by
    linear_combination -hr1610
  have hc347 : 0 ≤ (0 : ℝ) + 1*(-(sarea (V 3) (V 5) (V 6))) + -1*(-(sarea (V 3) (V 5) (V 8))) + 1*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 5) (V 6) (V 8))) := by
    linear_combination -hr1616
  have hc362 : 0 ≤ (0 : ℝ) + -1*(-(sarea (V 3) (V 6) (V 7))) + 1*(-(sarea (V 3) (V 6) (V 8))) + -1*(-(sarea (V 3) (V 7) (V 8))) + 1*(-(sarea (V 6) (V 7) (V 8))) := by
    linear_combination -hr1637
  have hc397 : 0 ≤ (0 : ℝ) + -1*(sarea (V 4) (V 7) (V 8)) + 1*(sarea (V 4) (V 7) (V 9)) + 1*(-(sarea (V 4) (V 8) (V 9))) + -1*(-(sarea (V 7) (V 8) (V 9))) := by
    linear_combination -hr1684
  have hc400 : 0 ≤ (0 : ℝ) + 1*(sarea (V 5) (V 1) (V 6)) + -1*(sarea (V 5) (V 1) (V 8)) + -1*(-(sarea (V 5) (V 6) (V 8))) + 1*(-(sarea (V 1) (V 6) (V 8))) := by
    linear_combination -hr1687
  have hc653 : 0 ≤ (0 : ℝ) + -3*(sarea (V 3) (V 4) (V 7)) + -3*(-(sarea (V 3) (V 7) (V 8))) + 11*(-(sarea (V 3) (V 7) (V 9))) := by
    linear_combination hr1973
  have hc700 : 0 ≤ ((-856374585189/500000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 3) (V 1)) + (195208328873/500000000000)*(sarea (V 0) (V 3) (V 8)) + (93/1000)*(sarea (V 2) (V 3) (V 1)) + (-93/1000)*(sarea (V 2) (V 3) (V 8)) + (-93/1000)*(-(sarea (V 3) (V 1) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 3) (V 8))-(93/1000))*((195208328873/500000000000)-(sarea (V 2) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ACR) (sub_nonneg.mpr hhi_BCH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 3) (V 1) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_CHR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 3) (V 1))-(93/1000))*((sarea (V 2) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACH) (sub_nonneg.mpr hlo_BCR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr300
  have hc703 : 0 ≤ ((-171271595859/100000000000000) : ℝ) + (-279/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (39041630063/100000000000)*(sarea (V 0) (V 2) (V 8)) + (93/1000)*(sarea (V 0) (V 3) (V 1)) + (-93/1000)*(sarea (V 0) (V 3) (V 8)) + (-93/1000)*(-(sarea (V 0) (V 1) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 8))-(93/1000))*((39041630063/100000000000)-(sarea (V 0) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABR) (sub_nonneg.mpr hhi_ACH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 0) (V 1) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_AHR)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 0) (V 3) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_ACR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr48
  have hc731 : 0 ≤ ((-40393631997/125000000000000) : ℝ) + (93/1000)*(-(sarea (V 0) (V 5) (V 6))) + (-93/1000)*(-(sarea (V 0) (V 1) (V 6))) + (-93/1000)*(-(sarea (V 0) (V 6) (V 8))) + (-279/1000)*(sarea (V 5) (V 1) (V 6)) + (-93/1000)*(-(sarea (V 5) (V 6) (V 8))) + (46934340129/125000000000)*(-(sarea (V 1) (V 6) (V 8))) := by
    have hp0 : 0 ≤ ((46934340129/125000000000)-(-(sarea (V 0) (V 5) (V 6))))*((-(sarea (V 1) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AFP) (sub_nonneg.mpr hlo_HPR)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 1) (V 6)))-(93/1000))*((-(sarea (V 5) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AHP) (sub_nonneg.mpr hlo_FPR)
    have hp2 : 0 ≤ ((-(sarea (V 0) (V 6) (V 8)))-(279/1000))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_APR) (sub_nonneg.mpr hlo_FHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr838
  have hc765 : 0 ≤ ((217630162389/125000000000000) : ℝ) + (-93/1000)*(sarea (V 2) (V 4) (V 6)) + (44159890727/125000000000)*(sarea (V 2) (V 4) (V 7)) + (-93/1000)*(-(sarea (V 2) (V 4) (V 8))) + (-279/1000)*(-(sarea (V 4) (V 6) (V 7))) + (93/1000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 4) (V 7))-(93/1000))*((44159890727/125000000000)-(sarea (V 4) (V 6) (V 8))) := mul_nonneg (sub_nonneg.mpr hlo_BEQ) (sub_nonneg.mpr hhi_EPR)
    have hp1 : 0 ≤ ((sarea (V 2) (V 4) (V 6))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BEP) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 4) (V 8)))-(279/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BER) (sub_nonneg.mpr hlo_EPQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr500
  have hc766 : 0 ≤ ((157452007899/125000000000000) : ℝ) + (44806967657/125000000000)*(sarea (V 2) (V 4) (V 7)) + (-93/1000)*(-(sarea (V 2) (V 6) (V 7))) + (-93/1000)*(-(sarea (V 2) (V 7) (V 8))) + (-279/1000)*(-(sarea (V 4) (V 6) (V 7))) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (93/1000)*(-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 4) (V 7))-(93/1000))*((44806967657/125000000000)-(-(sarea (V 6) (V 7) (V 8)))) := mul_nonneg (sub_nonneg.mpr hlo_BEQ) (sub_nonneg.mpr hhi_PQR)
    have hp1 : 0 ≤ ((-(sarea (V 2) (V 6) (V 7)))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BPQ) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 2) (V 7) (V 8)))-(279/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BQR) (sub_nonneg.mpr hlo_EPQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr995
  have hc776 : 0 ≤ ((-2158437/200000000) : ℝ) + (93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-93/1000)*(-(sarea (V 0) (V 7) (V 8))) + (-279/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 1) (V 7) (V 8))) + (-279/1000)*(-(sarea (V 1) (V 8) (V 9))) + (134809/200000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134809/200000)-(-(sarea (V 0) (V 1) (V 8))))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHR) (sub_nonneg.mpr hlo_QRS)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 7) (V 8)))-(279/1000))*((-(sarea (V 1) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AQR) (sub_nonneg.mpr hlo_HRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((-(sarea (V 1) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_HQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1097
  have hc786 : 0 ≤ ((-2158437/200000000) : ℝ) + (-93/1000)*(-(sarea (V 0) (V 4) (V 8))) + (93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-279/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(sarea (V 4) (V 1) (V 8)) + (134809/200000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 1) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134809/200000)-(-(sarea (V 0) (V 1) (V 8))))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHR) (sub_nonneg.mpr hlo_ERS)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 4) (V 8)))-(279/1000))*((-(sarea (V 1) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AER) (sub_nonneg.mpr hlo_HRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((sarea (V 4) (V 1) (V 8))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_EHR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1085
  have hc868 : 0 ≤ ((-9505374585189/500000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (195208328873/500000000000)*(sarea (V 0) (V 2) (V 6)) + (93/1000)*(sarea (V 2) (V 3) (V 1)) + (-93/1000)*(sarea (V 2) (V 3) (V 6)) + (-93/1000)*(-(sarea (V 2) (V 1) (V 6))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 6))-(93/1000))*((195208328873/500000000000)-(sarea (V 2) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABP) (sub_nonneg.mpr hhi_BCH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 2) (V 1) (V 6)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_BHP)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 2) (V 3) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_BCP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr172
  have hc869 : 0 ≤ ((-1901071595859/100000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 3)) + (-93/1000)*(sarea (V 0) (V 2) (V 1)) + (39041630063/100000000000)*(sarea (V 0) (V 2) (V 6)) + (93/1000)*(sarea (V 0) (V 3) (V 1)) + (-93/1000)*(sarea (V 0) (V 3) (V 6)) + (-93/1000)*(-(sarea (V 0) (V 1) (V 6))) := by
    have hp0 : 0 ≤ ((sarea (V 0) (V 2) (V 6))-(93/1000))*((39041630063/100000000000)-(sarea (V 0) (V 3) (V 1))) := mul_nonneg (sub_nonneg.mpr hlo_ABP) (sub_nonneg.mpr hhi_ACH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 3))-(93/1000))*((-(sarea (V 0) (V 1) (V 6)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABC) (sub_nonneg.mpr hlo_AHP)
    have hp2 : 0 ≤ ((sarea (V 0) (V 2) (V 1))-(93/1000))*((sarea (V 0) (V 3) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABH) (sub_nonneg.mpr hlo_ACP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr46
  have hc907 : 0 ≤ ((-91655776233/8000000000000) : ℝ) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (93/1000)*(-(sarea (V 3) (V 5) (V 8))) + (-279/1000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(sarea (V 4) (V 5) (V 8)) + (5449545981/8000000000)*(-(sarea (V 4) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 5) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((5449545981/8000000000)-(-(sarea (V 3) (V 5) (V 8))))*((-(sarea (V 4) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CFR) (sub_nonneg.mpr hlo_ERS)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 4) (V 8)))-(279/1000))*((-(sarea (V 5) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CER) (sub_nonneg.mpr hlo_FRS)
    have hp2 : 0 ≤ ((sarea (V 3) (V 8) (V 9))-(93/1000))*((sarea (V 4) (V 5) (V 8))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CRS) (sub_nonneg.mpr hlo_EFR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1137
  have hc1019 : 0 ≤ ((-45181783869/2000000000000) : ℝ) + (93/1000)*(sarea (V 3) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 3) (V 1) (V 6))) + (-93/1000)*(-(sarea (V 3) (V 6) (V 7))) + (-93/1000)*(sarea (V 4) (V 1) (V 6)) + (-93/1000)*(-(sarea (V 4) (V 6) (V 7))) + (857825633/2000000000)*(sarea (V 1) (V 6) (V 7)) := by
    have hp0 : 0 ≤ ((857825633/2000000000)-(sarea (V 3) (V 4) (V 6)))*((sarea (V 1) (V 6) (V 7))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CEP) (sub_nonneg.mpr hlo_HPQ)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 1) (V 6)))-(93/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CHP) (sub_nonneg.mpr hlo_EPQ)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 6) (V 7)))-(93/1000))*((sarea (V 4) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPQ) (sub_nonneg.mpr hlo_EHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr886
  have hc1046 : 0 ≤ ((-3592758796581/200000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 3) (V 1)) + (-93/1000)*(sarea (V 0) (V 5) (V 1)) + (93/1000)*(-(sarea (V 0) (V 1) (V 6))) + (75831815017/200000000000)*(sarea (V 3) (V 5) (V 1)) + (-93/1000)*(-(sarea (V 3) (V 1) (V 6))) + (-93/1000)*(sarea (V 5) (V 1) (V 6)) := by
    have hp0 : 0 ≤ ((75831815017/200000000000)-(-(sarea (V 0) (V 1) (V 6))))*((sarea (V 3) (V 5) (V 1))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHP) (sub_nonneg.mpr hlo_CFH)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 1))-(93/1000))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACH) (sub_nonneg.mpr hlo_FHP)
    have hp2 : 0 ≤ ((sarea (V 0) (V 5) (V 1))-(93/1000))*((-(sarea (V 3) (V 1) (V 6)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFH) (sub_nonneg.mpr hlo_CHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr691
  have hc1128 : 0 ≤ ((-5618037/200000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 3) (V 8)) + (93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-279/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 3) (V 1) (V 8))) + (134809/200000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 1) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134809/200000)-(-(sarea (V 0) (V 1) (V 8))))*((sarea (V 3) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHR) (sub_nonneg.mpr hlo_CRS)
    have hp1 : 0 ≤ ((sarea (V 0) (V 3) (V 8))-(93/1000))*((-(sarea (V 1) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ACR) (sub_nonneg.mpr hlo_HRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((-(sarea (V 3) (V 1) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_CHR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1075
  have hc1200 : 0 ≤ ((-521975000781/50000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 6)) + (93/1000)*(sarea (V 0) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 0) (V 6) (V 7))) + (-93/1000)*(sarea (V 2) (V 4) (V 6)) + (14912634417/50000000000)*(-(sarea (V 2) (V 6) (V 7))) + (-93/1000)*(-(sarea (V 4) (V 6) (V 7))) := by
    have hp0 : 0 ≤ ((14912634417/50000000000)-(sarea (V 0) (V 4) (V 6)))*((-(sarea (V 2) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AEP) (sub_nonneg.mpr hlo_BPQ)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 6))-(93/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABP) (sub_nonneg.mpr hlo_EPQ)
    have hp2 : 0 ≤ ((-(sarea (V 0) (V 6) (V 7)))-(93/1000))*((sarea (V 2) (V 4) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_APQ) (sub_nonneg.mpr hlo_BEP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr799
  have hc1209 : 0 ≤ ((-5618037/200000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 2) (V 8)) + (93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-279/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 2) (V 1) (V 8))) + (134809/200000)*(sarea (V 2) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 1) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134809/200000)-(-(sarea (V 0) (V 1) (V 8))))*((sarea (V 2) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHR) (sub_nonneg.mpr hlo_BRS)
    have hp1 : 0 ≤ ((sarea (V 0) (V 2) (V 8))-(93/1000))*((-(sarea (V 1) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ABR) (sub_nonneg.mpr hlo_HRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((-(sarea (V 2) (V 1) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_BHR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1060
  have hc1270 : 0 ≤ ((-5618037/200000000) : ℝ) + (-93/1000)*(-(sarea (V 0) (V 5) (V 8))) + (93/1000)*(-(sarea (V 0) (V 1) (V 8))) + (-93/1000)*(sarea (V 0) (V 8) (V 9)) + (-93/1000)*(sarea (V 5) (V 1) (V 8)) + (134809/200000)*(-(sarea (V 5) (V 8) (V 9))) + (-279/1000)*(-(sarea (V 1) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((134809/200000)-(-(sarea (V 0) (V 1) (V 8))))*((-(sarea (V 5) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHR) (sub_nonneg.mpr hlo_FRS)
    have hp1 : 0 ≤ ((-(sarea (V 0) (V 5) (V 8)))-(279/1000))*((-(sarea (V 1) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFR) (sub_nonneg.mpr hlo_HRS)
    have hp2 : 0 ≤ ((sarea (V 0) (V 8) (V 9))-(93/1000))*((sarea (V 5) (V 1) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_ARS) (sub_nonneg.mpr hlo_FHR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1091
  have hc1293 : 0 ≤ ((-3592758796581/200000000000000) : ℝ) + (-93/1000)*(sarea (V 0) (V 4) (V 6)) + (-93/1000)*(-(sarea (V 0) (V 5) (V 6))) + (93/1000)*(-(sarea (V 0) (V 1) (V 6))) + (75831815017/200000000000)*(sarea (V 4) (V 5) (V 6)) + (-93/1000)*(sarea (V 4) (V 1) (V 6)) + (-93/1000)*(sarea (V 5) (V 1) (V 6)) := by
    have hp0 : 0 ≤ ((75831815017/200000000000)-(-(sarea (V 0) (V 1) (V 6))))*((sarea (V 4) (V 5) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_AHP) (sub_nonneg.mpr hlo_EFP)
    have hp1 : 0 ≤ ((sarea (V 0) (V 4) (V 6))-(93/1000))*((sarea (V 5) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AEP) (sub_nonneg.mpr hlo_FHP)
    have hp2 : 0 ≤ ((-(sarea (V 0) (V 5) (V 6)))-(93/1000))*((sarea (V 4) (V 1) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_AFP) (sub_nonneg.mpr hlo_EHP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr827
  have hc1301 : 0 ≤ ((2837558242629/500000000000000) : ℝ) + (-93/1000)*(sarea (V 3) (V 4) (V 6)) + (93/1000)*(sarea (V 3) (V 4) (V 7)) + (-93/1000)*(-(sarea (V 3) (V 4) (V 8))) + (-279/1000)*(-(sarea (V 4) (V 6) (V 7))) + (155488621047/500000000000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) := by
    have hp0 : 0 ≤ ((155488621047/500000000000)-(sarea (V 3) (V 4) (V 7)))*((sarea (V 4) (V 6) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CEQ) (sub_nonneg.mpr hlo_EPR)
    have hp1 : 0 ≤ ((sarea (V 3) (V 4) (V 6))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CEP) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 4) (V 8)))-(279/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CER) (sub_nonneg.mpr hlo_EPQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr520
  have hc1302 : 0 ≤ ((2837558242629/500000000000000) : ℝ) + (93/1000)*(sarea (V 3) (V 4) (V 7)) + (-93/1000)*(-(sarea (V 3) (V 6) (V 7))) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (-279/1000)*(-(sarea (V 4) (V 6) (V 7))) + (-93/1000)*(sarea (V 4) (V 7) (V 8)) + (155488621047/500000000000)*(-(sarea (V 6) (V 7) (V 8))) := by
    have hp0 : 0 ≤ ((155488621047/500000000000)-(sarea (V 3) (V 4) (V 7)))*((-(sarea (V 6) (V 7) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CEQ) (sub_nonneg.mpr hlo_PQR)
    have hp1 : 0 ≤ ((-(sarea (V 3) (V 6) (V 7)))-(93/1000))*((sarea (V 4) (V 7) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPQ) (sub_nonneg.mpr hlo_EQR)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 7) (V 8)))-(279/1000))*((-(sarea (V 4) (V 6) (V 7)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CQR) (sub_nonneg.mpr hlo_EPQ)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1015
  have hc1318 : 0 ≤ ((71740156569/100000000000000) : ℝ) + (-93/1000)*(sarea (V 3) (V 4) (V 6)) + (93/1000)*(-(sarea (V 3) (V 5) (V 6))) + (-93/1000)*(-(sarea (V 3) (V 6) (V 8))) + (-279/1000)*(sarea (V 4) (V 5) (V 6)) + (36428600467/100000000000)*(sarea (V 4) (V 6) (V 8)) + (-93/1000)*(-(sarea (V 5) (V 6) (V 8))) := by
    have hp0 : 0 ≤ ((36428600467/100000000000)-(-(sarea (V 3) (V 5) (V 6))))*((sarea (V 4) (V 6) (V 8))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_CFP) (sub_nonneg.mpr hlo_EPR)
    have hp1 : 0 ≤ ((sarea (V 3) (V 4) (V 6))-(93/1000))*((-(sarea (V 5) (V 6) (V 8)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CEP) (sub_nonneg.mpr hlo_FPR)
    have hp2 : 0 ≤ ((-(sarea (V 3) (V 6) (V 8)))-(279/1000))*((sarea (V 4) (V 5) (V 6))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_CPR) (sub_nonneg.mpr hlo_EFP)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr884
  have hc1372 : 0 ≤ ((-5725577474019/125000000000000) : ℝ) + (93/1000)*(sarea (V 2) (V 3) (V 7)) + (41285099183/125000000000)*(sarea (V 2) (V 3) (V 8)) + (-279/1000)*(sarea (V 2) (V 3) (V 9)) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (93/1000)*(-(sarea (V 3) (V 7) (V 9))) + (220621/500000)*(sarea (V 3) (V 8) (V 9)) := by
    have hp0 : 0 ≤ ((sarea (V 2) (V 3) (V 9))-(93/1000))*((-(sarea (V 3) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCS) (sub_nonneg.mpr hlo_CQR)
    have hp1 : 0 ≤ ((220621/500000)-(sarea (V 2) (V 3) (V 7)))*((sarea (V 3) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BCQ) (sub_nonneg.mpr hlo_CRS)
    have hp2 : 0 ≤ ((sarea (V 2) (V 3) (V 8))-(93/1000))*((41285099183/125000000000)-(-(sarea (V 3) (V 7) (V 9)))) := mul_nonneg (sub_nonneg.mpr hlo_BCR) (sub_nonneg.mpr hhi_CQS)
    linear_combination hp0 + hp1 + hp2 + (1)*hr377
  have hc1379 : 0 ≤ ((-1046766234351/31250000000000) : ℝ) + (-93/1000)*(sarea (V 2) (V 3) (V 8)) + (93/1000)*(-(sarea (V 2) (V 7) (V 8))) + (-279/1000)*(sarea (V 2) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 3) (V 7) (V 8))) + (22880550907/31250000000)*(sarea (V 3) (V 8) (V 9)) + (-93/1000)*(-(sarea (V 7) (V 8) (V 9))) := by
    have hp0 : 0 ≤ ((22880550907/31250000000)-(-(sarea (V 2) (V 7) (V 8))))*((sarea (V 3) (V 8) (V 9))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hhi_BQR) (sub_nonneg.mpr hlo_CRS)
    have hp1 : 0 ≤ ((sarea (V 2) (V 3) (V 8))-(93/1000))*((-(sarea (V 7) (V 8) (V 9)))-(93/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BCR) (sub_nonneg.mpr hlo_QRS)
    have hp2 : 0 ≤ ((sarea (V 2) (V 8) (V 9))-(93/1000))*((-(sarea (V 3) (V 7) (V 8)))-(279/1000)) := mul_nonneg (sub_nonneg.mpr hlo_BRS) (sub_nonneg.mpr hlo_CQR)
    linear_combination hp0 + hp1 + hp2 + (-1)*hr1113
  have hsum : 0 ≤ ((-163724792284426629/1000000000000000) : ℝ) + 73*(sarea (V 0) (V 4) (V 1)) + (73/200)*(sarea (V 0) (V 4) (V 6)) + (119/500)*(-(sarea (V 0) (V 1) (V 6))) + (-1409/8)*(sarea (V 4) (V 1) (V 6)) + (4393/5)*(-(sarea (V 3) (V 4) (V 8))) + -857*(-(sarea (V 3) (V 4) (V 9))) + (2128153683/7812500000)*(sarea (V 3) (V 8) (V 9)) + (-787068839/8000000000)*(-(sarea (V 4) (V 8) (V 9))) + (14/125)*(-(sarea (V 3) (V 7) (V 8))) + -3*(-(sarea (V 3) (V 7) (V 9))) + (26439/50000)*(-(sarea (V 7) (V 8) (V 9))) + (-78624236891/200000000000)*(sarea (V 4) (V 5) (V 6)) + (367/1000)*(sarea (V 4) (V 5) (V 8)) + (-294731294127/500000000000)*(sarea (V 4) (V 6) (V 8)) + (-84443/500)*(-(sarea (V 5) (V 6) (V 8))) + (87/500)*(sarea (V 4) (V 1) (V 8)) + (-62874586847/62500000000)*(-(sarea (V 1) (V 6) (V 8))) + (-260451579/500000000)*(sarea (V 1) (V 6) (V 7)) + (97/250)*(-(sarea (V 1) (V 7) (V 8))) + (-5302410577/50000000000)*(-(sarea (V 6) (V 7) (V 8))) + (-46951/1000)*(sarea (V 0) (V 2) (V 3)) + (-234963629937/500000000000)*(sarea (V 0) (V 2) (V 6)) + (2747/250)*(sarea (V 0) (V 3) (V 6)) + (20977/1000)*(sarea (V 2) (V 3) (V 6)) + (81/50)*(sarea (V 0) (V 2) (V 1)) + (-23/1000)*(-(sarea (V 2) (V 1) (V 6))) + (333792079/20000000000)*(sarea (V 0) (V 2) (V 8)) + (64387/1000)*(-(sarea (V 0) (V 1) (V 8))) + (299/500)*(-(sarea (V 2) (V 1) (V 8))) + (-4363/500)*(-(sarea (V 0) (V 6) (V 7))) + (-16809942953/25000000000)*(-(sarea (V 2) (V 6) (V 7))) + (97/250)*(-(sarea (V 0) (V 7) (V 8))) + (-97/250)*(-(sarea (V 2) (V 7) (V 8))) + (39/1000)*(sarea (V 0) (V 3) (V 1)) + (309/1000)*(sarea (V 0) (V 5) (V 1)) + (163730909879/200000000000)*(sarea (V 3) (V 5) (V 1)) + (14124826047/500000000000)*(sarea (V 0) (V 3) (V 8)) + (-39/1000)*(-(sarea (V 0) (V 5) (V 8))) + (633/1000)*(-(sarea (V 3) (V 5) (V 8))) + (87/500)*(-(sarea (V 0) (V 4) (V 8))) + (441/1000)*(-(sarea (V 0) (V 5) (V 6))) + (-81729/500)*(sarea (V 5) (V 1) (V 6)) + (99/500)*(-(sarea (V 0) (V 6) (V 8))) + (-9009033981/25000000000)*(sarea (V 2) (V 4) (V 7)) + (1137/1000)*(sarea (V 3) (V 4) (V 7)) + (16974183/125000000)*(sarea (V 2) (V 3) (V 8)) + (-159/1000)*(-(sarea (V 2) (V 4) (V 8))) + (-7/20)*(sarea (V 2) (V 3) (V 1)) + (-12/25)*(-(sarea (V 3) (V 1) (V 8))) + (-67/500)*(-(sarea (V 3) (V 6) (V 7))) + (-28587/100000)*(sarea (V 2) (V 8) (V 9)) + (23/200)*(sarea (V 2) (V 4) (V 6)) + (-7762/125)*(-(sarea (V 4) (V 6) (V 7))) + (-87/1000)*(sarea (V 3) (V 4) (V 6)) + (21/250)*(-(sarea (V 3) (V 5) (V 6))) + (-91/200)*(-(sarea (V 3) (V 1) (V 6))) + (-39/1000)*(sarea (V 5) (V 1) (V 8)) + (-21/250)*(-(sarea (V 3) (V 6) (V 8))) + (-70101/500)*(sarea (V 4) (V 7) (V 8)) + (-322059/500)*(sarea (V 0) (V 8) (V 9)) + (-255843/500)*(-(sarea (V 1) (V 8) (V 9))) + (-36493/200000)*(-(sarea (V 5) (V 8) (V 9))) := by
    linear_combination 28*hc2 + 968*hc40 + 282*hc52 + 73*hc54 + 90*hc58 +
      64*hc66 + 56*hc76 + 1*hc106 + 62*hc110 + 64*hc115 +
      64*hc121 + 30*hc138 + 30*hc145 + 45*hc178 + 3*hc193 +
      48*hc209 + 15*hc226 + 15*hc229 + 5*hc247 + 78*hc250 +
      279*hc261 + 88*hc276 + 24*hc328 + 111*hc336 + 40*hc339 +
      38*hc343 + 4*hc347 + 32*hc362 + 111*hc397 + 8*hc400 +
      27*hc653 + 39*hc700 + 165*hc703 + 514*hc731 + 163*hc765 +
      42*hc766 + 684*hc776 + 482*hc786 + 11*hc868 + 484*hc869 +
      781*hc907 + 148*hc1019 + 287*hc1046 + 321*hc1128 + 782*hc1200 +
      714*hc1209 + 323*hc1270 + 477*hc1293 + 19*hc1301 + 90*hc1302 +
      388*hc1318 + 1000*hc1372 + 726*hc1379
  have hcap : ((-163724792284426629/1000000000000000) : ℝ) + 73*(sarea (V 0) (V 4) (V 1)) + (73/200)*(sarea (V 0) (V 4) (V 6)) + (119/500)*(-(sarea (V 0) (V 1) (V 6))) + (-1409/8)*(sarea (V 4) (V 1) (V 6)) + (4393/5)*(-(sarea (V 3) (V 4) (V 8))) + -857*(-(sarea (V 3) (V 4) (V 9))) + (2128153683/7812500000)*(sarea (V 3) (V 8) (V 9)) + (-787068839/8000000000)*(-(sarea (V 4) (V 8) (V 9))) + (14/125)*(-(sarea (V 3) (V 7) (V 8))) + -3*(-(sarea (V 3) (V 7) (V 9))) + (26439/50000)*(-(sarea (V 7) (V 8) (V 9))) + (-78624236891/200000000000)*(sarea (V 4) (V 5) (V 6)) + (367/1000)*(sarea (V 4) (V 5) (V 8)) + (-294731294127/500000000000)*(sarea (V 4) (V 6) (V 8)) + (-84443/500)*(-(sarea (V 5) (V 6) (V 8))) + (87/500)*(sarea (V 4) (V 1) (V 8)) + (-62874586847/62500000000)*(-(sarea (V 1) (V 6) (V 8))) + (-260451579/500000000)*(sarea (V 1) (V 6) (V 7)) + (97/250)*(-(sarea (V 1) (V 7) (V 8))) + (-5302410577/50000000000)*(-(sarea (V 6) (V 7) (V 8))) + (-46951/1000)*(sarea (V 0) (V 2) (V 3)) + (-234963629937/500000000000)*(sarea (V 0) (V 2) (V 6)) + (2747/250)*(sarea (V 0) (V 3) (V 6)) + (20977/1000)*(sarea (V 2) (V 3) (V 6)) + (81/50)*(sarea (V 0) (V 2) (V 1)) + (-23/1000)*(-(sarea (V 2) (V 1) (V 6))) + (333792079/20000000000)*(sarea (V 0) (V 2) (V 8)) + (64387/1000)*(-(sarea (V 0) (V 1) (V 8))) + (299/500)*(-(sarea (V 2) (V 1) (V 8))) + (-4363/500)*(-(sarea (V 0) (V 6) (V 7))) + (-16809942953/25000000000)*(-(sarea (V 2) (V 6) (V 7))) + (97/250)*(-(sarea (V 0) (V 7) (V 8))) + (-97/250)*(-(sarea (V 2) (V 7) (V 8))) + (39/1000)*(sarea (V 0) (V 3) (V 1)) + (309/1000)*(sarea (V 0) (V 5) (V 1)) + (163730909879/200000000000)*(sarea (V 3) (V 5) (V 1)) + (14124826047/500000000000)*(sarea (V 0) (V 3) (V 8)) + (-39/1000)*(-(sarea (V 0) (V 5) (V 8))) + (633/1000)*(-(sarea (V 3) (V 5) (V 8))) + (87/500)*(-(sarea (V 0) (V 4) (V 8))) + (441/1000)*(-(sarea (V 0) (V 5) (V 6))) + (-81729/500)*(sarea (V 5) (V 1) (V 6)) + (99/500)*(-(sarea (V 0) (V 6) (V 8))) + (-9009033981/25000000000)*(sarea (V 2) (V 4) (V 7)) + (1137/1000)*(sarea (V 3) (V 4) (V 7)) + (16974183/125000000)*(sarea (V 2) (V 3) (V 8)) + (-159/1000)*(-(sarea (V 2) (V 4) (V 8))) + (-7/20)*(sarea (V 2) (V 3) (V 1)) + (-12/25)*(-(sarea (V 3) (V 1) (V 8))) + (-67/500)*(-(sarea (V 3) (V 6) (V 7))) + (-28587/100000)*(sarea (V 2) (V 8) (V 9)) + (23/200)*(sarea (V 2) (V 4) (V 6)) + (-7762/125)*(-(sarea (V 4) (V 6) (V 7))) + (-87/1000)*(sarea (V 3) (V 4) (V 6)) + (21/250)*(-(sarea (V 3) (V 5) (V 6))) + (-91/200)*(-(sarea (V 3) (V 1) (V 6))) + (-39/1000)*(sarea (V 5) (V 1) (V 8)) + (-21/250)*(-(sarea (V 3) (V 6) (V 8))) + (-70101/500)*(sarea (V 4) (V 7) (V 8)) + (-322059/500)*(sarea (V 0) (V 8) (V 9)) + (-255843/500)*(-(sarea (V 1) (V 8) (V 9))) + (-36493/200000)*(-(sarea (V 5) (V 8) (V 9))) ≤ (-190142775897150017274303/12500000000000000000000) := by
    linear_combination 73*hhi_AEH + (73/200)*hhi_AEP + (119/500)*hhi_AHP + (1409/8)*hlo_EHP + (4393/5)*hhi_CER +
      857*hlo_CES + (2128153683/7812500000)*hhi_CRS + (787068839/8000000000)*hlo_ERS + (14/125)*hhi_CQR + 3*hlo_CQS +
      (26439/50000)*hhi_QRS + (78624236891/200000000000)*hlo_EFP + (367/1000)*hhi_EFR + (294731294127/500000000000)*hlo_EPR + (84443/500)*hlo_FPR +
      (87/500)*hhi_EHR + (62874586847/62500000000)*hlo_HPR + (260451579/500000000)*hlo_HPQ + (97/250)*hhi_HQR + (5302410577/50000000000)*hlo_PQR +
      (46951/1000)*hlo_ABC + (234963629937/500000000000)*hlo_ABP + (2747/250)*hhi_ACP + (20977/1000)*hhi_BCP + (81/50)*hhi_ABH +
      (23/1000)*hlo_BHP + (333792079/20000000000)*hhi_ABR + (64387/1000)*hhi_AHR + (299/500)*hhi_BHR + (4363/500)*hlo_APQ +
      (16809942953/25000000000)*hlo_BPQ + (97/250)*hhi_AQR + (97/250)*hlo_BQR + (39/1000)*hhi_ACH + (309/1000)*hhi_AFH +
      (163730909879/200000000000)*hhi_CFH + (14124826047/500000000000)*hhi_ACR + (39/1000)*hlo_AFR + (633/1000)*hhi_CFR + (87/500)*hhi_AER +
      (441/1000)*hhi_AFP + (81729/500)*hlo_FHP + (99/500)*hhi_APR + (9009033981/25000000000)*hlo_BEQ + (1137/1000)*hhi_CEQ +
      (16974183/125000000)*hhi_BCR + (159/1000)*hlo_BER + (7/20)*hlo_BCH + (12/25)*hlo_CHR + (67/500)*hlo_CPQ +
      (28587/100000)*hlo_BRS + (23/200)*hhi_BEP + (7762/125)*hlo_EPQ + (87/1000)*hlo_CEP + (21/250)*hhi_CFP +
      (91/200)*hlo_CHP + (39/1000)*hlo_FHR + (21/250)*hlo_CPR + (70101/500)*hlo_EQR + (322059/500)*hlo_ARS +
      (255843/500)*hlo_HRS + (36493/200000)*hlo_FRS
  linarith only [hsum,hcap]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpmm
