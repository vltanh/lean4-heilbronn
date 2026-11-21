module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpp

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((706859220073/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (5,7,8) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  let tb9 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb1
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht1 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb9
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨458, false, (25161187/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (25161187/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((25161187/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (3262110413/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3262110413/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1510758081/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1510758081/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 52, 29], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [8, 53, 26], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [74, 55, 71, 58, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [74, 50, 72, 53, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [57, 48, 55, 51, 11], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [77, 41, 73, 59, 19], ⟨235, true, (20207/200000)⟩⟩, ⟨.polynomial 6, [3, 45, 60, 48, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [4, 46, 61, 49, 17], ⟨138, true, (112739/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (20207/200000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [75, 60, 74, 61, 26], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 8, [75, 59, 73, 61, 27], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [79, 52, 77, 7, 18], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [80, 39, 71, 64, 23], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [62, 34, 0, 42, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [4, 57, 34, 63, 40, 1, 11], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 13, [85, 51, 66, 82, 80, 8, 18], ⟨26, true, (5371/31250)⟩⟩, ⟨.polynomial 14, [9, 5, 52, 65, 70, 45, 17], ⟨256, true, (104339/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (104339/1000000)⟩, ⟨26, true, (5371/31250)⟩, ⟨147, true, (62113/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨146, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 36, 60, 7, 66, 37, 15], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 16, [4, 63, 5, 44, 67, 38, 25], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 17, [3, 84, 70], ⟨24, true, (22367/62500)⟩⟩, ⟨.polynomial 18, [84, 80, 5], ⟨14, true, (155113/500000)⟩⟩, ⟨.polynomial 19, [85, 77, 3], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 20, [16, 67, 42], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 21, [46, 22], ⟨578, true, (169643/1000000)⟩⟩, ⟨.polynomial 22, [16], ⟨123, true, (21567/200000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (21567/200000)⟩, ⟨578, true, (169643/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨14, true, (155113/500000)⟩, ⟨24, true, (22367/62500)⟩, ⟨679, true, (47159/500000)⟩, ⟨479, true, (18589/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [66], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 24, [68], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [44, 78, 92, 11, 42, 38], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [45, 79, 93, 12, 96, 35], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [46, 80, 94, 13, 24, 35], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 81, 95, 14, 18, 5, 32], ⟨136, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [48, 82, 96, 15, 10, 83], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 83, 97, 16, 10, 81], ⟨469, true, (34663/250000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (152803/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [45, 63, 95, 97, 50, 41], ⟨247, false, (118289/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [46, 64, 96, 98, 44, 33], ⟨478, false, (119921/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [46, 20, 95, 99, 106, 27, 10], ⟨237, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 61, 93, 101, 107, 28, 89], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [45, 68, 20, 88, 53, 49], ⟨56, false, (295553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 6, 15, 89, 91, 76, 29], ⟨368, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 24, 33, 89, 86, 68, 60], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [6, 66, 85, 91, 87, 69, 0], ⟨569, true, (15799/125000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (15799/125000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (295553/500000)⟩, ⟨236, true, (5927/62500)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (15799/125000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (295553/500000)⟩, ⟨236, true, (5927/62500)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (119921/200000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (152803/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨24, true, (22367/62500)⟩, ⟨679, true, (47159/500000)⟩, ⟨479, true, (18589/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (20207/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 27, 28, 33, 34, 36, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 99, 100, 102, 103, 105, 106, 108, 109, 110, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [28, 17, 57, 63, 65, 19], ⟨127, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [28, 42, 0, 62, 4, 51, 50], ⟨367, true, (28453/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [12, 41, 61, 1, 67, 9], ⟨147, true, (1003/8000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [13, 42, 62, 2, 65, 21, 9], ⟨479, true, (38577/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [14, 43, 63, 3, 64, 44, 4], ⟨579, true, (126121/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 21, 62, 64, 79, 74, 73], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [32, 52, 56, 60, 82, 21, 81], ⟨26, true, (89867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [33, 53, 57, 61, 11, 70, 68], ⟨267, true, (25897/200000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (25897/200000)⟩, ⟨26, true, (89867/500000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (126121/1000000)⟩, ⟨479, true, (38577/200000)⟩, ⟨147, true, (1003/8000)⟩, ⟨367, true, (28453/250000)⟩, ⟨127, true, (1634/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [33, 5, 56, 61, 33], ⟨347, false, (16453/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 53, 7, 63, 60, 56, 50], ⟨156, true, (158129/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [18, 49, 8, 58, 66, 57, 56], ⟨457, true, (126981/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 50, 9, 59, 66, 18], ⟨147, true, (126191/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 51, 10, 60, 63, 2], ⟨157, true, (51329/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [18, 51, 56, 57, 33, 17, 79], ⟨236, true, (95869/1000000)⟩⟩, ⟨.polynomial 25, [58, 30], ⟨249, true, (86771/125000)⟩⟩, ⟨.polynomial 26, [8, 87, 79], ⟨24, true, (182867/500000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (182867/500000)⟩, ⟨249, true, (86771/125000)⟩, ⟨236, true, (95869/1000000)⟩, ⟨157, true, (51329/500000)⟩, ⟨147, true, (126191/1000000)⟩, ⟨457, true, (126981/1000000)⟩, ⟨156, true, (158129/1000000)⟩, ⟨347, false, (16453/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 27, [87, 86, 5], ⟨45, true, (312981/1000000)⟩⟩, ⟨.polynomial 28, [88, 11, 5], ⟨14, true, (33981/100000)⟩⟩, ⟨.polynomial 29, [12, 85, 57], ⟨16, true, (306619/1000000)⟩⟩, ⟨.polynomial 30, [83, 11, 63], ⟨247, true, (63097/200000)⟩⟩, ⟨.polynomial 31, [48, 77, 16], ⟨247, false, (59061/100000)⟩⟩, ⟨.polynomial 32, [82, 78, 16], ⟨259, true, (312121/1000000)⟩⟩, ⟨.polynomial 33, [70, 20, 61], ⟨136, true, (74953/250000)⟩⟩, ⟨.polynomial 2, [99, 88, 97, 43, 60], ⟨123, true, (108073/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (108073/1000000)⟩, ⟨136, true, (74953/250000)⟩, ⟨259, true, (312121/1000000)⟩, ⟨247, false, (59061/100000)⟩, ⟨247, true, (63097/200000)⟩, ⟨16, true, (306619/1000000)⟩, ⟨14, true, (33981/100000)⟩, ⟨45, true, (312981/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [100, 9, 46, 44, 61], ⟨239, true, (1714/15625)⟩⟩, ⟨.polynomial 3, [9, 44, 99, 10, 54], ⟨29, true, (28553/250000)⟩⟩, ⟨.polynomial 4, [91, 83, 6, 45, 54], ⟨127, true, (54311/500000)⟩⟩, ⟨.polynomial 6, [3, 79, 93, 82, 50], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 6, [4, 80, 94, 83, 59], ⟨138, true, (113021/1000000)⟩⟩, ⟨.polynomial 35, [80, 30, 79, 0, 37], ⟨358, true, (24391/250000)⟩⟩, ⟨.polynomial 7, [12, 94, 102, 95, 67], ⟨146, true, (139339/1000000)⟩⟩, ⟨.polynomial 9, [105, 86, 13, 7, 60], ⟨13, true, (23107/200000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (23107/200000)⟩, ⟨146, true, (139339/1000000)⟩, ⟨358, true, (24391/250000)⟩, ⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨127, true, (54311/500000)⟩, ⟨29, true, (28553/250000)⟩, ⟨239, true, (1714/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨13, true, (23107/200000)⟩, ⟨146, true, (139339/1000000)⟩, ⟨358, true, (24391/250000)⟩, ⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨127, true, (54311/500000)⟩, ⟨29, true, (28553/250000)⟩, ⟨239, true, (1714/15625)⟩, ⟨136, true, (74953/250000)⟩, ⟨259, true, (312121/1000000)⟩, ⟨247, false, (59061/100000)⟩, ⟨247, true, (63097/200000)⟩, ⟨16, true, (306619/1000000)⟩, ⟨45, true, (312981/1000000)⟩, ⟨24, true, (182867/500000)⟩, ⟨249, true, (86771/125000)⟩, ⟨236, true, (95869/1000000)⟩, ⟨157, true, (51329/500000)⟩, ⟨457, true, (126981/1000000)⟩, ⟨267, true, (25897/200000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨479, true, (38577/200000)⟩, ⟨569, true, (15799/125000)⟩, ⟨56, false, (295553/500000)⟩, ⟨478, false, (119921/200000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨235, true, (20207/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 26, 28, 32, 34, 37, 41, 42, 43, 44, 45, 46, 50, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 89, 90, 93, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [75, 31, 70, 67, 42], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 36, [1, 32, 71, 63, 43], ⟨139, true, (25177/250000)⟩⟩, ⟨.polynomial 37, [64, 52, 0, 58, 30], ⟨149, true, (6673/62500)⟩⟩, ⟨.polynomial 38, [53, 75, 0, 74, 57, 23, 32], ⟨79, true, (24343/250000)⟩⟩, ⟨.polynomial 39, [4, 70, 12, 18, 16, 8, 43], ⟨36, true, (87589/500000)⟩⟩, ⟨.polynomial 12, [6, 68, 54, 20, 58, 4, 30], ⟨147, true, (69143/500000)⟩⟩, ⟨.polynomial 13, [20, 64, 72, 80, 79, 38, 42], ⟨26, true, (188557/1000000)⟩⟩, ⟨.polynomial 40, [11, 29, 22, 65, 14, 62, 41], ⟨256, true, (106731/1000000)⟩⟩]
def state9 : List Endpoint := [⟨256, true, (106731/1000000)⟩, ⟨26, true, (188557/1000000)⟩, ⟨147, true, (69143/500000)⟩, ⟨36, true, (87589/500000)⟩, ⟨79, true, (24343/250000)⟩, ⟨149, true, (6673/62500)⟩, ⟨139, true, (25177/250000)⟩, ⟨129, true, (97783/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [5, 27, 7, 61, 23, 57, 47], ⟨679, true, (49901/500000)⟩⟩, ⟨.polynomial 17, [2, 82, 75], ⟨24, true, (374557/1000000)⟩⟩, ⟨.polynomial 18, [82, 30, 4], ⟨14, true, (70381/200000)⟩⟩, ⟨.polynomial 19, [83, 7, 32], ⟨49, true, (383257/1000000)⟩⟩, ⟨.polynomial 20, [17, 31, 61], ⟨126, true, (331107/1000000)⟩⟩, ⟨.polynomial 41, [25, 36], ⟨15, true, (129449/1000000)⟩⟩, ⟨.polynomial 22, [18], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 42, [1], ⟨13, true, (129449/1000000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (129449/1000000)⟩, ⟨123, true, (21621/200000)⟩, ⟨15, true, (129449/1000000)⟩, ⟨126, true, (331107/1000000)⟩, ⟨49, true, (383257/1000000)⟩, ⟨14, true, (70381/200000)⟩, ⟨24, true, (374557/1000000)⟩, ⟨679, true, (49901/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [63, 82, 89, 9, 22, 54], ⟨269, false, (156207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 83, 90, 10, 1, 2, 52], ⟨136, false, (152051/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [65, 84, 91, 11, 7, 85], ⟨146, true, (140969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [66, 85, 92, 12, 7, 34], ⟨469, true, (72609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 81, 93, 15, 6, 79, 76], ⟨156, true, (167829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 39, 92, 93, 91, 18, 71], ⟨179, true, (94911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [64, 16, 42, 94, 98, 26, 7], ⟨237, true, (19457/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [50, 72, 92, 43, 36, 79, 78], ⟨457, true, (131287/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (131287/1000000)⟩, ⟨237, true, (19457/200000)⟩, ⟨179, true, (94911/1000000)⟩, ⟨156, true, (167829/1000000)⟩, ⟨469, true, (72609/500000)⟩, ⟨146, true, (140969/1000000)⟩, ⟨136, false, (152051/250000)⟩, ⟨269, false, (156207/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [64, 79, 16, 90, 70, 67], ⟨56, false, (295517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 6, 12, 91, 93, 85, 28], ⟨368, true, (23781/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 20, 31, 37, 35, 80, 76], ⟨579, true, (127571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [37, 80, 46, 93, 36, 81, 0], ⟨569, true, (132947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [66, 49, 91, 39, 95, 27], ⟨127, true, (3401/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [66, 46, 0, 94, 45, 87, 37], ⟨367, true, (58133/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [56, 79, 49, 1, 45, 27, 10], ⟨479, true, (40093/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [57, 80, 50, 2, 40, 81, 3], ⟨579, true, (132391/1000000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (132391/1000000)⟩, ⟨479, true, (40093/200000)⟩, ⟨367, true, (58133/500000)⟩, ⟨127, true, (3401/31250)⟩, ⟨569, true, (132947/1000000)⟩, ⟨579, true, (127571/1000000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (295517/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨579, true, (132391/1000000)⟩, ⟨479, true, (40093/200000)⟩, ⟨367, true, (58133/500000)⟩, ⟨569, true, (132947/1000000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (295517/500000)⟩, ⟨457, true, (131287/1000000)⟩, ⟨237, true, (19457/200000)⟩, ⟨179, true, (94911/1000000)⟩, ⟨156, true, (167829/1000000)⟩, ⟨146, true, (140969/1000000)⟩, ⟨136, false, (152051/250000)⟩, ⟨269, false, (156207/250000)⟩, ⟨13, true, (129449/1000000)⟩, ⟨24, true, (374557/1000000)⟩, ⟨679, true, (49901/500000)⟩, ⟨147, true, (69143/500000)⟩, ⟨149, true, (6673/62500)⟩, ⟨129, true, (97783/1000000)⟩, ⟨358, true, (24391/250000)⟩, ⟨234, true, (21621/200000)⟩, ⟨29, true, (28553/250000)⟩, ⟨136, true, (74953/250000)⟩, ⟨247, true, (63097/200000)⟩, ⟨16, true, (306619/1000000)⟩, ⟨267, true, (25897/200000)⟩, ⟨478, false, (119921/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 22, 23, 26, 29, 31, 34, 36, 38, 40, 43, 44, 51, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 15, 62, 25, 74, 24, 69], ⟨17, true, (24959/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [36, 55, 58, 61, 8, 24, 65], ⟨267, true, (136623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 12, 24, 62, 77, 16, 76], ⟨26, true, (47327/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 51, 5, 59, 61, 12], ⟨157, true, (13081/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [30, 51, 55, 56, 24, 11, 71], ⟨236, true, (96007/1000000)⟩⟩, ⟨.polynomial 25, [57, 20], ⟨249, true, (174913/250000)⟩⟩, ⟨.polynomial 26, [3, 78, 71], ⟨24, true, (93827/250000)⟩⟩, ⟨.polynomial 27, [78, 77, 13], ⟨45, true, (317287/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (317287/1000000)⟩, ⟨24, true, (93827/250000)⟩, ⟨249, true, (174913/250000)⟩, ⟨236, true, (96007/1000000)⟩, ⟨157, true, (13081/125000)⟩, ⟨26, true, (47327/250000)⟩, ⟨267, true, (136623/1000000)⟩, ⟨17, true, (24959/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [79, 7, 24], ⟨14, true, (356081/1000000)⟩⟩, ⟨.polynomial 29, [8, 77, 57], ⟨16, true, (62159/200000)⟩⟩, ⟨.polynomial 30, [75, 8, 62], ⟨247, true, (322623/1000000)⟩⟩, ⟨.polynomial 31, [48, 73, 12], ⟨247, false, (58303/100000)⟩⟩, ⟨.polynomial 32, [76, 74, 12], ⟨259, true, (318391/1000000)⟩⟩, ⟨.polynomial 33, [69, 15, 61], ⟨136, true, (151133/500000)⟩⟩, ⟨.polynomial 2, [89, 80, 88, 34, 60], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 34, [90, 9, 36, 35, 61], ⟨239, true, (56097/500000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (56097/500000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨136, true, (151133/500000)⟩, ⟨259, true, (318391/1000000)⟩, ⟨247, false, (58303/100000)⟩, ⟨247, true, (322623/1000000)⟩, ⟨16, true, (62159/200000)⟩, ⟨14, true, (356081/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [9, 34, 90, 10, 54], ⟨29, true, (58053/500000)⟩⟩, ⟨.polynomial 5, [92, 36, 90, 84, 60], ⟨235, true, (25449/250000)⟩⟩, ⟨.polynomial 6, [3, 77, 85, 79, 50], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 6, [4, 78, 86, 80, 59], ⟨138, true, (56513/500000)⟩⟩, ⟨.polynomial 35, [78, 24, 77, 0, 31], ⟨358, true, (98073/1000000)⟩⟩, ⟨.polynomial 7, [12, 86, 93, 87, 67], ⟨146, true, (35383/250000)⟩⟩, ⟨.polynomial 10, [96, 39, 91, 88, 63], ⟨129, true, (98901/1000000)⟩⟩, ⟨.polynomial 36, [36, 40, 92, 84, 64], ⟨139, true, (104069/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (104069/1000000)⟩, ⟨129, true, (98901/1000000)⟩, ⟨146, true, (35383/250000)⟩, ⟨358, true, (98073/1000000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨235, true, (25449/250000)⟩, ⟨29, true, (58053/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [85, 73, 0, 79, 53], ⟨149, true, (6709/62500)⟩⟩, ⟨.polynomial 39, [38, 90, 11, 18, 15, 6, 63], ⟨36, true, (181497/1000000)⟩⟩, ⟨.polynomial 12, [4, 88, 74, 20, 78, 3, 38], ⟨147, true, (139923/1000000)⟩⟩, ⟨.polynomial 13, [20, 84, 92, 100, 99, 9, 62], ⟨26, true, (38109/200000)⟩⟩, ⟨.polynomial 40, [9, 31, 22, 85, 12, 82, 61], ⟨256, true, (108483/1000000)⟩⟩, ⟨.polynomial 16, [4, 27, 6, 81, 23, 77, 67], ⟨679, true, (50731/500000)⟩⟩, ⟨.polynomial 43, [23, 38, 21, 92, 104, 31, 68], ⟨79, true, (24923/250000)⟩⟩, ⟨.polynomial 17, [3, 103, 96], ⟨24, true, (75309/200000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (75309/200000)⟩, ⟨79, true, (24923/250000)⟩, ⟨679, true, (50731/500000)⟩, ⟨256, true, (108483/1000000)⟩, ⟨26, true, (38109/200000)⟩, ⟨147, true, (139923/1000000)⟩, ⟨36, true, (181497/1000000)⟩, ⟨149, true, (6709/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨24, true, (75309/200000)⟩, ⟨79, true, (24923/250000)⟩, ⟨679, true, (50731/500000)⟩, ⟨256, true, (108483/1000000)⟩, ⟨26, true, (38109/200000)⟩, ⟨147, true, (139923/1000000)⟩, ⟨36, true, (181497/1000000)⟩, ⟨149, true, (6709/62500)⟩, ⟨129, true, (98901/1000000)⟩, ⟨358, true, (98073/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨29, true, (58053/500000)⟩, ⟨136, true, (151133/500000)⟩, ⟨259, true, (318391/1000000)⟩, ⟨247, false, (58303/100000)⟩, ⟨247, true, (322623/1000000)⟩, ⟨16, true, (62159/200000)⟩, ⟨45, true, (317287/1000000)⟩, ⟨249, true, (174913/250000)⟩, ⟨236, true, (96007/1000000)⟩, ⟨157, true, (13081/125000)⟩, ⟨267, true, (136623/1000000)⟩, ⟨17, true, (24959/200000)⟩, ⟨579, true, (132391/1000000)⟩, ⟨479, true, (40093/200000)⟩, ⟨56, false, (295517/500000)⟩, ⟨457, true, (131287/1000000)⟩, ⟨478, false, (119921/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 24, 26, 27, 28, 30, 31, 32, 33, 37, 38, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [70, 22, 5], ⟨14, true, (178859/500000)⟩⟩, ⟨.polynomial 19, [71, 2, 25], ⟨49, true, (393157/1000000)⟩⟩, ⟨.polynomial 41, [18, 27], ⟨15, true, (65617/500000)⟩⟩, ⟨.polynomial 22, [13], ⟨123, true, (10811/100000)⟩⟩, ⟨.polynomial 42, [1], ⟨13, true, (65617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 69, 76, 9, 16, 42], ⟨269, false, (624573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [51, 70, 77, 10, 1, 2, 40], ⟨136, false, (607963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [52, 71, 78, 11, 6, 72], ⟨146, true, (141753/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (141753/1000000)⟩, ⟨136, false, (607963/1000000)⟩, ⟨269, false, (624573/1000000)⟩, ⟨13, true, (65617/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨15, true, (65617/500000)⟩, ⟨49, true, (393157/1000000)⟩, ⟨14, true, (178859/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 72, 79, 12, 6, 26], ⟨469, true, (147291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 68, 80, 15, 6, 66, 63], ⟨156, true, (168027/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 36, 79, 80, 78, 17, 58], ⟨179, true, (94991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [51, 16, 33, 81, 85, 21, 7], ⟨237, true, (9737/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [41, 59, 79, 34, 29, 66, 65], ⟨457, true, (65973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [52, 66, 16, 77, 57, 54], ⟨56, false, (295491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [28, 65, 35, 78, 27, 66, 37], ⟨569, true, (27047/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 39, 76, 30, 80, 23], ⟨127, true, (2751/25000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (2751/25000)⟩, ⟨569, true, (27047/200000)⟩, ⟨56, false, (295491/500000)⟩, ⟨457, true, (65973/500000)⟩, ⟨237, true, (9737/100000)⟩, ⟨179, true, (94991/1000000)⟩, ⟨156, true, (168027/1000000)⟩, ⟨469, true, (147291/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [52, 36, 0, 79, 35, 72, 28], ⟨367, true, (58281/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [45, 64, 38, 1, 35, 24, 8], ⟨479, true, (40421/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [46, 65, 39, 2, 31, 66, 3], ⟨579, true, (66899/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 21, 80, 40, 92, 35, 87], ⟨17, true, (12543/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [55, 73, 76, 79, 8, 35, 83], ⟨267, true, (138013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 13, 33, 80, 95, 21, 94], ⟨26, true, (95391/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 69, 5, 77, 79, 12], ⟨157, true, (1309/12500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [50, 69, 73, 74, 33, 11, 89], ⟨236, true, (96021/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (96021/1000000)⟩, ⟨157, true, (1309/12500)⟩, ⟨26, true, (95391/500000)⟩, ⟨267, true, (138013/1000000)⟩, ⟨17, true, (12543/100000)⟩, ⟨579, true, (66899/500000)⟩, ⟨479, true, (40421/200000)⟩, ⟨367, true, (58281/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [75, 26], ⟨249, true, (10958/15625)⟩⟩, ⟨.polynomial 26, [3, 96, 89], ⟨24, true, (188391/500000)⟩⟩, ⟨.polynomial 27, [96, 95, 13], ⟨45, true, (158973/500000)⟩⟩, ⟨.polynomial 28, [97, 7, 32], ⟨14, true, (358353/1000000)⟩⟩, ⟨.polynomial 29, [8, 95, 75], ⟨16, true, (31143/100000)⟩⟩, ⟨.polynomial 30, [93, 8, 80], ⟨247, true, (324013/1000000)⟩⟩, ⟨.polynomial 31, [67, 91, 12], ⟨247, false, (58139/100000)⟩⟩, ⟨.polynomial 32, [94, 92, 12], ⟨259, true, (159899/500000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (159899/500000)⟩, ⟨247, false, (58139/100000)⟩, ⟨247, true, (324013/1000000)⟩, ⟨16, true, (31143/100000)⟩, ⟨14, true, (358353/1000000)⟩, ⟨45, true, (158973/500000)⟩, ⟨24, true, (188391/500000)⟩, ⟨249, true, (10958/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨259, true, (159899/500000)⟩, ⟨247, false, (58139/100000)⟩, ⟨247, true, (324013/1000000)⟩, ⟨16, true, (31143/100000)⟩, ⟨14, true, (358353/1000000)⟩, ⟨45, true, (158973/500000)⟩, ⟨24, true, (188391/500000)⟩, ⟨249, true, (10958/15625)⟩, ⟨236, true, (96021/1000000)⟩, ⟨157, true, (1309/12500)⟩, ⟨267, true, (138013/1000000)⟩, ⟨17, true, (12543/100000)⟩, ⟨579, true, (66899/500000)⟩, ⟨479, true, (40421/200000)⟩, ⟨367, true, (58281/500000)⟩, ⟨569, true, (27047/200000)⟩, ⟨56, false, (295491/500000)⟩, ⟨457, true, (65973/500000)⟩, ⟨179, true, (94991/1000000)⟩, ⟨269, false, (624573/1000000)⟩, ⟨13, true, (65617/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨149, true, (6709/62500)⟩, ⟨129, true, (98901/1000000)⟩, ⟨358, true, (98073/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨29, true, (58053/500000)⟩, ⟨478, false, (119921/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 26, 27, 28, 39, 40, 41, 42, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [55, 14, 47], ⟨136, true, (151281/500000)⟩⟩, ⟨.polynomial 34, [75, 8, 27, 26, 46], ⟨239, true, (28179/250000)⟩⟩, ⟨.polynomial 3, [8, 25, 75, 9, 40], ⟨29, true, (116927/1000000)⟩⟩, ⟨.polynomial 5, [77, 27, 75, 69, 45], ⟨235, true, (2547/25000)⟩⟩, ⟨.polynomial 7, [8, 68, 75, 69, 49], ⟨146, true, (70919/500000)⟩⟩, ⟨.polynomial 10, [78, 27, 73, 70, 45], ⟨129, true, (24743/250000)⟩⟩, ⟨.polynomial 36, [26, 28, 74, 66, 46], ⟨139, true, (52211/500000)⟩⟩, ⟨.polynomial 37, [67, 55, 0, 61, 37], ⟨149, true, (26851/250000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (26851/250000)⟩, ⟨139, true, (52211/500000)⟩, ⟨129, true, (24743/250000)⟩, ⟨146, true, (70919/500000)⟩, ⟨235, true, (2547/25000)⟩, ⟨29, true, (116927/1000000)⟩, ⟨239, true, (28179/250000)⟩, ⟨136, true, (151281/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [28, 72, 7, 14, 11, 33, 46], ⟨36, true, (114/625)⟩⟩, ⟨.polynomial 12, [4, 70, 56, 16, 60, 3, 28], ⟨147, true, (140283/1000000)⟩⟩, ⟨.polynomial 13, [16, 66, 74, 82, 81, 6, 45], ⟨26, true, (38169/200000)⟩⟩, ⟨.polynomial 40, [36, 26, 18, 67, 9, 64, 44], ⟨256, true, (109027/1000000)⟩⟩, ⟨.polynomial 16, [4, 22, 6, 63, 19, 59, 50], ⟨679, true, (4073/40000)⟩⟩, ⟨.polynomial 43, [19, 31, 17, 74, 86, 26, 51], ⟨79, true, (100301/1000000)⟩⟩, ⟨.polynomial 17, [3, 85, 78], ⟨24, true, (75369/200000)⟩⟩, ⟨.polynomial 18, [85, 26, 5], ⟨14, true, (358713/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (358713/1000000)⟩, ⟨24, true, (75369/200000)⟩, ⟨79, true, (100301/1000000)⟩, ⟨679, true, (4073/40000)⟩, ⟨256, true, (109027/1000000)⟩, ⟨26, true, (38169/200000)⟩, ⟨147, true, (140283/1000000)⟩, ⟨36, true, (114/625)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [86, 2, 29], ⟨49, true, (197703/500000)⟩⟩, ⟨.polynomial 41, [20, 33], ⟨15, true, (65759/500000)⟩⟩, ⟨.polynomial 42, [0], ⟨13, true, (65759/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [64, 83, 90, 8, 16, 56], ⟨269, false, (312231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [65, 84, 91, 9, 1, 41, 54], ⟨136, false, (24317/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 85, 92, 10, 5, 86], ⟨146, true, (141887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 86, 93, 11, 5, 29], ⟨469, true, (73909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 82, 94, 14, 5, 80, 77], ⟨156, true, (84029/500000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (84029/500000)⟩, ⟨469, true, (73909/500000)⟩, ⟨146, true, (141887/1000000)⟩, ⟨136, false, (24317/40000)⟩, ⟨269, false, (312231/500000)⟩, ⟨13, true, (65759/500000)⟩, ⟨15, true, (65759/500000)⟩, ⟨49, true, (197703/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 41, 93, 94, 92, 16, 72], ⟨179, true, (94999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [65, 15, 36, 95, 99, 50, 46], ⟨237, true, (97383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [55, 73, 93, 37, 31, 80, 79], ⟨457, true, (66023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [66, 80, 15, 91, 71, 68], ⟨56, false, (295483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [29, 79, 38, 92, 28, 80, 40], ⟨569, true, (27161/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [66, 42, 90, 31, 94, 23], ⟨127, true, (110223/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [66, 39, 0, 93, 38, 86, 29], ⟨367, true, (29149/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [59, 78, 41, 1, 38, 23, 8], ⟨479, true, (40499/200000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (40499/200000)⟩, ⟨367, true, (29149/250000)⟩, ⟨127, true, (110223/1000000)⟩, ⟨569, true, (27161/200000)⟩, ⟨56, false, (295483/500000)⟩, ⟨457, true, (66023/500000)⟩, ⟨237, true, (97383/1000000)⟩, ⟨179, true, (94999/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨479, true, (40499/200000)⟩, ⟨367, true, (29149/250000)⟩, ⟨569, true, (27161/200000)⟩, ⟨56, false, (295483/500000)⟩, ⟨457, true, (66023/500000)⟩, ⟨237, true, (97383/1000000)⟩, ⟨179, true, (94999/1000000)⟩, ⟨156, true, (84029/500000)⟩, ⟨146, true, (141887/1000000)⟩, ⟨136, false, (24317/40000)⟩, ⟨269, false, (312231/500000)⟩, ⟨13, true, (65759/500000)⟩, ⟨24, true, (75369/200000)⟩, ⟨679, true, (4073/40000)⟩, ⟨147, true, (140283/1000000)⟩, ⟨149, true, (26851/250000)⟩, ⟨129, true, (24743/250000)⟩, ⟨29, true, (116927/1000000)⟩, ⟨136, true, (151281/500000)⟩, ⟨247, true, (324013/1000000)⟩, ⟨16, true, (31143/100000)⟩, ⟨267, true, (138013/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨478, false, (119921/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 19, 22, 24, 26, 29, 31, 34, 35, 42, 53, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 13, 54, 21, 65, 20, 61], ⟨17, true, (12553/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 47, 50, 53, 6, 20, 57], ⟨267, true, (138283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [32, 10, 20, 54, 68, 14, 67], ⟨26, true, (95491/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 44, 4, 51, 53, 10], ⟨157, true, (26183/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [28, 44, 48, 49, 27, 9, 63], ⟨236, true, (96023/1000000)⟩⟩, ⟨.polynomial 25, [50, 18], ⟨249, true, (28067/40000)⟩⟩, ⟨.polynomial 26, [3, 70, 63], ⟨24, true, (188491/500000)⟩⟩, ⟨.polynomial 28, [70, 6, 21], ⟨14, true, (358813/1000000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (358813/1000000)⟩, ⟨24, true, (188491/500000)⟩, ⟨249, true, (28067/40000)⟩, ⟨236, true, (96023/1000000)⟩, ⟨157, true, (26183/250000)⟩, ⟨26, true, (95491/500000)⟩, ⟨267, true, (138283/1000000)⟩, ⟨17, true, (12553/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [7, 68, 49], ⟨16, true, (31153/100000)⟩⟩, ⟨.polynomial 30, [66, 7, 54], ⟨247, true, (324283/1000000)⟩⟩, ⟨.polynomial 44, [62, 11, 55], ⟨347, true, (75649/250000)⟩⟩, ⟨.polynomial 33, [59, 12, 52], ⟨136, true, (75649/250000)⟩⟩, ⟨.polynomial 34, [78, 6, 29, 35, 51], ⟨239, true, (112893/1000000)⟩⟩, ⟨.polynomial 3, [6, 29, 78, 7, 47], ⟨29, true, (58509/500000)⟩⟩, ⟨.polynomial 7, [6, 71, 78, 72, 53], ⟨146, true, (1419/10000)⟩⟩, ⟨.polynomial 10, [80, 30, 76, 73, 51], ⟨129, true, (98979/1000000)⟩⟩]
def state26 : List Endpoint := [⟨129, true, (98979/1000000)⟩, ⟨146, true, (1419/10000)⟩, ⟨29, true, (58509/500000)⟩, ⟨239, true, (112893/1000000)⟩, ⟨136, true, (75649/250000)⟩, ⟨347, true, (75649/250000)⟩, ⟨247, true, (324283/1000000)⟩, ⟨16, true, (31153/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [27, 31, 77, 69, 52], ⟨139, true, (104473/1000000)⟩⟩, ⟨.polynomial 37, [70, 59, 0, 64, 43], ⟨149, true, (107413/1000000)⟩⟩, ⟨.polynomial 12, [3, 72, 59, 12, 63, 2, 28], ⟨147, true, (35093/250000)⟩⟩, ⟨.polynomial 40, [42, 21, 13, 68, 6, 65, 48], ⟨256, true, (54581/500000)⟩⟩, ⟨.polynomial 16, [2, 18, 4, 65, 14, 61, 54], ⟨679, true, (101899/1000000)⟩⟩, ⟨.polynomial 43, [14, 27, 13, 75, 86, 21, 55], ⟨79, true, (1569/15625)⟩⟩, ⟨.polynomial 18, [85, 21, 3], ⟨14, true, (179451/500000)⟩⟩, ⟨.polynomial 19, [86, 1, 23], ⟨49, true, (395911/1000000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (395911/1000000)⟩, ⟨14, true, (179451/500000)⟩, ⟨79, true, (1569/15625)⟩, ⟨679, true, (101899/1000000)⟩, ⟨256, true, (54581/500000)⟩, ⟨147, true, (35093/250000)⟩, ⟨149, true, (107413/1000000)⟩, ⟨139, true, (104473/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [15, 27], ⟨15, true, (26313/200000)⟩⟩, ⟨.polynomial 42, [0], ⟨13, true, (26313/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [65, 83, 90, 23, 12, 59], ⟨269, false, (12489/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 84, 91, 24, 4, 85], ⟨146, true, (17739/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 85, 92, 25, 4, 22], ⟨469, true, (29587/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 33, 91, 92, 90, 11, 71], ⟨179, true, (19/200)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [66, 11, 29, 93, 96, 53, 52], ⟨237, true, (19477/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [66, 77, 11, 88, 69, 68], ⟨56, false, (295481/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, false, (295481/500000)⟩, ⟨237, true, (19477/200000)⟩, ⟨179, true, (19/200)⟩, ⟨469, true, (29587/200000)⟩, ⟨146, true, (17739/125000)⟩, ⟨269, false, (12489/20000)⟩, ⟨13, true, (26313/200000)⟩, ⟨15, true, (26313/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨56, false, (295481/500000)⟩, ⟨237, true, (19477/200000)⟩, ⟨179, true, (19/200)⟩, ⟨469, true, (29587/200000)⟩, ⟨146, true, (17739/125000)⟩, ⟨269, false, (12489/20000)⟩, ⟨13, true, (26313/200000)⟩, ⟨679, true, (101899/1000000)⟩, ⟨147, true, (35093/250000)⟩, ⟨149, true, (107413/1000000)⟩, ⟨129, true, (98979/1000000)⟩, ⟨136, true, (75649/250000)⟩, ⟨347, true, (75649/250000)⟩, ⟨247, true, (324283/1000000)⟩, ⟨16, true, (31153/100000)⟩, ⟨24, true, (188491/500000)⟩, ⟨249, true, (28067/40000)⟩, ⟨236, true, (96023/1000000)⟩, ⟨157, true, (26183/250000)⟩, ⟨267, true, (138283/1000000)⟩, ⟨479, true, (40499/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 11, 13, 14, 16, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [28, 20, 44, 13, 48, 10], ⟨127, true, (6891/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [28, 19, 0, 47, 18, 41, 12], ⟨367, true, (116601/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [23, 35, 21, 1, 18, 11, 5], ⟨479, true, (101289/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 10, 47, 22, 57, 17, 53], ⟨17, true, (25109/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [30, 41, 44, 46, 5, 17, 50], ⟨267, true, (27667/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 9, 16, 47, 60, 20, 59], ⟨26, true, (597/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [31, 14, 45, 18, 32, 29], ⟨457, false, (46361/125000)⟩⟩, ⟨.polynomial 25, [43, 14], ⟨249, true, (701749/1000000)⟩⟩]
def state29 : List Endpoint := [⟨249, true, (701749/1000000)⟩, ⟨457, false, (46361/125000)⟩, ⟨26, true, (597/3125)⟩, ⟨267, true, (27667/200000)⟩, ⟨17, true, (25109/200000)⟩, ⟨479, true, (101289/500000)⟩, ⟨367, true, (116601/1000000)⟩, ⟨127, true, (6891/62500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [2, 61, 55], ⟨24, true, (4713/12500)⟩⟩, ⟨.polynomial 28, [61, 5, 17], ⟨14, true, (358917/1000000)⟩⟩, ⟨.polynomial 29, [6, 59, 43], ⟨16, true, (62309/200000)⟩⟩, ⟨.polynomial 30, [58, 6, 47], ⟨247, true, (64867/200000)⟩⟩, ⟨.polynomial 33, [51, 10, 45], ⟨136, true, (302601/1000000)⟩⟩, ⟨.polynomial 3, [4, 23, 67, 5, 42], ⟨29, true, (29259/250000)⟩⟩, ⟨.polynomial 4, [62, 58, 2, 24, 42], ⟨127, true, (55131/500000)⟩⟩, ⟨.polynomial 7, [5, 62, 68, 63, 46], ⟨146, true, (70957/500000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (70957/500000)⟩, ⟨127, true, (55131/500000)⟩, ⟨29, true, (29259/250000)⟩, ⟨136, true, (302601/1000000)⟩, ⟨247, true, (64867/200000)⟩, ⟨16, true, (62309/200000)⟩, ⟨14, true, (358917/1000000)⟩, ⟨24, true, (4713/12500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 10, [70, 25, 66, 64, 46], ⟨129, true, (4949/50000)⟩⟩, ⟨.polynomial 36, [23, 26, 67, 60, 47], ⟨139, true, (52241/500000)⟩⟩, ⟨.polynomial 37, [61, 52, 0, 56, 40], ⟨149, true, (53707/500000)⟩⟩, ⟨.polynomial 45, [71, 43, 70, 54, 12], ⟨78, true, (112497/1000000)⟩⟩, ⟨.polynomial 12, [4, 64, 53, 12, 56, 3, 25], ⟨147, true, (35097/250000)⟩⟩, ⟨.polynomial 16, [2, 16, 4, 57, 13, 54, 50], ⟨679, true, (101913/1000000)⟩⟩, ⟨.polynomial 43, [13, 24, 12, 66, 76, 19, 51], ⟨79, true, (100443/1000000)⟩⟩, ⟨.polynomial 18, [75, 19, 2], ⟨14, true, (358933/1000000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (358933/1000000)⟩, ⟨79, true, (100443/1000000)⟩, ⟨679, true, (101913/1000000)⟩, ⟨147, true, (35097/250000)⟩, ⟨78, true, (112497/1000000)⟩, ⟨149, true, (53707/500000)⟩, ⟨139, true, (52241/500000)⟩, ⟨129, true, (4949/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [76, 1, 21], ⟨49, true, (396021/1000000)⟩⟩, ⟨.polynomial 41, [14, 25], ⟨15, true, (131573/1000000)⟩⟩, ⟨.polynomial 42, [0], ⟨13, true, (131573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [58, 74, 80, 21, 13, 55], ⟨269, false, (9757/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [59, 75, 81, 22, 4, 76], ⟨146, true, (141917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 76, 82, 23, 4, 21], ⟨469, true, (3699/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [51, 63, 25, 15, 22, 11, 0], ⟨479, true, (101297/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 9, 75, 26, 85, 20, 81], ⟨17, true, (31387/250000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (31387/250000)⟩, ⟨479, true, (101297/500000)⟩, ⟨469, true, (3699/25000)⟩, ⟨146, true, (141917/1000000)⟩, ⟨269, false, (9757/15625)⟩, ⟨13, true, (131573/1000000)⟩, ⟨15, true, (131573/1000000)⟩, ⟨49, true, (396021/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨17, true, (31387/250000)⟩, ⟨479, true, (101297/500000)⟩, ⟨146, true, (141917/1000000)⟩, ⟨13, true, (131573/1000000)⟩, ⟨679, true, (101913/1000000)⟩, ⟨147, true, (35097/250000)⟩, ⟨78, true, (112497/1000000)⟩, ⟨149, true, (53707/500000)⟩, ⟨129, true, (4949/50000)⟩, ⟨136, true, (302601/1000000)⟩, ⟨247, true, (64867/200000)⟩, ⟨24, true, (4713/12500)⟩, ⟨237, true, (19477/200000)⟩, ⟨179, true, (19/200)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 5, 10, 11, 12, 13, 15, 19, 20, 23, 33, 34, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [18, 28, 30, 32, 12, 10, 36], ⟨267, true, (27669/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 3, 10, 33, 45, 12, 44], ⟨26, true, (95531/500000)⟩⟩, ⟨.polynomial 25, [29, 6], ⟨249, true, (701763/1000000)⟩⟩, ⟨.polynomial 26, [1, 45, 40], ⟨24, true, (188531/500000)⟩⟩, ⟨.polynomial 28, [45, 4, 9], ⟨14, true, (44867/125000)⟩⟩, ⟨.polynomial 29, [5, 44, 29], ⟨16, true, (77887/250000)⟩⟩, ⟨.polynomial 30, [43, 5, 33], ⟨247, true, (64869/200000)⟩⟩, ⟨.polynomial 3, [3, 15, 50, 4, 27], ⟨29, true, (1463/12500)⟩⟩]
def state33 : List Endpoint := [⟨29, true, (1463/12500)⟩, ⟨247, true, (64869/200000)⟩, ⟨16, true, (77887/250000)⟩, ⟨14, true, (44867/125000)⟩, ⟨24, true, (188531/500000)⟩, ⟨249, true, (701763/1000000)⟩, ⟨26, true, (95531/500000)⟩, ⟨267, true, (27669/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [46, 42, 1, 16, 27], ⟨127, true, (110263/1000000)⟩⟩, ⟨.polynomial 36, [12, 16, 49, 42, 30], ⟨139, true, (104483/1000000)⟩⟩, ⟨.polynomial 37, [43, 35, 0, 39, 25], ⟨149, true, (21483/200000)⟩⟩, ⟨.polynomial 16, [0, 10, 19, 38, 8, 35, 31], ⟨679, true, (25479/250000)⟩⟩, ⟨.polynomial 43, [8, 25, 7, 46, 55, 13, 32], ⟨79, true, (100449/1000000)⟩⟩, ⟨.polynomial 19, [54, 0, 14], ⟨49, true, (396043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [36, 51, 56, 12, 6, 33], ⟨269, false, (624447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [37, 52, 57, 13, 1, 12], ⟨469, true, (29593/200000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (29593/200000)⟩, ⟨269, false, (624447/1000000)⟩, ⟨49, true, (396043/1000000)⟩, ⟨79, true, (100449/1000000)⟩, ⟨679, true, (25479/250000)⟩, ⟨149, true, (21483/200000)⟩, ⟨139, true, (104483/1000000)⟩, ⟨127, true, (110263/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [30, 40, 15, 7, 13, 5, 0], ⟨479, true, (101299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 45, 47, 49, 29, 10, 53], ⟨267, true, (138347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [35, 20, 27, 50, 62, 14, 61], ⟨26, true, (191069/1000000)⟩⟩, ⟨.polynomial 25, [46, 7], ⟨249, true, (350883/500000)⟩⟩, ⟨.polynomial 26, [1, 62, 57], ⟨24, true, (377069/1000000)⟩⟩, ⟨.polynomial 46, [62, 8, 4], ⟨49, true, (396047/1000000)⟩⟩, ⟨.polynomial 30, [59, 4, 49], ⟨247, true, (324347/1000000)⟩⟩, ⟨.polynomial 31, [42, 57, 6], ⟨247, false, (580897/1000000)⟩⟩]
def state35 : List Endpoint := [⟨247, false, (580897/1000000)⟩, ⟨247, true, (324347/1000000)⟩, ⟨49, true, (396047/1000000)⟩, ⟨24, true, (377069/1000000)⟩, ⟨249, true, (350883/500000)⟩, ⟨26, true, (191069/1000000)⟩, ⟨267, true, (138347/1000000)⟩, ⟨479, true, (101299/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [62, 58, 1, 32, 43], ⟨127, true, (13783/125000)⟩⟩, ⟨.polynomial 8, [67, 5, 3, 62, 47], ⟨469, true, (73983/500000)⟩⟩, ⟨.polynomial 10, [69, 15, 66, 64, 47], ⟨129, true, (98981/1000000)⟩⟩, ⟨.polynomial 12, [29, 61, 51, 7, 54, 0, 12], ⟨147, true, (17549/125000)⟩⟩, ⟨.polynomial 16, [17, 10, 1, 55, 8, 52, 48], ⟨679, true, (101917/1000000)⟩⟩, ⟨.polynomial 18, [70, 29, 1], ⟨14, true, (17947/50000)⟩⟩, ⟨.polynomial 47, [56, 6], ⟨248, true, (120573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [53, 68, 73, 12, 1, 69], ⟨146, true, (70959/500000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (70959/500000)⟩, ⟨248, true, (120573/1000000)⟩, ⟨14, true, (17947/50000)⟩, ⟨679, true, (101917/1000000)⟩, ⟨147, true, (17549/125000)⟩, ⟨129, true, (98981/1000000)⟩, ⟨469, true, (73983/500000)⟩, ⟨127, true, (13783/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨146, true, (70959/500000)⟩, ⟨248, true, (120573/1000000)⟩, ⟨14, true, (17947/50000)⟩, ⟨679, true, (101917/1000000)⟩, ⟨147, true, (17549/125000)⟩, ⟨469, true, (73983/500000)⟩, ⟨127, true, (13783/125000)⟩, ⟨24, true, (377069/1000000)⟩, ⟨249, true, (350883/500000)⟩, ⟨267, true, (138347/1000000)⟩, ⟨149, true, (21483/200000)⟩, ⟨16, true, (77887/250000)⟩, ⟨17, true, (31387/250000)⟩, ⟨78, true, (112497/1000000)⟩, ⟨136, true, (302601/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 6, 7, 11, 12, 14, 21, 26, 32, 38, 41, 46, 48, 49, 51, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 69, 71, 73, 74, 75, 76] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 20, 9, 6, 8, 10, 5], ⟨479, true, (202599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 1, 15, 26, 35, 8, 34], ⟨26, true, (5971/31250)⟩⟩, ⟨.polynomial 25, [24, 5], ⟨249, true, (701767/1000000)⟩⟩, ⟨.polynomial 26, [1, 35, 32], ⟨24, true, (23567/62500)⟩⟩, ⟨.polynomial 31, [22, 31, 3], ⟨247, false, (18153/31250)⟩⟩, ⟨.polynomial 48, [35, 6, 24, 1, 18, 34, 0], ⟨68, true, (48841/500000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (48841/500000)⟩, ⟨247, false, (18153/31250)⟩, ⟨24, true, (23567/62500)⟩, ⟨249, true, (701767/1000000)⟩, ⟨26, true, (5971/31250)⟩, ⟨479, true, (202599/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-17947/50000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-701767/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-77887/250000),[])]
def factor5 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-31387/250000),[])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-70959/500000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-17549/125000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-48841/500000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor18 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (17947/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((17947/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (701767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((701767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (77887/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((77887/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (31387/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((31387/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (70959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((70959/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (17549/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((17549/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (48841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((48841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(103511/200000)), ((31/251),(31657/55000)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((124481/200000),(220/251)), ((34157/125000),(734577/1000000)), ((43301/200000),(629483/1000000)), ((152449/500000),(147067/200000)), ((35091/50000),1), ((31/251),(260199/500000)), ((31/251),(453551/1000000)), ((179967/250000),1)]

def box0 : Box := [((31/251),(103511/200000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((103437/250000),(220/251)), ((66599/500000),(370419/500000)), ((166733/1000000),(629483/1000000)), ((265519/1000000),(148917/200000)), ((687239/1000000),1), ((31/251),(558181/1000000)), ((31/251),(57411/125000)), ((179967/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(103511/200000)⟩, ⟨1,12,false,(57411/125000)⟩, ⟨1,13,true,(179967/250000)⟩, ⟨2,10,true,(687239/1000000)⟩, ⟨3,3,true,(262893/500000)⟩, ⟨4,6,true,(103437/250000)⟩, ⟨5,8,true,(166733/1000000)⟩, ⟨6,9,false,(148917/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(103511/200000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((262893/500000),(220/251)), ((606677/1000000),(220/251)), ((174187/1000000),(734577/1000000)), ((43301/200000),(629483/1000000)), ((283579/1000000),(736103/1000000)), ((687239/1000000),1), ((31/251),(558181/1000000)), ((31/251),(57411/125000)), ((179967/250000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(734577/1000000)⟩, ⟨8,9,false,(736103/1000000)⟩, ⟨9,7,true,(157127/1000000)⟩, ⟨10,9,true,(283579/1000000)⟩, ⟨11,8,true,(43301/200000)⟩, ⟨12,6,true,(606677/1000000)⟩, ⟨13,7,true,(174187/1000000)⟩, ⟨14,5,true,(262893/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(103511/200000)), ((31/251),(31657/55000)), ((262893/500000),(220/251)), ((105881/200000),(220/251)), ((262893/500000),(220/251)), ((262893/500000),(220/251)), ((606677/1000000),(220/251)), ((174187/1000000),(734577/1000000)), ((43301/200000),(629483/1000000)), ((283579/1000000),(147067/200000)), ((698711/1000000),1), ((31/251),(260199/500000)), ((31/251),(227911/500000)), ((179967/250000),1)]
def cutGroup2 : List Cut := [⟨15,2,true,(13009/25000)⟩, ⟨16,4,true,(262893/500000)⟩, ⟨17,2,true,(262893/500000)⟩, ⟨1,12,false,(227911/500000)⟩, ⟨2,10,true,(698711/1000000)⟩, ⟨18,3,true,(105881/200000)⟩, ⟨19,11,false,(260199/500000)⟩, ⟨6,9,false,(147067/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(103511/200000)), ((31/251),(31657/55000)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((309393/500000),(220/251)), ((25791/100000),(734577/1000000)), ((43301/200000),(629483/1000000)), ((60877/200000),(147067/200000)), ((35091/50000),1), ((31/251),(260199/500000)), ((31/251),(453551/1000000)), ((179967/250000),1)]
def cutGroup3 : List Cut := [⟨10,9,true,(60877/200000)⟩, ⟨20,7,true,(25791/100000)⟩, ⟨12,6,true,(309393/500000)⟩, ⟨14,5,true,(105881/200000)⟩, ⟨16,4,true,(105881/200000)⟩, ⟨17,2,true,(105881/200000)⟩, ⟨1,12,false,(453551/1000000)⟩, ⟨2,10,true,(35091/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨18,3,true,(265889/500000)⟩, ⟨10,9,true,(152449/500000)⟩, ⟨20,7,true,(34157/125000)⟩, ⟨12,6,true,(124481/200000)⟩, ⟨14,5,true,(265889/500000)⟩, ⟨16,4,true,(265889/500000)⟩, ⟨17,2,true,(265889/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  exact coordinate_bounds p hbox hs hstate37


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (6,9,3) true, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1084342150541/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((746367017439/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27490077643/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-18218072329/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-184393449631/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((10916321574187/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1019905435157/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb14 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41376342459429/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234111/500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨26, true, (6008138241/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (43117407029661/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((43117407029661/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26021617691/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26021617691/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41376342459429/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41376342459429/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (26106353/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((26106353/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265889/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265889/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265889/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265889/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (6008138241/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-6008138241/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.2
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [64, 61, 47], ⟨24, true, (56273/200000)⟩⟩, ⟨.polynomial 1, [9, 48, 28], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [9, 49, 25], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [70, 51, 68, 54, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [3, 47, 69, 49, 12], ⟨29, true, (10349/100000)⟩⟩, ⟨.polynomial 5, [53, 47, 51, 48, 12], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [73, 40, 69, 55, 20], ⟨235, true, (111729/1000000)⟩⟩, ⟨.polynomial 7, [3, 45, 56, 47, 8], ⟨234, true, (54143/500000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (54143/500000)⟩, ⟨235, true, (111729/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (10349/100000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (56273/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [4, 46, 57, 48, 18], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 8, [71, 56, 70, 57, 26], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [71, 55, 69, 57, 27], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [76, 37, 66, 59, 23], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [57, 33, 0, 40, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [3, 55, 33, 58, 38, 1, 10], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 13, [13, 50, 61, 77, 75, 7, 18], ⟨26, true, (183701/1000000)⟩⟩, ⟨.polynomial 14, [62, 50, 40, 8, 61, 51, 19], ⟨267, true, (1201/12500)⟩⟩]
def state1 : List Endpoint := [⟨267, true, (1201/12500)⟩, ⟨26, true, (183701/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨469, true, (131143/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 5, 52, 61, 66, 44, 18], ⟨256, true, (106339/1000000)⟩⟩, ⟨.polynomial 16, [63, 36, 59, 7, 62, 37, 15], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 17, [5, 2, 6, 43, 63, 38, 26], ⟨679, true, (94661/1000000)⟩⟩, ⟨.polynomial 18, [4, 80, 66], ⟨24, true, (369701/1000000)⟩⟩, ⟨.polynomial 19, [80, 76, 6], ⟨14, true, (155113/500000)⟩⟩, ⟨.polynomial 20, [81, 73, 3], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 21, [69, 5, 52], ⟨245, true, (292339/1000000)⟩⟩, ⟨.polynomial 22, [70, 7, 48], ⟨247, true, (1763/6250)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (1763/6250)⟩, ⟨245, true, (292339/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨14, true, (155113/500000)⟩, ⟨24, true, (369701/1000000)⟩, ⟨679, true, (94661/1000000)⟩, ⟨479, true, (18589/125000)⟩, ⟨256, true, (106339/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [18, 8, 44], ⟨126, true, (292319/1000000)⟩⟩, ⟨.polynomial 24, [4, 38], ⟨15, true, (110267/1000000)⟩⟩, ⟨.polynomial 25, [18], ⟨123, true, (54143/500000)⟩⟩, ⟨.polynomial 26, [1], ⟨13, true, (110267/1000000)⟩⟩, ⟨.polynomial 27, [68], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 28, [70], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [47, 77, 91, 15, 45, 42], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [48, 78, 92, 16, 96, 39], ⟨126, false, (627687/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (110267/1000000)⟩, ⟨123, true, (54143/500000)⟩, ⟨15, true, (110267/1000000)⟩, ⟨126, true, (292319/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [49, 79, 93, 17, 27, 39], ⟨269, false, (313137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [50, 80, 94, 18, 5, 6, 36], ⟨136, false, (122153/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [51, 81, 95, 19, 13, 82], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [52, 82, 96, 20, 13, 80], ⟨469, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [49, 65, 94, 96, 103, 28, 29], ⟨237, true, (97797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 61, 90, 98, 104, 29, 86], ⟨236, true, (94887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [47, 68, 21, 85, 54, 51], ⟨56, false, (117549/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 4, 14, 86, 88, 77, 30], ⟨368, true, (47547/500000)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (47547/500000)⟩, ⟨56, false, (117549/200000)⟩, ⟨236, true, (94887/1000000)⟩, ⟨237, true, (97797/1000000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (122153/200000)⟩, ⟨269, false, (313137/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨368, true, (47547/500000)⟩, ⟨56, false, (117549/200000)⟩, ⟨236, true, (94887/1000000)⟩, ⟨237, true, (97797/1000000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (122153/200000)⟩, ⟨269, false, (313137/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (54143/500000)⟩, ⟨247, true, (1763/6250)⟩, ⟨245, true, (292339/1000000)⟩, ⟨24, true, (369701/1000000)⟩, ⟨679, true, (94661/1000000)⟩, ⟨479, true, (18589/125000)⟩, ⟨267, true, (1201/12500)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (54143/500000)⟩, ⟨235, true, (111729/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234111/500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 20, 21, 22, 24, 27, 28, 32, 33, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 68, 70, 71, 72, 73, 76, 77, 78, 79, 80, 82, 84, 85, 87, 88, 89, 92, 94, 95, 97, 98, 100, 101, 103, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [29, 17, 54, 13, 58, 20], ⟨127, true, (52459/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [29, 42, 0, 56, 3, 50, 49], ⟨367, true, (56909/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [10, 41, 20, 1, 16, 48, 47], ⟨457, true, (31801/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [11, 42, 21, 2, 59, 22, 7], ⟨479, true, (192907/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 20, 58, 22, 72, 67, 66], ⟨17, true, (6031/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [32, 50, 54, 57, 75, 20, 74], ⟨26, true, (184903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [33, 51, 55, 58, 9, 19, 61], ⟨267, true, (32877/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 46, 5, 54, 60, 12], ⟨147, true, (126283/1000000)⟩⟩]
def state5 : List Endpoint := [⟨147, true, (126283/1000000)⟩, ⟨267, true, (32877/250000)⟩, ⟨26, true, (184903/1000000)⟩, ⟨17, true, (6031/50000)⟩, ⟨479, true, (192907/1000000)⟩, ⟨457, true, (31801/250000)⟩, ⟨367, true, (56909/500000)⟩, ⟨127, true, (52459/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [31, 46, 50, 51, 29, 11, 67], ⟨236, true, (19233/200000)⟩⟩, ⟨.polynomial 29, [52, 25], ⟨249, true, (694511/1000000)⟩⟩, ⟨.polynomial 0, [4, 76, 67], ⟨24, true, (370903/1000000)⟩⟩, ⟨.polynomial 30, [76, 75, 8], ⟨45, true, (78301/250000)⟩⟩, ⟨.polynomial 31, [77, 7, 4], ⟨14, true, (339903/1000000)⟩⟩, ⟨.polynomial 32, [78, 73, 9], ⟨49, true, (378907/1000000)⟩⟩, ⟨.polynomial 33, [9, 75, 53], ⟨16, true, (15331/50000)⟩⟩, ⟨.polynomial 34, [72, 8, 58], ⟨247, true, (79377/250000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (79377/250000)⟩, ⟨16, true, (15331/50000)⟩, ⟨49, true, (378907/1000000)⟩, ⟨14, true, (339903/1000000)⟩, ⟨45, true, (78301/250000)⟩, ⟨24, true, (370903/1000000)⟩, ⟨249, true, (694511/1000000)⟩, ⟨236, true, (19233/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [5, 36, 84, 6, 46], ⟨29, true, (57411/500000)⟩⟩, ⟨.polynomial 5, [75, 71, 1, 37, 46], ⟨127, true, (108847/1000000)⟩⟩, ⟨.polynomial 7, [30, 69, 77, 71, 42], ⟨234, true, (21717/200000)⟩⟩, ⟨.polynomial 7, [31, 70, 78, 72, 51], ⟨138, true, (113051/1000000)⟩⟩, ⟨.polynomial 35, [70, 20, 69, 0, 26], ⟨358, true, (10001/100000)⟩⟩, ⟨.polynomial 8, [8, 78, 87, 79, 58], ⟨146, true, (17419/125000)⟩⟩, ⟨.polynomial 9, [88, 12, 8, 79, 59], ⟨469, true, (72339/500000)⟩⟩, ⟨.polynomial 36, [91, 76, 10, 35, 53], ⟨13, true, (115629/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (115629/1000000)⟩, ⟨469, true, (72339/500000)⟩, ⟨146, true, (17419/125000)⟩, ⟨358, true, (10001/100000)⟩, ⟨138, true, (113051/1000000)⟩, ⟨234, true, (21717/200000)⟩, ⟨127, true, (108847/1000000)⟩, ⟨29, true, (57411/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [92, 43, 86, 82, 57], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 37, [1, 44, 87, 78, 58], ⟨139, true, (1259/12500)⟩⟩, ⟨.polynomial 38, [79, 66, 0, 72, 36], ⟨149, true, (10677/100000)⟩⟩, ⟨.polynomial 39, [67, 92, 0, 91, 71, 22, 38], ⟨79, true, (97373/1000000)⟩⟩, ⟨.polynomial 12, [6, 82, 67, 18, 71, 3, 35], ⟨147, true, (69173/500000)⟩⟩, ⟨.polynomial 13, [18, 78, 86, 96, 95, 51, 56], ⟨26, true, (40297/200000)⟩⟩, ⟨.polynomial 15, [52, 7, 79, 20, 21, 74, 55], ⟨256, true, (108583/1000000)⟩⟩, ⟨.polynomial 17, [4, 24, 6, 74, 21, 70, 61], ⟨679, true, (20017/200000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (20017/200000)⟩, ⟨256, true, (108583/1000000)⟩, ⟨26, true, (40297/200000)⟩, ⟨147, true, (69173/500000)⟩, ⟨79, true, (97373/1000000)⟩, ⟨149, true, (10677/100000)⟩, ⟨139, true, (1259/12500)⟩, ⟨129, true, (97783/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (20017/200000)⟩, ⟨256, true, (108583/1000000)⟩, ⟨26, true, (40297/200000)⟩, ⟨147, true, (69173/500000)⟩, ⟨79, true, (97373/1000000)⟩, ⟨149, true, (10677/100000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨358, true, (10001/100000)⟩, ⟨138, true, (113051/1000000)⟩, ⟨234, true, (21717/200000)⟩, ⟨127, true, (108847/1000000)⟩, ⟨29, true, (57411/500000)⟩, ⟨247, true, (79377/250000)⟩, ⟨16, true, (15331/50000)⟩, ⟨45, true, (78301/250000)⟩, ⟨249, true, (694511/1000000)⟩, ⟨267, true, (32877/250000)⟩, ⟨17, true, (6031/50000)⟩, ⟨479, true, (192907/1000000)⟩, ⟨457, true, (31801/250000)⟩, ⟨56, false, (117549/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨235, true, (111729/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 17, 20, 22, 25, 27, 28, 29, 33, 40, 41, 42, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [2, 61, 54], ⟨24, true, (77497/200000)⟩⟩, ⟨.polynomial 19, [61, 18, 4], ⟨14, true, (175983/500000)⟩⟩, ⟨.polynomial 20, [62, 6, 20], ⟨49, true, (4791/12500)⟩⟩, ⟨.polynomial 23, [13, 19, 43], ⟨126, true, (66671/200000)⟩⟩, ⟨.polynomial 40, [17, 24], ⟨15, true, (130457/1000000)⟩⟩, ⟨.polynomial 25, [14], ⟨123, true, (21717/200000)⟩⟩, ⟨.polynomial 26, [1], ⟨13, true, (130457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [45, 61, 68, 9, 18, 37], ⟨269, false, (312373/500000)⟩⟩]
def state9 : List Endpoint := [⟨269, false, (312373/500000)⟩, ⟨13, true, (130457/1000000)⟩, ⟨123, true, (21717/200000)⟩, ⟨15, true, (130457/1000000)⟩, ⟨126, true, (66671/200000)⟩, ⟨49, true, (4791/12500)⟩, ⟨14, true, (175983/500000)⟩, ⟨24, true, (77497/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 62, 69, 10, 1, 2, 36], ⟨136, false, (152001/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [47, 63, 70, 11, 7, 64], ⟨146, true, (70489/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [48, 64, 71, 12, 7, 25], ⟨469, true, (145267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [46, 30, 70, 71, 75, 20, 35], ⟨237, true, (97839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [47, 31, 71, 72, 70, 17, 53], ⟨179, true, (47471/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [35, 53, 70, 30, 27, 59, 58], ⟨457, true, (131321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [46, 59, 15, 68, 51, 49], ⟨56, false, (587641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 5, 11, 69, 71, 64, 23], ⟨368, true, (95127/1000000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (95127/1000000)⟩, ⟨56, false, (587641/1000000)⟩, ⟨457, true, (131321/1000000)⟩, ⟨179, true, (47471/500000)⟩, ⟨237, true, (97839/1000000)⟩, ⟨469, true, (145267/1000000)⟩, ⟨146, true, (70489/500000)⟩, ⟨136, false, (152001/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [46, 34, 68, 28, 71, 22], ⟨127, true, (54529/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [38, 57, 33, 0, 32, 22, 6], ⟨479, true, (10027/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 18, 70, 34, 81, 31, 76], ⟨17, true, (124799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [48, 64, 66, 69, 7, 31, 72], ⟨267, true, (138553/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [45, 59, 62, 63, 29, 8, 76], ⟨236, true, (96219/1000000)⟩⟩, ⟨.polynomial 29, [64, 21], ⟨249, true, (139987/200000)⟩⟩, ⟨.polynomial 30, [82, 81, 8], ⟨45, true, (317321/1000000)⟩⟩, ⟨.polynomial 31, [83, 4, 26], ⟨14, true, (71229/200000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (71229/200000)⟩, ⟨45, true, (317321/1000000)⟩, ⟨249, true, (139987/200000)⟩, ⟨236, true, (96219/1000000)⟩, ⟨267, true, (138553/1000000)⟩, ⟨17, true, (124799/1000000)⟩, ⟨479, true, (10027/50000)⟩, ⟨127, true, (54529/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [84, 28, 6], ⟨49, true, (390913/1000000)⟩⟩, ⟨.polynomial 33, [6, 82, 65], ⟨16, true, (310799/1000000)⟩⟩, ⟨.polynomial 34, [80, 6, 69], ⟨247, true, (324553/1000000)⟩⟩, ⟨.polynomial 4, [26, 33, 90, 5, 58], ⟨29, true, (58747/500000)⟩⟩, ⟨.polynomial 5, [83, 80, 1, 34, 58], ⟨127, true, (27461/250000)⟩⟩, ⟨.polynomial 6, [93, 36, 91, 85, 65], ⟨235, true, (56491/500000)⟩⟩, ⟨.polynomial 7, [24, 79, 86, 81, 56], ⟨234, true, (54313/500000)⟩⟩, ⟨.polynomial 7, [25, 80, 87, 82, 64], ⟨138, true, (113093/1000000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (113093/1000000)⟩, ⟨234, true, (54313/500000)⟩, ⟨235, true, (56491/500000)⟩, ⟨127, true, (27461/250000)⟩, ⟨29, true, (58747/500000)⟩, ⟨247, true, (324553/1000000)⟩, ⟨16, true, (310799/1000000)⟩, ⟨49, true, (390913/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [80, 16, 79, 0, 23], ⟨358, true, (100499/1000000)⟩⟩, ⟨.polynomial 8, [9, 87, 94, 88, 71], ⟨146, true, (141541/1000000)⟩⟩, ⟨.polynomial 9, [95, 12, 9, 88, 72], ⟨469, true, (147027/1000000)⟩⟩, ⟨.polynomial 10, [98, 40, 93, 90, 69], ⟨129, true, (98901/1000000)⟩⟩, ⟨.polynomial 37, [29, 41, 94, 87, 70], ⟨139, true, (26053/250000)⟩⟩, ⟨.polynomial 38, [88, 78, 0, 83, 60], ⟨149, true, (13421/125000)⟩⟩, ⟨.polynomial 12, [4, 90, 78, 16, 81, 2, 30], ⟨147, true, (8749/62500)⟩⟩, ⟨.polynomial 13, [38, 86, 93, 101, 100, 9, 68], ⟨26, true, (51257/250000)⟩⟩]
def state13 : List Endpoint := [⟨26, true, (51257/250000)⟩, ⟨147, true, (8749/62500)⟩, ⟨149, true, (13421/125000)⟩, ⟨139, true, (26053/250000)⟩, ⟨129, true, (98901/1000000)⟩, ⟨469, true, (147027/1000000)⟩, ⟨146, true, (141541/1000000)⟩, ⟨358, true, (100499/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨26, true, (51257/250000)⟩, ⟨147, true, (8749/62500)⟩, ⟨149, true, (13421/125000)⟩, ⟨129, true, (98901/1000000)⟩, ⟨469, true, (147027/1000000)⟩, ⟨358, true, (100499/1000000)⟩, ⟨138, true, (113093/1000000)⟩, ⟨234, true, (54313/500000)⟩, ⟨235, true, (56491/500000)⟩, ⟨127, true, (27461/250000)⟩, ⟨29, true, (58747/500000)⟩, ⟨247, true, (324553/1000000)⟩, ⟨16, true, (310799/1000000)⟩, ⟨14, true, (71229/200000)⟩, ⟨45, true, (317321/1000000)⟩, ⟨249, true, (139987/200000)⟩, ⟨236, true, (96219/1000000)⟩, ⟨267, true, (138553/1000000)⟩, ⟨17, true, (124799/1000000)⟩, ⟨479, true, (10027/50000)⟩, ⟨56, false, (587641/1000000)⟩, ⟨457, true, (131321/1000000)⟩, ⟨179, true, (47471/500000)⟩, ⟨24, true, (77497/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 39, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [8, 4, 49, 15, 16, 46, 29], ⟨256, true, (5487/50000)⟩⟩, ⟨.polynomial 17, [3, 18, 4, 46, 16, 43, 34], ⟨679, true, (25433/250000)⟩⟩, ⟨.polynomial 41, [25, 24, 15, 56, 67, 21, 35], ⟨79, true, (101039/1000000)⟩⟩, ⟨.polynomial 18, [3, 66, 59], ⟨24, true, (97757/250000)⟩⟩, ⟨.polynomial 19, [66, 22, 5], ⟨14, true, (357783/1000000)⟩⟩, ⟨.polynomial 20, [67, 2, 24], ⟨49, true, (394579/1000000)⟩⟩, ⟨.polynomial 23, [15, 23, 48], ⟨126, true, (341397/1000000)⟩⟩, ⟨.polynomial 40, [19, 27], ⟨15, true, (132267/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (132267/1000000)⟩, ⟨126, true, (341397/1000000)⟩, ⟨49, true, (394579/1000000)⟩, ⟨14, true, (357783/1000000)⟩, ⟨24, true, (97757/250000)⟩, ⟨79, true, (101039/1000000)⟩, ⟨679, true, (25433/250000)⟩, ⟨256, true, (5487/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [15], ⟨123, true, (54313/500000)⟩⟩, ⟨.polynomial 26, [1], ⟨13, true, (132267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 66, 73, 10, 20, 42], ⟨269, false, (312193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [51, 67, 74, 11, 1, 2, 41], ⟨136, false, (303877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [52, 68, 75, 12, 7, 69], ⟨146, true, (70881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 69, 76, 13, 7, 28], ⟨469, true, (147521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [51, 35, 75, 76, 80, 21, 22], ⟨237, true, (49011/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 36, 76, 77, 75, 17, 58], ⟨179, true, (47513/500000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (47513/500000)⟩, ⟨237, true, (49011/500000)⟩, ⟨469, true, (147521/1000000)⟩, ⟨146, true, (70881/500000)⟩, ⟨136, false, (303877/500000)⟩, ⟨269, false, (312193/500000)⟩, ⟨13, true, (132267/1000000)⟩, ⟨123, true, (54313/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [41, 58, 75, 34, 30, 64, 63], ⟨457, true, (131951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [51, 64, 16, 73, 56, 54], ⟨56, false, (587587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 5, 11, 74, 76, 69, 24], ⟨368, true, (95131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [51, 38, 73, 30, 76, 22], ⟨127, true, (55129/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [44, 62, 37, 0, 35, 22, 6], ⟨479, true, (202217/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 19, 75, 38, 86, 33, 81], ⟨17, true, (392/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [53, 69, 71, 74, 7, 33, 77], ⟨267, true, (139989/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [50, 64, 67, 68, 30, 8, 81], ⟨236, true, (48127/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (48127/500000)⟩, ⟨267, true, (139989/1000000)⟩, ⟨17, true, (392/3125)⟩, ⟨479, true, (202217/1000000)⟩, ⟨127, true, (55129/500000)⟩, ⟨368, true, (95131/1000000)⟩, ⟨56, false, (587587/1000000)⟩, ⟨457, true, (131951/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [69, 22], ⟨249, true, (350791/500000)⟩⟩, ⟨.polynomial 30, [87, 86, 8], ⟨45, true, (317951/1000000)⟩⟩, ⟨.polynomial 31, [88, 4, 27], ⟨14, true, (44803/125000)⟩⟩, ⟨.polynomial 32, [89, 24, 6], ⟨49, true, (12383/31250)⟩⟩, ⟨.polynomial 33, [6, 87, 70], ⟨16, true, (3893/12500)⟩⟩, ⟨.polynomial 34, [85, 6, 74], ⟨247, true, (325989/1000000)⟩⟩, ⟨.polynomial 4, [26, 33, 95, 5, 63], ⟨29, true, (118563/1000000)⟩⟩, ⟨.polynomial 5, [88, 85, 1, 34, 63], ⟨127, true, (5521/50000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (5521/50000)⟩, ⟨29, true, (118563/1000000)⟩, ⟨247, true, (325989/1000000)⟩, ⟨16, true, (3893/12500)⟩, ⟨49, true, (12383/31250)⟩, ⟨14, true, (44803/125000)⟩, ⟨45, true, (317951/1000000)⟩, ⟨249, true, (350791/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, true, (5521/50000)⟩, ⟨29, true, (118563/1000000)⟩, ⟨247, true, (325989/1000000)⟩, ⟨16, true, (3893/12500)⟩, ⟨49, true, (12383/31250)⟩, ⟨14, true, (44803/125000)⟩, ⟨45, true, (317951/1000000)⟩, ⟨249, true, (350791/500000)⟩, ⟨236, true, (48127/500000)⟩, ⟨267, true, (139989/1000000)⟩, ⟨17, true, (392/3125)⟩, ⟨479, true, (202217/1000000)⟩, ⟨368, true, (95131/1000000)⟩, ⟨56, false, (587587/1000000)⟩, ⟨457, true, (131951/1000000)⟩, ⟨179, true, (47513/500000)⟩, ⟨136, false, (303877/500000)⟩, ⟨269, false, (312193/500000)⟩, ⟨13, true, (132267/1000000)⟩, ⟨123, true, (54313/500000)⟩, ⟨24, true, (97757/250000)⟩, ⟨149, true, (13421/125000)⟩, ⟨358, true, (100499/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 22, 23, 28, 34, 37, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [65, 22, 63, 57, 37], ⟨235, true, (11307/100000)⟩⟩, ⟨.polynomial 7, [20, 51, 58, 53, 28], ⟨234, true, (108631/1000000)⟩⟩, ⟨.polynomial 7, [21, 52, 59, 54, 36], ⟨138, true, (113099/1000000)⟩⟩, ⟨.polynomial 35, [52, 15, 51, 0, 19], ⟨358, true, (20109/200000)⟩⟩, ⟨.polynomial 8, [9, 59, 66, 60, 43], ⟨146, true, (17731/125000)⟩⟩, ⟨.polynomial 9, [67, 12, 9, 60, 44], ⟨469, true, (147969/1000000)⟩⟩, ⟨.polynomial 10, [70, 27, 65, 62, 41], ⟨129, true, (3959/40000)⟩⟩, ⟨.polynomial 37, [25, 28, 66, 59, 42], ⟨139, true, (52287/500000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (52287/500000)⟩, ⟨129, true, (3959/40000)⟩, ⟨469, true, (147969/1000000)⟩, ⟨146, true, (17731/125000)⟩, ⟨358, true, (20109/200000)⟩, ⟨138, true, (113099/1000000)⟩, ⟨234, true, (108631/1000000)⟩, ⟨235, true, (11307/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [60, 50, 0, 55, 33], ⟨149, true, (10743/100000)⟩⟩, ⟨.polynomial 12, [4, 62, 50, 16, 53, 2, 26], ⟨147, true, (140367/1000000)⟩⟩, ⟨.polynomial 13, [30, 58, 65, 73, 72, 9, 40], ⟨26, true, (205749/1000000)⟩⟩, ⟨.polynomial 15, [10, 5, 59, 18, 19, 56, 39], ⟨256, true, (55037/500000)⟩⟩, ⟨.polynomial 17, [3, 21, 5, 56, 19, 53, 44], ⟨679, true, (1021/10000)⟩⟩, ⟨.polynomial 41, [33, 28, 18, 66, 77, 24, 45], ⟨79, true, (2547/25000)⟩⟩, ⟨.polynomial 18, [3, 76, 69], ⟨24, true, (391749/1000000)⟩⟩, ⟨.polynomial 19, [76, 25, 5], ⟨14, true, (358807/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (358807/1000000)⟩, ⟨24, true, (391749/1000000)⟩, ⟨79, true, (2547/25000)⟩, ⟨679, true, (1021/10000)⟩, ⟨256, true, (55037/500000)⟩, ⟨26, true, (205749/1000000)⟩, ⟨147, true, (140367/1000000)⟩, ⟨149, true, (10743/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [77, 2, 27], ⟨49, true, (397097/1000000)⟩⟩, ⟨.polynomial 23, [17, 26, 58], ⟨126, true, (343409/1000000)⟩⟩, ⟨.polynomial 40, [21, 31], ⟨15, true, (33139/250000)⟩⟩, ⟨.polynomial 25, [17], ⟨123, true, (108631/1000000)⟩⟩, ⟨.polynomial 26, [1], ⟨13, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [60, 76, 83, 10, 22, 52], ⟨269, false, (312121/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [61, 77, 84, 11, 1, 2, 51], ⟨136, false, (303857/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [62, 78, 85, 12, 7, 79], ⟨146, true, (1419/10000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (1419/10000)⟩, ⟨136, false, (303857/500000)⟩, ⟨269, false, (312121/500000)⟩, ⟨13, true, (33139/250000)⟩, ⟨123, true, (108631/1000000)⟩, ⟨15, true, (33139/250000)⟩, ⟨126, true, (343409/1000000)⟩, ⟨49, true, (397097/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [63, 79, 86, 13, 7, 31], ⟨469, true, (74041/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [61, 39, 85, 86, 90, 23, 24], ⟨237, true, (19607/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [50, 67, 84, 36, 32, 73, 72], ⟨457, true, (132047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [60, 73, 15, 82, 65, 63], ⟨56, false, (146893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 4, 10, 83, 85, 78, 25], ⟨368, true, (23783/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [60, 40, 82, 31, 85, 22], ⟨127, true, (110447/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [53, 71, 39, 0, 37, 21, 5], ⟨479, true, (101307/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 18, 84, 40, 95, 34, 90], ⟨17, true, (125543/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (125543/1000000)⟩, ⟨479, true, (101307/500000)⟩, ⟨127, true, (110447/1000000)⟩, ⟨368, true, (23783/250000)⟩, ⟨56, false, (146893/250000)⟩, ⟨457, true, (132047/1000000)⟩, ⟨237, true, (19607/200000)⟩, ⟨469, true, (74041/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (125543/1000000)⟩, ⟨479, true, (101307/500000)⟩, ⟨368, true, (23783/250000)⟩, ⟨56, false, (146893/250000)⟩, ⟨457, true, (132047/1000000)⟩, ⟨237, true, (19607/200000)⟩, ⟨136, false, (303857/500000)⟩, ⟨269, false, (312121/500000)⟩, ⟨13, true, (33139/250000)⟩, ⟨123, true, (108631/1000000)⟩, ⟨24, true, (391749/1000000)⟩, ⟨79, true, (2547/25000)⟩, ⟨679, true, (1021/10000)⟩, ⟨147, true, (140367/1000000)⟩, ⟨149, true, (10743/100000)⟩, ⟨129, true, (3959/40000)⟩, ⟨358, true, (20109/200000)⟩, ⟨138, true, (113099/1000000)⟩, ⟨234, true, (108631/1000000)⟩, ⟨247, true, (325989/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨138, false, (43117407029661/62750000000000)⟩, ⟨349, false, (26021617691/31500500000)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265889/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 22, 23, 25, 28, 29, 30, 34, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [24, 39, 41, 44, 5, 19, 47], ⟨267, true, (140277/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [22, 34, 37, 38, 19, 6, 51], ⟨236, true, (96257/1000000)⟩⟩, ⟨.polynomial 29, [39, 14], ⟨249, true, (14039/20000)⟩⟩, ⟨.polynomial 31, [57, 3, 16], ⟨14, true, (35891/100000)⟩⟩, ⟨.polynomial 32, [58, 15, 5], ⟨49, true, (198747/500000)⟩⟩, ⟨.polynomial 33, [5, 56, 39], ⟨16, true, (311543/1000000)⟩⟩, ⟨.polynomial 34, [54, 5, 43], ⟨247, true, (326277/1000000)⟩⟩, ⟨.polynomial 4, [17, 22, 64, 4, 33], ⟨29, true, (29679/250000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (29679/250000)⟩, ⟨247, true, (326277/1000000)⟩, ⟨16, true, (311543/1000000)⟩, ⟨49, true, (198747/500000)⟩, ⟨14, true, (35891/100000)⟩, ⟨249, true, (14039/20000)⟩, ⟨236, true, (96257/1000000)⟩, ⟨267, true, (140277/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [66, 24, 64, 58, 38], ⟨235, true, (56539/500000)⟩⟩, ⟨.polynomial 7, [18, 52, 59, 54, 31], ⟨234, true, (13579/125000)⟩⟩, ⟨.polynomial 35, [52, 12, 51, 27, 16], ⟨358, true, (12569/125000)⟩⟩, ⟨.polynomial 8, [7, 59, 66, 60, 43], ⟨146, true, (141913/1000000)⟩⟩, ⟨.polynomial 9, [67, 9, 7, 60, 44], ⟨469, true, (29637/200000)⟩⟩, ⟨.polynomial 10, [70, 27, 65, 62, 41], ⟨129, true, (49491/500000)⟩⟩, ⟨.polynomial 37, [22, 28, 66, 59, 42], ⟨139, true, (52313/500000)⟩⟩, ⟨.polynomial 38, [60, 50, 0, 55, 35], ⟨149, true, (107439/1000000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (107439/1000000)⟩, ⟨139, true, (52313/500000)⟩, ⟨129, true, (49491/500000)⟩, ⟨469, true, (29637/200000)⟩, ⟨146, true, (141913/1000000)⟩, ⟨358, true, (12569/125000)⟩, ⟨234, true, (13579/125000)⟩, ⟨235, true, (56539/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [4, 62, 50, 13, 53, 2, 23], ⟨147, true, (28093/200000)⟩⟩, ⟨.polynomial 13, [27, 58, 65, 73, 72, 8, 41], ⟨26, true, (102947/500000)⟩⟩, ⟨.polynomial 15, [9, 5, 59, 15, 16, 56, 41], ⟨256, true, (110147/1000000)⟩⟩, ⟨.polynomial 17, [3, 18, 5, 56, 16, 53, 45], ⟨679, true, (102177/1000000)⟩⟩, ⟨.polynomial 18, [2, 75, 68], ⟨24, true, (195947/500000)⟩⟩, ⟨.polynomial 40, [15, 24], ⟨15, true, (33151/250000)⟩⟩, ⟨.polynomial 26, [0], ⟨13, true, (33151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 71, 78, 5, 15, 48], ⟨269, false, (624221/1000000)⟩⟩]
def state24 : List Endpoint := [⟨269, false, (624221/1000000)⟩, ⟨13, true, (33151/250000)⟩, ⟨15, true, (33151/250000)⟩, ⟨24, true, (195947/500000)⟩, ⟨679, true, (102177/1000000)⟩, ⟨256, true, (110147/1000000)⟩, ⟨26, true, (102947/500000)⟩, ⟨147, true, (28093/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨269, false, (624221/1000000)⟩, ⟨13, true, (33151/250000)⟩, ⟨24, true, (195947/500000)⟩, ⟨679, true, (102177/1000000)⟩, ⟨256, true, (110147/1000000)⟩, ⟨147, true, (28093/200000)⟩, ⟨149, true, (107439/1000000)⟩, ⟨129, true, (49491/500000)⟩, ⟨358, true, (12569/125000)⟩, ⟨234, true, (13579/125000)⟩, ⟨235, true, (56539/500000)⟩, ⟨247, true, (326277/1000000)⟩, ⟨16, true, (311543/1000000)⟩, ⟨267, true, (140277/1000000)⟩, ⟨457, true, (132047/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (26106353/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 4, 5, 7, 8, 10, 13, 14, 15, 17, 18, 23, 28, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [21, 14, 41, 42, 46, 9, 10], ⟨237, true, (24509/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [20, 29, 5, 37, 24, 22], ⟨56, false, (36723/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 5, 36, 15, 47, 14, 42], ⟨17, true, (125559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [19, 31, 33, 35, 2, 14, 38], ⟨267, true, (70167/500000)⟩⟩, ⟨.polynomial 29, [31, 7], ⟨249, true, (702027/1000000)⟩⟩, ⟨.polynomial 31, [47, 2, 10], ⟨14, true, (22439/62500)⟩⟩, ⟨.polynomial 33, [3, 45, 31], ⟨16, true, (311559/1000000)⟩⟩, ⟨.polynomial 34, [43, 3, 34], ⟨247, true, (163167/500000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (163167/500000)⟩, ⟨16, true, (311559/1000000)⟩, ⟨14, true, (22439/62500)⟩, ⟨249, true, (702027/1000000)⟩, ⟨267, true, (70167/500000)⟩, ⟨17, true, (125559/1000000)⟩, ⟨56, false, (36723/62500)⟩, ⟨237, true, (24509/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 4, [10, 15, 53, 3, 26], ⟨29, true, (14843/125000)⟩⟩, ⟨.polynomial 6, [55, 17, 53, 47, 31], ⟨235, true, (113079/1000000)⟩⟩, ⟨.polynomial 8, [4, 46, 53, 47, 34], ⟨146, true, (141929/1000000)⟩⟩, ⟨.polynomial 10, [56, 17, 51, 48, 31], ⟨129, true, (12373/125000)⟩⟩, ⟨.polynomial 37, [13, 18, 52, 45, 32], ⟨139, true, (52317/500000)⟩⟩, ⟨.polynomial 38, [46, 39, 0, 42, 28], ⟨149, true, (1343/12500)⟩⟩, ⟨.polynomial 12, [3, 48, 39, 9, 41, 2, 14], ⟨147, true, (35121/250000)⟩⟩, ⟨.polynomial 13, [17, 45, 51, 59, 58, 5, 31], ⟨26, true, (205923/1000000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (205923/1000000)⟩, ⟨147, true, (35121/250000)⟩, ⟨149, true, (1343/12500)⟩, ⟨139, true, (52317/500000)⟩, ⟨129, true, (12373/125000)⟩, ⟨146, true, (141929/1000000)⟩, ⟨235, true, (113079/1000000)⟩, ⟨29, true, (14843/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 17, [2, 12, 4, 43, 11, 41, 34], ⟨679, true, (6387/62500)⟩⟩, ⟨.polynomial 18, [1, 60, 53], ⟨24, true, (391923/1000000)⟩⟩, ⟨.polynomial 40, [11, 16], ⟨15, true, (33153/250000)⟩⟩, ⟨.polynomial 26, [0], ⟨13, true, (33153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [44, 56, 63, 4, 11, 37], ⟨269, false, (312109/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 4, 55, 17, 66, 14, 61], ⟨17, true, (62781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [38, 50, 52, 54, 21, 14, 57], ⟨267, true, (28069/200000)⟩⟩, ⟨.polynomial 29, [50, 6], ⟨249, true, (351021/500000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (351021/500000)⟩, ⟨267, true, (28069/200000)⟩, ⟨17, true, (62781/500000)⟩, ⟨269, false, (312109/500000)⟩, ⟨13, true, (33153/250000)⟩, ⟨15, true, (33153/250000)⟩, ⟨24, true, (391923/1000000)⟩, ⟨679, true, (6387/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨249, true, (351021/500000)⟩, ⟨267, true, (28069/200000)⟩, ⟨17, true, (62781/500000)⟩, ⟨13, true, (33153/250000)⟩, ⟨24, true, (391923/1000000)⟩, ⟨147, true, (35121/250000)⟩, ⟨149, true, (1343/12500)⟩, ⟨129, true, (12373/125000)⟩, ⟨235, true, (113079/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (234111/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265889/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 6, 9, 10, 12, 14, 39, 40, 41, 42, 44, 48, 49, 50, 51, 53, 54, 55, 57, 58, 60, 61, 64, 66, 67, 68, 69] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [26, 2, 5], ⟨14, true, (179523/500000)⟩⟩, ⟨.polynomial 4, [5, 8, 30, 1, 13], ⟨29, true, (19/160)⟩⟩, ⟨.polynomial 8, [1, 25, 29, 26, 16], ⟨146, true, (35483/250000)⟩⟩, ⟨.polynomial 37, [6, 9, 28, 24, 16], ⟨139, true, (26159/250000)⟩⟩, ⟨.polynomial 38, [25, 20, 0, 22, 13], ⟨149, true, (107441/1000000)⟩⟩, ⟨.polynomial 13, [9, 24, 28, 33, 32, 13, 15], ⟨26, true, (205929/1000000)⟩⟩, ⟨.polynomial 17, [1, 7, 13, 23, 6, 21, 18], ⟨679, true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [21, 30, 34, 1, 5, 18], ⟨269, false, (624217/1000000)⟩⟩]
def state28 : List Endpoint := [⟨269, false, (624217/1000000)⟩, ⟨679, true, (25549/250000)⟩, ⟨26, true, (205929/1000000)⟩, ⟨149, true, (107441/1000000)⟩, ⟨139, true, (26159/250000)⟩, ⟨146, true, (35483/250000)⟩, ⟨29, true, (19/160)⟩, ⟨14, true, (179523/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [25, 1], ⟨249, true, (351023/500000)⟩⟩, ⟨.polynomial 12, [6, 31, 24, 0, 26, 16, 1], ⟨147, true, (17561/125000)⟩⟩, ⟨.polynomial 19, [36, 12, 0], ⟨14, true, (7181/20000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (7181/20000)⟩, ⟨147, true, (17561/125000)⟩, ⟨249, true, (351023/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-7181/20000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-351023/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35483/250000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation10
def factor10 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (7181/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((7181/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (351023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((351023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (35483/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35483/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation10.terms (by simpa [CoordinateRelation10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(103489/200000)), ((31/251),(31657/55000)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313653/500000),(220/251)), ((283069/1000000),(734563/1000000)), ((43301/200000),(629483/1000000)), ((305583/1000000),(147067/200000)), ((706031/1000000),1), ((31/251),(260199/500000)), ((31/251),(450001/1000000)), ((28821/40000),1)]

def box0 : Box := [((31/251),(103489/200000)), ((31/251),(31657/55000)), ((265889/500000),(220/251)), ((133329/250000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((124481/200000),(220/251)), ((6949/25000),(734563/1000000)), ((43301/200000),(629483/1000000)), ((305231/1000000),(147067/200000)), ((703859/1000000),1), ((31/251),(260199/500000)), ((31/251),(451553/1000000)), ((28821/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(103489/200000)⟩, ⟨1,12,false,(451553/1000000)⟩, ⟨1,13,true,(28821/40000)⟩, ⟨2,10,true,(703859/1000000)⟩, ⟨3,3,true,(133329/250000)⟩, ⟨4,7,false,(734563/1000000)⟩, ⟨5,9,true,(305231/1000000)⟩, ⟨6,7,true,(6949/25000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(103489/200000)), ((31/251),(31657/55000)), ((133329/250000),(220/251)), ((267153/500000),(220/251)), ((133329/250000),(220/251)), ((133329/250000),(220/251)), ((312389/500000),(220/251)), ((6949/25000),(734563/1000000)), ((43301/200000),(629483/1000000)), ((152723/500000),(147067/200000)), ((35259/50000),1), ((31/251),(260199/500000)), ((31/251),(450607/1000000)), ((28821/40000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(312389/500000)⟩, ⟨8,5,true,(133329/250000)⟩, ⟨9,4,true,(133329/250000)⟩, ⟨10,2,true,(133329/250000)⟩, ⟨1,12,false,(450607/1000000)⟩, ⟨2,10,true,(35259/50000)⟩, ⟨3,3,true,(267153/500000)⟩, ⟨5,9,true,(152723/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(103489/200000)), ((31/251),(31657/55000)), ((267153/500000),(220/251)), ((26747/50000),(220/251)), ((267153/500000),(220/251)), ((267153/500000),(220/251)), ((156579/250000),(220/251)), ((281057/1000000),(734563/1000000)), ((43301/200000),(629483/1000000)), ((152723/500000),(147067/200000)), ((706031/1000000),1), ((31/251),(260199/500000)), ((31/251),(450001/1000000)), ((28821/40000),1)]
def cutGroup2 : List Cut := [⟨6,7,true,(281057/1000000)⟩, ⟨7,6,true,(156579/250000)⟩, ⟨8,5,true,(267153/500000)⟩, ⟨9,4,true,(267153/500000)⟩, ⟨10,2,true,(267153/500000)⟩, ⟨1,12,false,(450001/1000000)⟩, ⟨2,10,true,(706031/1000000)⟩, ⟨3,3,true,(26747/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨5,9,true,(305583/1000000)⟩, ⟨6,7,true,(283069/1000000)⟩, ⟨7,6,true,(313653/500000)⟩, ⟨8,5,true,(26747/50000)⟩, ⟨9,4,true,(26747/50000)⟩, ⟨10,2,true,(26747/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact coordinate_bounds p hbox hs hstate29


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpm
