module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRmppmp

/-! The scalar contradiction of the HA/CR route Rmppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmppm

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,9,0) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (7,0,4) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((25027101/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((852292258657/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6179221/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((178264973089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-519/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((6061/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2667413985241/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-83618832089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht9 (by rfl)
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,9,0) true) :: tb17
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (159871509/251000000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (159871509/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((159871509/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142902349/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142902349/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52484861599/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52484861599/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6036568701599/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6036568701599/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (171572834129159/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171572834129159/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,1,6,8⟩
def clause : Clause := [[(-1,[12, 68]), (1,[26, 18]), (-1,[28, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(-1,[124, 278]), (-1,[247, 128]), (1,[248, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,6,7⟩
def clause : Clause := [[(1,[12, 167]), (-1,[16, 127]), (-1,[17, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 5 6 7
def clause : Clause := [[(-1,[56, 127]), (1,[567, 12]), (-1,[67, 125]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (5,4,8,3,6) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (-1,[46]), (1,[26]), (1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(-1,[123]), (-1,[126]), (1,[236]), (1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,2,4,5,8⟩
def clause : Clause := [[(1,[24, 58]), (-1,[25, 48]), (-1,[28, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,2,4,7⟩
def clause : Clause := [[(1,[28, 478]), (-1,[48, 278]), (-1,[78, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(-1,[245, 78]), (-1,[458, 27]), (1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,2,5,6,8⟩
def clause : Clause := [[(-1,[25, 68]), (1,[26, 58]), (-1,[28, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨8,2,4,6,7⟩
def clause : Clause := [[(-1,[248, 678]), (1,[268, 478]), (-1,[278, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(1,[245, 68]), (-1,[458, 26]), (-1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(1,[26]), (-1,[68]), (-1,[28]), (1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(1,[25, 16]), (-1,[12, 56]), (-1,[26, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 5 4 1 6 8
def clause : Clause := [[(1,[146, 58]), (-1,[168, 45]), (-1,[468, 15]), (-1,[148, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [[(-1,[15, 268]), (-1,[158, 26]), (1,[18, 256]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 6 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 47, 35], ⟨26, false, (168153/1000000)⟩⟩, ⟨.polynomial 1, [14, 51, 50], ⟨456, false, (475361/1000000)⟩⟩, ⟨.polynomial 2, [14, 52, 49], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [62, 47, 59, 50, 2], ⟨18, true, (308611/1000000)⟩⟩, ⟨.polynomial 4, [59, 53, 58, 54, 17], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 5, [65, 44, 64, 47, 26], ⟨123, true, (184203/1000000)⟩⟩, ⟨.polynomial 6, [65, 43, 62, 45, 27], ⟨128, true, (40873/125000)⟩⟩, ⟨.polynomial 7, [46, 40, 45, 0, 12], ⟨127, true, (15089/125000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (15089/125000)⟩, ⟨128, true, (40873/125000)⟩, ⟨123, true, (184203/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨18, true, (308611/1000000)⟩, ⟨146, false, (566989/1000000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨26, false, (168153/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 36, 2, 40, 9], ⟨235, true, (194557/1000000)⟩⟩, ⟨.polynomial 9, [40, 33, 38, 34, 11], ⟨148, true, (25831/200000)⟩⟩, ⟨.polynomial 10, [63, 45, 57, 4, 29], ⟨136, true, (30409/250000)⟩⟩, ⟨.polynomial 11, [62, 46, 58, 50, 30], ⟨146, true, (53089/250000)⟩⟩, ⟨.polynomial 12, [59, 4, 58, 47, 31], ⟨167, true, (104963/1000000)⟩⟩, ⟨.polynomial 13, [60, 47, 57, 48, 12], ⟨168, true, (205741/1000000)⟩⟩, ⟨.polynomial 14, [53, 57, 4, 71, 51, 60, 17], ⟨47, true, (165741/1000000)⟩⟩, ⟨.polynomial 15, [9, 58, 42, 71, 56, 11, 29], ⟨127, true, (5043/40000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (5043/40000)⟩, ⟨47, true, (165741/1000000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨167, true, (104963/1000000)⟩, ⟨146, true, (53089/250000)⟩, ⟨136, true, (30409/250000)⟩, ⟨148, true, (25831/200000)⟩, ⟨235, true, (194557/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 51, 65, 55, 66, 52, 35], ⟨456, true, (150641/500000)⟩⟩, ⟨.polynomial 17, [66, 1, 62, 53, 65, 52, 36], ⟨567, true, (97649/500000)⟩⟩, ⟨.polynomial 18, [53, 72, 65, 9, 76, 46, 37], ⟨356, true, (41159/125000)⟩⟩, ⟨.polynomial 19, [52, 72, 62, 13, 75, 46, 19], ⟨27, true, (25009/250000)⟩⟩, ⟨.polynomial 20, [79, 46, 16, 61, 76, 47, 23], ⟨37, true, (48011/500000)⟩⟩, ⟨.polynomial 21, [60, 64, 72, 54, 80, 44, 42], ⟨178, true, (146599/1000000)⟩⟩, ⟨.polynomial 22, [2, 65, 55], ⟨28, true, (71509/250000)⟩⟩, ⟨.polynomial 23, [2, 8, 53], ⟨34, true, (354763/1000000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (354763/1000000)⟩, ⟨28, true, (71509/250000)⟩, ⟨178, true, (146599/1000000)⟩, ⟨37, true, (48011/500000)⟩, ⟨27, true, (25009/250000)⟩, ⟨356, true, (41159/125000)⟩, ⟨567, true, (97649/500000)⟩, ⟨456, true, (150641/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 73, 5], ⟨35, true, (544373/1000000)⟩⟩, ⟨.polynomial 25, [20, 72, 14], ⟨13, true, (336737/1000000)⟩⟩, ⟨.polynomial 26, [76, 75, 9], ⟨45, true, (243641/500000)⟩⟩, ⟨.polynomial 27, [77, 74, 15], ⟨14, true, (99589/250000)⟩⟩, ⟨.polynomial 28, [75, 73, 15], ⟨17, true, (290963/1000000)⟩⟩, ⟨.polynomial 29, [88, 39], ⟨27, true, (105289/1000000)⟩⟩, ⟨.polynomial 30, [1, 49], ⟨127, true, (95117/500000)⟩⟩, ⟨.polynomial 31, [14, 28], ⟨145, true, (134299/1000000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (134299/1000000)⟩, ⟨127, true, (95117/500000)⟩, ⟨27, true, (105289/1000000)⟩, ⟨17, true, (290963/1000000)⟩, ⟨14, true, (99589/250000)⟩, ⟨45, true, (243641/500000)⟩, ⟨13, true, (336737/1000000)⟩, ⟨35, true, (544373/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨145, true, (134299/1000000)⟩, ⟨127, true, (95117/500000)⟩, ⟨27, true, (105289/1000000)⟩, ⟨14, true, (99589/250000)⟩, ⟨45, true, (243641/500000)⟩, ⟨13, true, (336737/1000000)⟩, ⟨35, true, (544373/1000000)⟩, ⟨34, true, (354763/1000000)⟩, ⟨28, true, (71509/250000)⟩, ⟨178, true, (146599/1000000)⟩, ⟨567, true, (97649/500000)⟩, ⟨456, true, (150641/500000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨235, true, (194557/1000000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 23, 30, 32, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 77, 79, 81, 82, 90, 91, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [49], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 33, [57], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 34, [2], ⟨134, false, (865701/1000000)⟩⟩, ⟨.polynomial 35, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, true⟩, [35, 48, 57, 60, 1, 25], ⟨236, false, (5918/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [36, 49, 58, 61, 13, 55, 46], ⟨346, true, (364721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [37, 50, 59, 62, 13, 20, 45], ⟨356, true, (187209/500000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (187209/500000)⟩, ⟨346, true, (364721/1000000)⟩, ⟨236, false, (5918/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (865701/1000000)⟩, ⟨15, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [38, 51, 60, 63, 13, 7], ⟨136, true, (161691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [39, 52, 61, 64, 12, 55], ⟨146, true, (121849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,5, false⟩, [39, 52, 60, 12, 41, 33], ⟨57, false, (695261/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [36, 22, 64, 65, 18, 17], ⟨36, true, (25287/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [37, 23, 65, 66, 15, 10], ⟨16, true, (95249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [38, 24, 66, 67, 40, 54], ⟨356, false, (612623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, true⟩, [39, 25, 67, 68, 40, 54, 52], ⟨136, false, (81353/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [40, 26, 68, 69, 39, 15], ⟨146, false, (261167/500000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (261167/500000)⟩, ⟨136, false, (81353/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨16, true, (95249/1000000)⟩, ⟨36, true, (25287/200000)⟩, ⟨57, false, (695261/1000000)⟩, ⟨146, true, (121849/500000)⟩, ⟨136, true, (161691/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [41, 27, 69, 70, 39, 51], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [41, 7, 4, 71, 74, 66, 16], ⟨236, true, (279/2000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,4, true⟩, [7, 28, 69, 71, 50, 37, 63], ⟨246, false, (581433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 58, 64, 67, 74, 7, 73], ⟨67, true, (97711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,6, false⟩, [38, 54, 62, 65, 63, 10, 32], ⟨167, true, (130121/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [36, 30, 57, 58, 78, 77, 29], ⟨27, true, (144087/1000000)⟩⟩, ⟨.polynomial 37, [26, 53], ⟨245, true, (249277/1000000)⟩⟩, ⟨.polynomial 38, [34, 9], ⟨345, true, (158257/1000000)⟩⟩]
def state6 : List Endpoint := [⟨345, true, (158257/1000000)⟩, ⟨245, true, (249277/1000000)⟩, ⟨27, true, (144087/1000000)⟩, ⟨167, true, (130121/1000000)⟩, ⟨67, true, (97711/1000000)⟩, ⟨246, false, (581433/1000000)⟩, ⟨236, true, (279/2000)⟩, ⟨568, false, (616913/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [79, 11, 67], ⟨12, true, (281249/1000000)⟩⟩, ⟨.polynomial 0, [55, 12, 68], ⟨26, false, (10369/62500)⟩⟩, ⟨.polynomial 39, [4, 76, 68], ⟨28, true, (330087/1000000)⟩⟩, ⟨.polynomial 40, [15, 80, 19], ⟨35, true, (593853/1000000)⟩⟩, ⟨.polynomial 41, [16, 15, 19], ⟨13, true, (3067/8000)⟩⟩, ⟨.polynomial 2, [83, 16, 19], ⟨14, true, (431947/1000000)⟩⟩, ⟨.polynomial 42, [17, 10, 9], ⟨17, true, (323081/1000000)⟩⟩, ⟨.polynomial 43, [32, 73, 40], ⟨128, true, (429833/1000000)⟩⟩]
def state7 : List Endpoint := [⟨128, true, (429833/1000000)⟩, ⟨17, true, (323081/1000000)⟩, ⟨14, true, (431947/1000000)⟩, ⟨13, true, (3067/8000)⟩, ⟨35, true, (593853/1000000)⟩, ⟨28, true, (330087/1000000)⟩, ⟨26, false, (10369/62500)⟩, ⟨12, true, (281249/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [2, 85, 86, 30, 57], ⟨16, true, (24993/250000)⟩⟩, ⟨.polynomial 6, [8, 77, 6, 79, 49], ⟨24, true, (60359/200000)⟩⟩, ⟨.polynomial 8, [83, 72, 33, 10, 31], ⟨235, true, (110853/500000)⟩⟩, ⟨.polynomial 45, [1, 70, 39, 79, 54], ⟨48, true, (248001/1000000)⟩⟩, ⟨.polynomial 46, [11, 74, 34, 35, 62], ⟨125, true, (343657/1000000)⟩⟩, ⟨.polynomial 10, [8, 80, 4, 36, 67], ⟨136, true, (179431/1000000)⟩⟩, ⟨.polynomial 12, [5, 39, 7, 81, 68], ⟨167, true, (138541/1000000)⟩⟩, ⟨.polynomial 47, [93, 31, 92, 32, 53], ⟨36, true, (28921/200000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (28921/200000)⟩, ⟨167, true, (138541/1000000)⟩, ⟨136, true, (179431/1000000)⟩, ⟨125, true, (343657/1000000)⟩, ⟨48, true, (248001/1000000)⟩, ⟨235, true, (110853/500000)⟩, ⟨24, true, (60359/200000)⟩, ⟨16, true, (24993/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [84, 73, 8, 75, 57], ⟨148, true, (26293/200000)⟩⟩, ⟨.polynomial 49, [40, 94, 84, 13, 23, 39, 26], ⟨25, true, (369057/1000000)⟩⟩, ⟨.polynomial 50, [82, 95, 4, 46, 35, 40, 69], ⟨146, true, (272049/1000000)⟩⟩, ⟨.polynomial 14, [89, 93, 2, 21, 87, 12, 59], ⟨47, true, (47163/250000)⟩⟩, ⟨.polynomial 16, [48, 87, 97, 90, 98, 7, 74], ⟨456, true, (178647/500000)⟩⟩, ⟨.polynomial 51, [17, 88, 83, 100, 43, 27, 71], ⟨256, true, (27161/125000)⟩⟩, ⟨.polynomial 52, [22, 24, 50, 94, 18, 91, 74], ⟨257, true, (148063/1000000)⟩⟩, ⟨.polynomial 53, [18, 89, 84, 20, 16, 94, 63], ⟨37, true, (114851/1000000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (114851/1000000)⟩, ⟨257, true, (148063/1000000)⟩, ⟨256, true, (27161/125000)⟩, ⟨456, true, (178647/500000)⟩, ⟨47, true, (47163/250000)⟩, ⟨146, true, (272049/1000000)⟩, ⟨25, true, (369057/1000000)⟩, ⟨148, true, (26293/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨37, true, (114851/1000000)⟩, ⟨257, true, (148063/1000000)⟩, ⟨256, true, (27161/125000)⟩, ⟨456, true, (178647/500000)⟩, ⟨47, true, (47163/250000)⟩, ⟨146, true, (272049/1000000)⟩, ⟨25, true, (369057/1000000)⟩, ⟨36, true, (28921/200000)⟩, ⟨167, true, (138541/1000000)⟩, ⟨136, true, (179431/1000000)⟩, ⟨48, true, (248001/1000000)⟩, ⟨235, true, (110853/500000)⟩, ⟨16, true, (24993/250000)⟩, ⟨14, true, (431947/1000000)⟩, ⟨28, true, (330087/1000000)⟩, ⟨26, false, (10369/62500)⟩, ⟨12, true, (281249/1000000)⟩, ⟨345, true, (158257/1000000)⟩, ⟨245, true, (249277/1000000)⟩, ⟨67, true, (97711/1000000)⟩, ⟨246, false, (581433/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨146, false, (261167/500000)⟩, ⟨136, false, (81353/250000)⟩, ⟨356, true, (187209/500000)⟩, ⟨236, false, (5918/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨45, true, (243641/500000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 18, 21, 22, 23, 24, 25, 28, 29, 31, 32, 33, 40, 42, 43, 47, 52, 62, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [53, 60, 10, 2, 14, 3, 21], ⟨24, true, (40073/125000)⟩⟩, ⟨.polynomial 55, [19, 60, 29, 52, 7, 45, 43], ⟨578, true, (149017/1000000)⟩⟩, ⟨.polynomial 21, [57, 61, 15, 53, 18, 46, 44], ⟨178, true, (41879/250000)⟩⟩, ⟨.polynomial 56, [18, 64, 23], ⟨24, false, (654337/1000000)⟩⟩, ⟨.polynomial 57, [66, 64, 6], ⟨25, true, (50411/125000)⟩⟩, ⟨.polynomial 58, [67, 17, 57], ⟨12, true, (71493/250000)⟩⟩, ⟨.polynomial 23, [6, 10, 55], ⟨34, true, (396503/1000000)⟩⟩, ⟨.polynomial 24, [14, 67, 31], ⟨35, true, (612023/1000000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (612023/1000000)⟩, ⟨34, true, (396503/1000000)⟩, ⟨12, true, (71493/250000)⟩, ⟨25, true, (50411/125000)⟩, ⟨24, false, (654337/1000000)⟩, ⟨178, true, (41879/250000)⟩, ⟨578, true, (149017/1000000)⟩, ⟨24, true, (40073/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [15, 20, 17], ⟨13, true, (53001/125000)⟩⟩, ⟨.polynomial 26, [70, 69, 12], ⟨45, true, (271647/500000)⟩⟩, ⟨.polynomial 59, [0, 20, 36], ⟨58, true, (108459/200000)⟩⟩, ⟨.polynomial 59, [1, 46, 37], ⟨48, false, (582201/1000000)⟩⟩, ⟨.polynomial 27, [73, 24, 17], ⟨14, true, (465021/1000000)⟩⟩, ⟨.polynomial 28, [25, 32, 21], ⟨17, true, (10507/31250)⟩⟩, ⟨.polynomial 60, [39, 66, 37], ⟨123, false, (152791/250000)⟩⟩, ⟨.polynomial 61, [16, 66, 13], ⟨258, true, (1219/3125)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (1219/3125)⟩, ⟨123, false, (152791/250000)⟩, ⟨17, true, (10507/31250)⟩, ⟨14, true, (465021/1000000)⟩, ⟨48, false, (582201/1000000)⟩, ⟨58, true, (108459/200000)⟩, ⟨45, true, (271647/500000)⟩, ⟨13, true, (53001/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [2, 57], ⟨127, true, (109913/500000)⟩⟩, ⟨.polynomial 31, [20, 39], ⟨145, true, (174863/1000000)⟩⟩, ⟨.polynomial 32, [3], ⟨234, false, (152791/250000)⟩⟩, ⟨.polynomial 33, [13], ⟨15, true, (71493/250000)⟩⟩, ⟨.polynomial 34, [2], ⟨134, false, (825137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [62, 73, 33, 83, 14, 79, 71], ⟨346, true, (187841/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [63, 74, 34, 84, 14, 33, 70], ⟨356, true, (202537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [64, 75, 35, 85, 14, 50], ⟨136, true, (190101/1000000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (190101/1000000)⟩, ⟨356, true, (202537/500000)⟩, ⟨346, true, (187841/500000)⟩, ⟨134, false, (825137/1000000)⟩, ⟨15, true, (71493/250000)⟩, ⟨234, false, (152791/250000)⟩, ⟨145, true, (174863/1000000)⟩, ⟨127, true, (109913/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [65, 76, 36, 86, 13, 8, 67], ⟨568, true, (9113/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [66, 77, 37, 87, 11, 8], ⟨167, true, (30069/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [63, 29, 86, 87, 25, 21], ⟨26, true, (10179/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [64, 30, 87, 88, 14, 7], ⟨16, true, (26401/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 31, 88, 89, 38, 17], ⟨68, true, (11113/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [66, 32, 89, 90, 68, 46], ⟨356, false, (607737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [67, 33, 90, 91, 66, 12], ⟨146, false, (51663/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [67, 36, 3, 92, 94, 89, 58], ⟨236, true, (71029/500000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (71029/500000)⟩, ⟨146, false, (51663/100000)⟩, ⟨356, false, (607737/1000000)⟩, ⟨68, true, (11113/100000)⟩, ⟨16, true, (26401/250000)⟩, ⟨26, true, (10179/100000)⟩, ⟨167, true, (30069/200000)⟩, ⟨568, true, (9113/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (71029/500000)⟩, ⟨146, false, (51663/100000)⟩, ⟨356, false, (607737/1000000)⟩, ⟨68, true, (11113/100000)⟩, ⟨16, true, (26401/250000)⟩, ⟨26, true, (10179/100000)⟩, ⟨167, true, (30069/200000)⟩, ⟨568, true, (9113/25000)⟩, ⟨136, true, (190101/1000000)⟩, ⟨356, true, (202537/500000)⟩, ⟨346, true, (187841/500000)⟩, ⟨134, false, (825137/1000000)⟩, ⟨15, true, (71493/250000)⟩, ⟨234, false, (152791/250000)⟩, ⟨145, true, (174863/1000000)⟩, ⟨127, true, (109913/500000)⟩, ⟨48, false, (582201/1000000)⟩, ⟨45, true, (271647/500000)⟩, ⟨12, true, (71493/250000)⟩, ⟨24, false, (654337/1000000)⟩, ⟨178, true, (41879/250000)⟩, ⟨24, true, (40073/125000)⟩, ⟨256, true, (27161/125000)⟩, ⟨456, true, (178647/500000)⟩, ⟨146, true, (272049/1000000)⟩, ⟨36, true, (28921/200000)⟩, ⟨48, true, (248001/1000000)⟩, ⟨28, true, (330087/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 26, 28, 29, 31, 34, 35, 37, 39, 42, 46, 53, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [13, 49, 54, 57, 5, 25, 61], ⟨67, true, (10219/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [14, 50, 55, 58, 23, 10, 24], ⟨567, true, (267167/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [34, 22, 48, 49, 64, 20, 29], ⟨27, true, (37741/250000)⟩⟩, ⟨.polynomial 38, [26, 5], ⟨345, true, (23629/125000)⟩⟩, ⟨.polynomial 62, [9, 64, 26], ⟨25, true, (206039/500000)⟩⟩, ⟨.polynomial 0, [10, 9, 57], ⟨12, true, (150197/500000)⟩⟩, ⟨.polynomial 39, [3, 65, 57], ⟨28, true, (84241/250000)⟩⟩, ⟨.polynomial 40, [32, 67, 16], ⟨35, true, (642679/1000000)⟩⟩]
def state14 : List Endpoint := [⟨35, true, (642679/1000000)⟩, ⟨28, true, (84241/250000)⟩, ⟨12, true, (150197/500000)⟩, ⟨25, true, (206039/500000)⟩, ⟨345, true, (23629/125000)⟩, ⟨27, true, (37741/250000)⟩, ⟨567, true, (267167/1000000)⟩, ⟨67, true, (10219/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [33, 12, 16], ⟨13, true, (44031/100000)⟩⟩, ⟨.polynomial 2, [70, 13, 33], ⟨14, true, (470653/1000000)⟩⟩, ⟨.polynomial 63, [70, 9, 8], ⟨57, true, (462357/1000000)⟩⟩, ⟨.polynomial 64, [71, 14, 18], ⟨58, true, (11373/20000)⟩⟩, ⟨.polynomial 42, [16, 11, 18], ⟨17, true, (358139/1000000)⟩⟩, ⟨.polynomial 43, [28, 64, 33], ⟨128, true, (240171/500000)⟩⟩, ⟨.polynomial 65, [35, 74, 9, 75, 53], ⟨26, true, (51513/500000)⟩⟩, ⟨.polynomial 66, [10, 41, 8, 32, 52], ⟨24, true, (162731/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (162731/500000)⟩, ⟨26, true, (51513/500000)⟩, ⟨128, true, (240171/500000)⟩, ⟨17, true, (358139/1000000)⟩, ⟨58, true, (11373/20000)⟩, ⟨57, true, (462357/1000000)⟩, ⟨14, true, (470653/1000000)⟩, ⟨13, true, (44031/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [6, 76, 77, 28, 55], ⟨16, true, (26599/250000)⟩⟩, ⟨.polynomial 67, [78, 5, 43, 77, 56], ⟨68, true, (28709/250000)⟩⟩, ⟨.polynomial 8, [76, 66, 48, 14, 29], ⟨235, true, (243011/1000000)⟩⟩, ⟨.polynomial 45, [3, 64, 36, 72, 54], ⟨48, true, (274959/1000000)⟩⟩, ⟨.polynomial 45, [4, 65, 37, 73, 36], ⟨245, true, (39043/125000)⟩⟩, ⟨.polynomial 68, [76, 66, 74, 35, 56], ⟨148, true, (148249/1000000)⟩⟩, ⟨.polynomial 46, [16, 70, 34, 52, 62], ⟨125, true, (361969/1000000)⟩⟩, ⟨.polynomial 10, [14, 75, 6, 53, 66], ⟨136, true, (199443/1000000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (199443/1000000)⟩, ⟨125, true, (361969/1000000)⟩, ⟨148, true, (148249/1000000)⟩, ⟨245, true, (39043/125000)⟩, ⟨48, true, (274959/1000000)⟩, ⟨235, true, (243011/1000000)⟩, ⟨68, true, (28709/250000)⟩, ⟨16, true, (26599/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 12, [7, 39, 11, 76, 67], ⟨167, true, (20011/125000)⟩⟩, ⟨.polynomial 47, [86, 34, 85, 35, 56], ⟨36, true, (152747/1000000)⟩⟩, ⟨.polynomial 69, [6, 77, 85, 79, 68], ⟨478, true, (93877/1000000)⟩⟩, ⟨.polynomial 50, [77, 87, 3, 44, 37, 39, 68], ⟨146, true, (151199/500000)⟩⟩, ⟨.polynomial 70, [7, 87, 73, 25, 81, 17, 62], ⟨47, true, (52063/250000)⟩⟩, ⟨.polynomial 16, [46, 81, 89, 84, 90, 6, 72], ⟨456, true, (94203/250000)⟩⟩, ⟨.polynomial 71, [90, 16, 12, 7, 18, 82, 73], ⟨568, true, (196417/500000)⟩⟩, ⟨.polynomial 51, [23, 83, 79, 16, 43, 31, 71], ⟨256, true, (234797/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (234797/1000000)⟩, ⟨568, true, (196417/500000)⟩, ⟨456, true, (94203/250000)⟩, ⟨47, true, (52063/250000)⟩, ⟨146, true, (151199/500000)⟩, ⟨478, true, (93877/1000000)⟩, ⟨36, true, (152747/1000000)⟩, ⟨167, true, (20011/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨256, true, (234797/1000000)⟩, ⟨568, true, (196417/500000)⟩, ⟨456, true, (94203/250000)⟩, ⟨47, true, (52063/250000)⟩, ⟨146, true, (151199/500000)⟩, ⟨478, true, (93877/1000000)⟩, ⟨36, true, (152747/1000000)⟩, ⟨167, true, (20011/125000)⟩, ⟨136, true, (199443/1000000)⟩, ⟨148, true, (148249/1000000)⟩, ⟨245, true, (39043/125000)⟩, ⟨48, true, (274959/1000000)⟩, ⟨235, true, (243011/1000000)⟩, ⟨68, true, (28709/250000)⟩, ⟨16, true, (26599/250000)⟩, ⟨26, true, (51513/500000)⟩, ⟨17, true, (358139/1000000)⟩, ⟨58, true, (11373/20000)⟩, ⟨14, true, (470653/1000000)⟩, ⟨13, true, (44031/100000)⟩, ⟨28, true, (84241/250000)⟩, ⟨12, true, (150197/500000)⟩, ⟨25, true, (206039/500000)⟩, ⟨27, true, (37741/250000)⟩, ⟨67, true, (10219/100000)⟩, ⟨146, false, (51663/100000)⟩, ⟨356, true, (202537/500000)⟩, ⟨48, false, (582201/1000000)⟩, ⟨45, true, (271647/500000)⟩, ⟨24, false, (654337/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 29, 31, 33, 41, 48, 49, 51, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 72, [28, 52, 46, 23, 17, 55, 27], ⟨257, true, (40347/200000)⟩⟩, ⟨.polynomial 53, [20, 53, 49, 21, 17, 58, 36], ⟨37, true, (62903/500000)⟩⟩, ⟨.polynomial 54, [56, 62, 13, 2, 22, 4, 32], ⟨24, true, (352527/1000000)⟩⟩, ⟨.polynomial 55, [13, 62, 31, 55, 25, 8, 32], ⟨578, true, (180731/1000000)⟩⟩, ⟨.polynomial 21, [60, 63, 22, 56, 25, 9, 33], ⟨178, true, (185271/1000000)⟩⟩, ⟨.polynomial 57, [20, 65, 5], ⟨25, true, (430823/1000000)⟩⟩, ⟨.polynomial 58, [21, 20, 59], ⟨12, true, (151211/500000)⟩⟩, ⟨.polynomial 23, [5, 10, 57], ⟨34, true, (213529/500000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (213529/500000)⟩, ⟨12, true, (151211/500000)⟩, ⟨25, true, (430823/1000000)⟩, ⟨178, true, (185271/1000000)⟩, ⟨578, true, (180731/1000000)⟩, ⟨24, true, (352527/1000000)⟩, ⟨37, true, (62903/500000)⟩, ⟨257, true, (40347/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [14, 68, 34], ⟨35, true, (650821/1000000)⟩⟩, ⟨.polynomial 25, [15, 23, 17], ⟨13, true, (229293/500000)⟩⟩, ⟨.polynomial 26, [71, 70, 12], ⟨45, true, (140703/250000)⟩⟩, ⟨.polynomial 59, [0, 49, 42], ⟨48, false, (562683/1000000)⟩⟩, ⟨.polynomial 27, [73, 26, 16], ⟨14, true, (250897/500000)⟩⟩, ⟨.polynomial 73, [73, 26, 14], ⟨58, true, (60067/100000)⟩⟩, ⟨.polynomial 28, [28, 38, 21], ⟨17, true, (184337/500000)⟩⟩, ⟨.polynomial 74, [70, 67, 20], ⟨248, true, (279877/1000000)⟩⟩]
def state19 : List Endpoint := [⟨248, true, (279877/1000000)⟩, ⟨17, true, (184337/500000)⟩, ⟨58, true, (60067/100000)⟩, ⟨14, true, (250897/500000)⟩, ⟨48, false, (562683/1000000)⟩, ⟨45, true, (140703/250000)⟩, ⟨13, true, (229293/500000)⟩, ⟨35, true, (650821/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [15, 68, 12], ⟨258, true, (237733/500000)⟩⟩, ⟨.polynomial 30, [2, 61], ⟨127, true, (120521/500000)⟩⟩, ⟨.polynomial 31, [20, 43], ⟨145, true, (46629/250000)⟩⟩, ⟨.polynomial 33, [12], ⟨15, true, (151211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [64, 73, 34, 35, 63, 55], ⟨268, false, (510877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [65, 74, 35, 36, 13, 79, 72], ⟨346, true, (195401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 75, 36, 37, 13, 34, 71], ⟨356, true, (433493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [67, 76, 37, 38, 13, 55], ⟨136, true, (102121/500000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (102121/500000)⟩, ⟨356, true, (433493/1000000)⟩, ⟨346, true, (195401/500000)⟩, ⟨268, false, (510877/1000000)⟩, ⟨15, true, (151211/500000)⟩, ⟨145, true, (46629/250000)⟩, ⟨127, true, (120521/500000)⟩, ⟨258, true, (237733/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [68, 77, 38, 39, 35, 8, 33], ⟨468, true, (221067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [69, 78, 39, 40, 11, 8, 70], ⟨568, true, (408113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [69, 78, 85, 49, 37, 10], ⟨478, true, (47013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [70, 79, 86, 50, 13, 10], ⟨578, true, (182369/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [68, 30, 88, 89, 25, 22], ⟨26, true, (55077/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [69, 31, 89, 90, 16, 9], ⟨16, true, (1767/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [70, 32, 90, 91, 41, 16], ⟨68, true, (12313/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [71, 33, 91, 92, 54, 86, 30], ⟨267, true, (28263/200000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (28263/200000)⟩, ⟨68, true, (12313/100000)⟩, ⟨16, true, (1767/15625)⟩, ⟨26, true, (55077/500000)⟩, ⟨578, true, (182369/1000000)⟩, ⟨478, true, (47013/500000)⟩, ⟨568, true, (408113/1000000)⟩, ⟨468, true, (221067/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨267, true, (28263/200000)⟩, ⟨68, true, (12313/100000)⟩, ⟨16, true, (1767/15625)⟩, ⟨26, true, (55077/500000)⟩, ⟨578, true, (182369/1000000)⟩, ⟨478, true, (47013/500000)⟩, ⟨568, true, (408113/1000000)⟩, ⟨468, true, (221067/1000000)⟩, ⟨136, true, (102121/500000)⟩, ⟨356, true, (433493/1000000)⟩, ⟨346, true, (195401/500000)⟩, ⟨268, false, (510877/1000000)⟩, ⟨15, true, (151211/500000)⟩, ⟨145, true, (46629/250000)⟩, ⟨127, true, (120521/500000)⟩, ⟨248, true, (279877/1000000)⟩, ⟨48, false, (562683/1000000)⟩, ⟨45, true, (140703/250000)⟩, ⟨12, true, (151211/500000)⟩, ⟨178, true, (185271/1000000)⟩, ⟨24, true, (352527/1000000)⟩, ⟨257, true, (40347/200000)⟩, ⟨256, true, (234797/1000000)⟩, ⟨456, true, (94203/250000)⟩, ⟨146, true, (151199/500000)⟩, ⟨36, true, (152747/1000000)⟩, ⟨48, true, (274959/1000000)⟩, ⟨28, true, (84241/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨456, false, (475361/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 25, 27, 29, 31, 32, 34, 36, 38, 43, 52, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [37, 23, 53, 54, 36, 13], ⟨146, false, (32187/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [38, 24, 54, 55, 53, 6, 5], ⟨678, true, (105711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 26, 4, 56, 57, 53, 31], ⟨236, true, (143907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [14, 1, 50, 3, 18, 10], ⟨478, true, (19631/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [35, 23, 47, 48, 59, 22, 31], ⟨27, true, (38527/250000)⟩⟩, ⟨.polynomial 62, [8, 58, 27], ⟨25, true, (437951/1000000)⟩⟩, ⟨.polynomial 0, [9, 8, 54], ⟨12, true, (158121/500000)⟩⟩, ⟨.polynomial 0, [47, 9, 55], ⟨26, false, (29613/200000)⟩⟩]
def state22 : List Endpoint := [⟨26, false, (29613/200000)⟩, ⟨12, true, (158121/500000)⟩, ⟨25, true, (437951/1000000)⟩, ⟨27, true, (38527/250000)⟩, ⟨478, true, (19631/200000)⟩, ⟨236, true, (143907/1000000)⟩, ⟨678, true, (105711/1000000)⟩, ⟨146, false, (32187/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [3, 60, 55], ⟨28, true, (85027/250000)⟩⟩, ⟨.polynomial 40, [34, 62, 18], ⟨35, true, (16981/25000)⟩⟩, ⟨.polynomial 41, [35, 12, 18], ⟨13, true, (470077/1000000)⟩⟩, ⟨.polynomial 2, [65, 13, 35], ⟨14, true, (254243/500000)⟩⟩, ⟨.polynomial 64, [65, 13, 18], ⟨58, true, (624243/1000000)⟩⟩, ⟨.polynomial 75, [62, 60, 9], ⟨248, true, (56831/200000)⟩⟩, ⟨.polynomial 76, [35, 61, 18], ⟨258, true, (29819/62500)⟩⟩, ⟨.polynomial 43, [29, 62, 34], ⟨128, true, (519313/1000000)⟩⟩]
def state23 : List Endpoint := [⟨128, true, (519313/1000000)⟩, ⟨258, true, (29819/62500)⟩, ⟨248, true, (56831/200000)⟩, ⟨58, true, (624243/1000000)⟩, ⟨14, true, (254243/500000)⟩, ⟨13, true, (470077/1000000)⟩, ⟨35, true, (16981/25000)⟩, ⟨28, true, (85027/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [36, 69, 10, 70, 53], ⟨26, true, (27789/250000)⟩⟩, ⟨.polynomial 65, [9, 54, 11, 71, 70], ⟨24, false, (614999/1000000)⟩⟩, ⟨.polynomial 66, [12, 44, 9, 35, 53], ⟨24, true, (14231/40000)⟩⟩, ⟨.polynomial 77, [11, 54, 10, 72, 13], ⟨68, false, (56027/250000)⟩⟩, ⟨.polynomial 44, [8, 73, 74, 32, 57], ⟨16, true, (114029/1000000)⟩⟩, ⟨.polynomial 67, [75, 8, 47, 74, 58], ⟨68, true, (25289/200000)⟩⟩, ⟨.polynomial 45, [3, 64, 39, 8, 55], ⟨48, true, (145921/500000)⟩⟩, ⟨.polynomial 68, [73, 65, 9, 36, 56], ⟨148, true, (154619/1000000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (154619/1000000)⟩, ⟨48, true, (145921/500000)⟩, ⟨68, true, (25289/200000)⟩, ⟨16, true, (114029/1000000)⟩, ⟨68, false, (56027/250000)⟩, ⟨24, true, (14231/40000)⟩, ⟨24, false, (614999/1000000)⟩, ⟨26, true, (27789/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [17, 69, 36, 53, 62], ⟨125, true, (190821/500000)⟩⟩, ⟨.polynomial 10, [14, 73, 4, 54, 65], ⟨136, true, (213273/1000000)⟩⟩, ⟨.polynomial 47, [80, 35, 79, 36, 56], ⟨36, true, (32253/200000)⟩⟩, ⟨.polynomial 78, [13, 25, 74, 34, 38], ⟨478, true, (619/6250)⟩⟩, ⟨.polynomial 79, [79, 40, 74, 22, 57, 45, 67], ⟨124, true, (67509/125000)⟩⟩, ⟨.polynomial 50, [75, 82, 3, 46, 39, 41, 68], ⟨146, true, (327987/1000000)⟩⟩, ⟨.polynomial 80, [72, 13, 15, 84, 16, 83, 10], ⟨245, true, (362033/1000000)⟩⟩, ⟨.polynomial 16, [48, 79, 84, 2, 85, 6, 71], ⟨456, true, (77967/200000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (77967/200000)⟩, ⟨245, true, (362033/1000000)⟩, ⟨146, true, (327987/1000000)⟩, ⟨124, true, (67509/125000)⟩, ⟨478, true, (619/6250)⟩, ⟨36, true, (32253/200000)⟩, ⟨136, true, (213273/1000000)⟩, ⟨125, true, (190821/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨456, true, (77967/200000)⟩, ⟨245, true, (362033/1000000)⟩, ⟨146, true, (327987/1000000)⟩, ⟨124, true, (67509/125000)⟩, ⟨478, true, (619/6250)⟩, ⟨36, true, (32253/200000)⟩, ⟨136, true, (213273/1000000)⟩, ⟨125, true, (190821/500000)⟩, ⟨148, true, (154619/1000000)⟩, ⟨48, true, (145921/500000)⟩, ⟨68, true, (25289/200000)⟩, ⟨16, true, (114029/1000000)⟩, ⟨24, false, (614999/1000000)⟩, ⟨26, true, (27789/250000)⟩, ⟨128, true, (519313/1000000)⟩, ⟨248, true, (56831/200000)⟩, ⟨58, true, (624243/1000000)⟩, ⟨14, true, (254243/500000)⟩, ⟨35, true, (16981/25000)⟩, ⟨28, true, (85027/250000)⟩, ⟨12, true, (158121/500000)⟩, ⟨25, true, (437951/1000000)⟩, ⟨27, true, (38527/250000)⟩, ⟨236, true, (143907/1000000)⟩, ⟨146, false, (32187/62500)⟩, ⟨268, false, (510877/1000000)⟩, ⟨15, true, (151211/500000)⟩, ⟨48, false, (562683/1000000)⟩, ⟨45, true, (140703/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 31, 43, 44, 48, 49, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 71, [50, 14, 10, 7, 16, 46, 39], ⟨568, true, (109139/250000)⟩⟩, ⟨.polynomial 51, [19, 47, 45, 14, 27, 24, 38], ⟨256, true, (250861/1000000)⟩⟩, ⟨.polynomial 72, [30, 47, 43, 24, 18, 49, 29], ⟨257, true, (110833/500000)⟩⟩, ⟨.polynomial 54, [18, 53, 12, 1, 22, 3, 32], ⟨24, true, (376429/1000000)⟩⟩, ⟨.polynomial 55, [5, 53, 32, 49, 25, 8, 16], ⟨578, true, (105191/500000)⟩⟩, ⟨.polynomial 21, [8, 54, 22, 50, 25, 9, 17], ⟨178, true, (20949/100000)⟩⟩, ⟨.polynomial 57, [19, 56, 4], ⟨25, true, (455017/1000000)⟩⟩, ⟨.polynomial 58, [20, 18, 53], ⟨12, true, (63637/200000)⟩⟩]
def state26 : List Endpoint := [⟨12, true, (63637/200000)⟩, ⟨25, true, (455017/1000000)⟩, ⟨178, true, (20949/100000)⟩, ⟨578, true, (105191/500000)⟩, ⟨24, true, (376429/1000000)⟩, ⟨257, true, (110833/500000)⟩, ⟨256, true, (250861/1000000)⟩, ⟨568, true, (109139/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [47, 19, 54], ⟨26, false, (36781/250000)⟩⟩, ⟨.polynomial 81, [0, 19, 34], ⟨28, false, (132889/250000)⟩⟩, ⟨.polynomial 25, [15, 21, 16], ⟨13, true, (488567/1000000)⟩⟩, ⟨.polynomial 26, [62, 61, 11], ⟨45, true, (115167/200000)⟩⟩, ⟨.polynomial 27, [63, 23, 14], ⟨14, true, (66877/125000)⟩⟩, ⟨.polynomial 73, [63, 23, 12], ⟨58, true, (656001/1000000)⟩⟩, ⟨.polynomial 74, [61, 59, 18], ⟨248, true, (3563/12500)⟩⟩, ⟨.polynomial 61, [12, 60, 10], ⟨258, true, (65631/125000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (65631/125000)⟩, ⟨248, true, (3563/12500)⟩, ⟨58, true, (656001/1000000)⟩, ⟨14, true, (66877/125000)⟩, ⟨45, true, (115167/200000)⟩, ⟨13, true, (488567/1000000)⟩, ⟨28, false, (132889/250000)⟩, ⟨26, false, (36781/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [16, 40], ⟨145, true, (96793/500000)⟩⟩, ⟨.polynomial 33, [9], ⟨15, true, (63637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [57, 64, 29, 31, 8, 50], ⟨268, false, (61033/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [58, 65, 30, 32, 8, 49], ⟨136, true, (13633/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [59, 66, 31, 33, 29, 5, 28], ⟨468, true, (116323/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [11, 66, 70, 43, 30, 6], ⟨478, true, (10093/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [58, 22, 72, 73, 18, 15], ⟨26, true, (116917/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [59, 23, 73, 74, 10, 5], ⟨16, true, (14997/125000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (14997/125000)⟩, ⟨26, true, (116917/1000000)⟩, ⟨478, true, (10093/100000)⟩, ⟨468, true, (116323/500000)⟩, ⟨136, true, (13633/62500)⟩, ⟨268, false, (61033/125000)⟩, ⟨15, true, (63637/200000)⟩, ⟨145, true, (96793/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [60, 24, 74, 75, 33, 10], ⟨68, true, (26657/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [61, 25, 75, 76, 47, 72, 22], ⟨267, true, (18389/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [62, 26, 76, 77, 45, 11, 10], ⟨268, true, (351249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [63, 27, 77, 78, 76, 5, 22], ⟨678, true, (110621/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [9, 0, 73, 2, 13, 7], ⟨478, true, (10889/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [60, 23, 71, 72, 81, 21, 48], ⟨27, true, (9791/62500)⟩⟩, ⟨.polynomial 62, [7, 80, 28], ⟨25, true, (230389/500000)⟩⟩, ⟨.polynomial 0, [8, 7, 77], ⟨12, true, (329893/1000000)⟩⟩]
def state29 : List Endpoint := [⟨12, true, (329893/1000000)⟩, ⟨25, true, (230389/500000)⟩, ⟨27, true, (9791/62500)⟩, ⟨478, true, (10889/100000)⟩, ⟨678, true, (110621/1000000)⟩, ⟨268, true, (351249/1000000)⟩, ⟨267, true, (18389/125000)⟩, ⟨68, true, (26657/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨12, true, (329893/1000000)⟩, ⟨25, true, (230389/500000)⟩, ⟨27, true, (9791/62500)⟩, ⟨478, true, (10889/100000)⟩, ⟨268, true, (351249/1000000)⟩, ⟨68, true, (26657/200000)⟩, ⟨16, true, (14997/125000)⟩, ⟨26, true, (116917/1000000)⟩, ⟨468, true, (116323/500000)⟩, ⟨136, true, (13633/62500)⟩, ⟨15, true, (63637/200000)⟩, ⟨145, true, (96793/500000)⟩, ⟨258, true, (65631/125000)⟩, ⟨45, true, (115167/200000)⟩, ⟨24, true, (376429/1000000)⟩, ⟨146, true, (327987/1000000)⟩, ⟨36, true, (32253/200000)⟩, ⟨48, true, (145921/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 14, 15, 16, 20, 28, 34, 37, 41, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [26, 6, 31], ⟨26, false, (141177/1000000)⟩⟩, ⟨.polynomial 0, [27, 8, 32], ⟨16, false, (36059/250000)⟩⟩, ⟨.polynomial 39, [4, 36, 32], ⟨28, true, (5354/15625)⟩⟩, ⟨.polynomial 41, [19, 9, 12], ⟨13, true, (499369/1000000)⟩⟩, ⟨.polynomial 2, [40, 10, 19], ⟨14, true, (540963/1000000)⟩⟩, ⟨.polynomial 75, [37, 35, 8], ⟨248, true, (29489/100000)⟩⟩, ⟨.polynomial 65, [20, 41, 7, 42, 29], ⟨26, true, (117727/1000000)⟩⟩, ⟨.polynomial 66, [8, 24, 4, 20, 29], ⟨24, true, (378539/1000000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (378539/1000000)⟩, ⟨26, true, (117727/1000000)⟩, ⟨248, true, (29489/100000)⟩, ⟨14, true, (540963/1000000)⟩, ⟨13, true, (499369/1000000)⟩, ⟨28, true, (5354/15625)⟩, ⟨16, false, (36059/250000)⟩, ⟨26, false, (141177/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [8, 43, 1, 18, 6], ⟨25, true, (472413/1000000)⟩⟩, ⟨.polynomial 77, [0, 14, 6, 44, 8], ⟨58, true, (41983/62500)⟩⟩, ⟨.polynomial 77, [9, 32, 7, 45, 1], ⟨68, false, (97239/500000)⟩⟩, ⟨.polynomial 3, [11, 16, 8, 17, 10], ⟨18, true, (602649/1000000)⟩⟩, ⟨.polynomial 44, [7, 47, 48, 22, 35], ⟨16, true, (30203/250000)⟩⟩, ⟨.polynomial 67, [49, 3, 30, 48, 36], ⟨68, true, (16937/125000)⟩⟩, ⟨.polynomial 83, [24, 0, 49, 2, 12], ⟨58, true, (343739/500000)⟩⟩, ⟨.polynomial 45, [7, 43, 28, 9, 35], ⟨48, true, (61997/200000)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (61997/200000)⟩, ⟨58, true, (343739/500000)⟩, ⟨68, true, (16937/125000)⟩, ⟨16, true, (30203/250000)⟩, ⟨18, true, (602649/1000000)⟩, ⟨68, false, (97239/500000)⟩, ⟨58, true, (41983/62500)⟩, ⟨25, true, (472413/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 84, [11, 44, 0, 27, 39], ⟨148, true, (33361/200000)⟩⟩, ⟨.polynomial 46, [17, 46, 27, 36, 41], ⟨125, true, (399261/1000000)⟩⟩, ⟨.polynomial 13, [5, 22, 4, 49, 17], ⟨168, true, (194919/500000)⟩⟩, ⟨.polynomial 85, [0, 32, 27, 29, 2, 54, 41], ⟨146, true, (358267/1000000)⟩⟩, ⟨.polynomial 80, [48, 13, 32, 56, 14, 55, 9], ⟨245, true, (224197/500000)⟩⟩, ⟨.polynomial 86, [50, 13, 31, 54, 17, 0, 46], ⟨124, true, (585501/1000000)⟩⟩, ⟨.polynomial 16, [35, 53, 57, 0, 58, 4, 48], ⟨456, true, (409811/1000000)⟩⟩, ⟨.polynomial 87, [33, 27, 50, 16, 8, 54, 44], ⟨256, true, (271809/1000000)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (271809/1000000)⟩, ⟨456, true, (409811/1000000)⟩, ⟨124, true, (585501/1000000)⟩, ⟨245, true, (224197/500000)⟩, ⟨146, true, (358267/1000000)⟩, ⟨168, true, (194919/500000)⟩, ⟨125, true, (399261/1000000)⟩, ⟨148, true, (33361/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨256, true, (271809/1000000)⟩, ⟨456, true, (409811/1000000)⟩, ⟨146, true, (358267/1000000)⟩, ⟨48, true, (61997/200000)⟩, ⟨16, true, (30203/250000)⟩, ⟨26, true, (117727/1000000)⟩, ⟨248, true, (29489/100000)⟩, ⟨28, true, (5354/15625)⟩, ⟨568, false, (616913/1000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 4, 8, 11, 17, 18, 21, 42, 47, 50, 55, 59, 60] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 54, [6, 12, 3, 0, 7, 1, 8], ⟨24, true, (25541/62500)⟩⟩, ⟨.polynomial 57, [6, 13, 1], ⟨25, true, (60317/125000)⟩⟩, ⟨.polynomial 58, [7, 6, 13], ⟨12, true, (331539/1000000)⟩⟩, ⟨.polynomial 27, [16, 7, 5], ⟨14, true, (572079/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨15, true, (331539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [14, 6, 17, 18, 4, 3], ⟨26, true, (62659/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [15, 7, 18, 19, 2, 1], ⟨16, true, (63533/500000)⟩⟩, ⟨.polynomial 62, [1, 19, 7], ⟨25, true, (490127/1000000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (490127/1000000)⟩, ⟨16, true, (63533/500000)⟩, ⟨26, true, (62659/500000)⟩, ⟨15, true, (331539/1000000)⟩, ⟨14, true, (572079/1000000)⟩, ⟨12, true, (331539/1000000)⟩, ⟨25, true, (60317/125000)⟩, ⟨24, true, (25541/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [2, 1, 19], ⟨12, true, (43173/125000)⟩⟩, ⟨.polynomial 0, [19, 2, 20], ⟨26, false, (134087/1000000)⟩⟩, ⟨.polynomial 0, [20, 4, 21], ⟨16, false, (27167/200000)⟩⟩, ⟨.polynomial 65, [10, 23, 3, 24, 20], ⟨26, true, (63193/500000)⟩⟩, ⟨.polynomial 65, [2, 21, 11, 24, 25], ⟨25, false, (544891/1000000)⟩⟩, ⟨.polynomial 82, [4, 25, 1, 8, 2], ⟨25, true, (34059/62500)⟩⟩]
def state34 : List Endpoint := [⟨25, true, (34059/62500)⟩, ⟨25, false, (544891/1000000)⟩, ⟨26, true, (63193/500000)⟩, ⟨16, false, (27167/200000)⟩, ⟨26, false, (134087/1000000)⟩, ⟨12, true, (43173/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact false_of_endpoints (index := areaIndex (0,2,5))
    (l := 0) (u := 1) (low := (34059/62500)) (high := (544891/1000000))
    hstate34 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmppm
