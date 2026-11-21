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

/-! The scalar contradiction of the HA/CR route Rmppmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmpp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (7,0,4) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) true hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (470329/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,6,8⟩
def clause : Clause := [[(-1,[23, 368]), (-1,[36, 238]), (1,[38, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [[(-1,[236, 48]), (-1,[368, 24]), (1,[268, 34]), (-1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(-1,[134, 278]), (-1,[148, 237]), (1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 2 3 7 8
def clause : Clause := [[(-1,[237, 468]), (-1,[378, 246]), (-1,[278, 346]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (1,[235, 78]), (-1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(1,[234, 178]), (-1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (8,6,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(1,[247, 138]), (-1,[478, 123]), (-1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(1,[234, 789]), (-1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,2,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 1 1 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 63, 69, 64, 13], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 1, [77, 37, 70, 56, 15], ⟨235, true, (54951/200000)⟩⟩, ⟨.polynomial 2, [78, 33, 1, 57, 16], ⟨236, true, (105409/1000000)⟩⟩, ⟨.polynomial 3, [72, 42, 69, 46, 20], ⟨358, true, (100491/1000000)⟩⟩, ⟨.polynomial 4, [59, 42, 58, 43, 14], ⟨389, true, (28669/200000)⟩⟩, ⟨.polynomial 5, [42, 36, 1, 40, 6], ⟨356, true, (45543/200000)⟩⟩, ⟨.polynomial 6, [76, 33, 71, 45, 9], ⟨48, true, (7633/62500)⟩⟩, ⟨.polynomial 7, [49, 34, 46, 35, 10], ⟨148, true, (25831/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (25831/200000)⟩, ⟨48, true, (7633/62500)⟩, ⟨356, true, (45543/200000)⟩, ⟨389, true, (28669/200000)⟩, ⟨358, true, (100491/1000000)⟩, ⟨236, true, (105409/1000000)⟩, ⟨235, true, (54951/200000)⟩, ⟨36, true, (122101/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 30, 45, 34, 8], ⟨359, true, (25831/200000)⟩⟩, ⟨.polynomial 9, [77, 31, 69, 46, 20], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 10, [63, 45, 59, 52, 18], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 11, [8, 4, 42, 86, 66, 75, 28], ⟨268, true, (2619/25000)⟩⟩, ⟨.polynomial 12, [54, 57, 4, 68, 51, 60, 13], ⟨247, true, (63201/500000)⟩⟩, ⟨.polynomial 13, [88, 48, 77, 70, 85, 55, 28], ⟨246, true, (69211/500000)⟩⟩, ⟨.polynomial 14, [79, 49, 77, 56, 78, 51, 29], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 15, [78, 48, 74, 52, 77, 50, 30], ⟨568, true, (30653/200000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (30653/200000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨246, true, (69211/500000)⟩, ⟨247, true, (63201/500000)⟩, ⟨268, true, (2619/25000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨359, true, (25831/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 6, 62, 58, 68, 51, 24], ⟨469, true, (2757/20000)⟩⟩, ⟨.polynomial 17, [68, 7, 63, 54, 67, 52, 25], ⟨569, true, (130007/1000000)⟩⟩, ⟨.polynomial 18, [6, 8, 62, 53, 64, 51, 26], ⟨689, true, (19343/200000)⟩⟩, ⟨.polynomial 19, [75, 43, 48, 5, 64, 60, 26], ⟨467, true, (4381/40000)⟩⟩, ⟨.polynomial 20, [96, 4, 18, 79, 94, 51, 36], ⟨268, true, (8389/62500)⟩⟩, ⟨.polynomial 21, [97, 42, 90, 66, 95, 50, 30], ⟨78, true, (111363/1000000)⟩⟩, ⟨.polynomial 22, [65, 0, 87, 51, 91, 45, 39], ⟨578, true, (3337/31250)⟩⟩, ⟨.polynomial 23, [65, 68, 76, 52, 80, 46, 33], ⟨178, true, (188587/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (188587/1000000)⟩, ⟨578, true, (3337/31250)⟩, ⟨78, true, (111363/1000000)⟩, ⟨268, true, (8389/62500)⟩, ⟨467, true, (4381/40000)⟩, ⟨689, true, (19343/200000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨469, true, (2757/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 85, 59], ⟨13, true, (308101/1000000)⟩⟩, ⟨.polynomial 25, [89, 88, 10], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 26, [82, 13, 66], ⟨234, true, (156201/500000)⟩⟩, ⟨.polynomial 27, [13, 73, 10], ⟨249, true, (46159/125000)⟩⟩, ⟨.polynomial 28, [79, 74, 10], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 29, [8, 75, 10], ⟨289, true, (323939/1000000)⟩⟩, ⟨.polynomial 30, [70, 62, 10], ⟨346, true, (11821/40000)⟩⟩, ⟨.polynomial 31, [65, 60, 7], ⟨138, true, (374587/1000000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (374587/1000000)⟩, ⟨346, true, (11821/40000)⟩, ⟨289, true, (323939/1000000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (46159/125000)⟩, ⟨234, true, (156201/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (308101/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [63, 39], ⟨268, true, (80399/500000)⟩⟩, ⟨.polynomial 33, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 28, 97, 33, 94, 24, 56], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 70, 96, 34, 28, 74, 27], ⟨468, true, (103793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 21, 99, 100, 112, 9, 34], ⟨236, true, (14941/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [50, 22, 100, 101, 54, 40], ⟨346, false, (664923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [51, 23, 101, 102, 54, 81], ⟨356, false, (612623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [52, 24, 102, 103, 51, 67], ⟨146, false, (130963/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨236, true, (14941/100000)⟩, ⟨468, true, (103793/1000000)⟩, ⟨169, true, (47611/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨268, true, (80399/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [52, 29, 101, 104, 111, 27, 88], ⟨267, true, (120097/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [53, 30, 102, 105, 19, 64, 17], ⟨678, true, (54223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 77, 91, 5, 14, 80, 67], ⟨469, true, (76751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 78, 92, 6, 13, 38, 61], ⟨689, true, (33159/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [51, 73, 89, 100, 119, 114, 37], ⟨47, true, (89823/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 2,1, false⟩, [52, 74, 90, 101, 53, 49], ⟨127, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [53, 75, 91, 102, 32, 15, 10], ⟨467, true, (30473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 5,9, false⟩, [54, 76, 92, 103, 18, 38, 67], ⟨579, true, (14861/100000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (14861/100000)⟩, ⟨467, true, (30473/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨47, true, (89823/500000)⟩, ⟨689, true, (33159/250000)⟩, ⟨469, true, (76751/500000)⟩, ⟨678, true, (54223/500000)⟩, ⟨267, true, (120097/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨579, true, (14861/100000)⟩, ⟨467, true, (30473/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨47, true, (89823/500000)⟩, ⟨689, true, (33159/250000)⟩, ⟨469, true, (76751/500000)⟩, ⟨678, true, (54223/500000)⟩, ⟨267, true, (120097/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨236, true, (14941/100000)⟩, ⟨169, true, (47611/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (374587/1000000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨234, true, (156201/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (308101/1000000)⟩, ⟨578, true, (3337/31250)⟩, ⟨246, true, (69211/500000)⟩, ⟨148, true, (25831/200000)⟩, ⟨358, true, (100491/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 22, 23, 25, 34, 40, 44, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 73, 75, 77, 78, 80, 82, 83, 85, 86, 87, 88, 90, 91, 93, 94, 95, 97, 99, 101, 103, 104, 106, 107, 108, 111, 112, 115, 117, 120, 121, 122, 123, 124] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 48, 59, 11, 74, 19, 68], ⟨16, true, (59783/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [3, 43, 8, 62, 17, 44, 1], ⟨569, true, (67371/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [12, 3, 51, 57, 79, 78, 75], ⟨27, true, (52141/500000)⟩⟩, ⟨.polynomial 34, [74, 6, 58], ⟨34, true, (182823/500000)⟩⟩, ⟨.polynomial 35, [28, 3, 55], ⟨13, true, (334667/1000000)⟩⟩, ⟨.polynomial 36, [75, 71, 10], ⟨49, true, (169751/500000)⟩⟩, ⟨.polynomial 37, [17, 67, 57], ⟨123, true, (33541/100000)⟩⟩, ⟨.polynomial 38, [18, 66, 55], ⟨239, true, (33541/100000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (33541/100000)⟩, ⟨123, true, (33541/100000)⟩, ⟨49, true, (169751/500000)⟩, ⟨13, true, (334667/1000000)⟩, ⟨34, true, (182823/500000)⟩, ⟨27, true, (52141/500000)⟩, ⟨569, true, (67371/500000)⟩, ⟨16, true, (59783/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [29, 67, 13], ⟨249, true, (96231/250000)⟩⟩, ⟨.polynomial 40, [71, 68, 7], ⟨259, true, (160371/500000)⟩⟩, ⟨.polynomial 41, [71, 17, 52], ⟨127, true, (306097/1000000)⟩⟩, ⟨.polynomial 42, [25, 70, 15], ⟨289, true, (193217/500000)⟩⟩, ⟨.polynomial 43, [67, 61, 13], ⟨346, true, (67673/200000)⟩⟩, ⟨.polynomial 44, [62, 60, 19], ⟨368, true, (147223/500000)⟩⟩, ⟨.polynomial 1, [91, 37, 86, 78, 51], ⟨235, true, (275979/1000000)⟩⟩, ⟨.polynomial 45, [72, 30, 69, 67, 41], ⟨358, true, (108983/1000000)⟩⟩]
def state7 : List Endpoint := [⟨358, true, (108983/1000000)⟩, ⟨235, true, (275979/1000000)⟩, ⟨368, true, (147223/500000)⟩, ⟨346, true, (67673/200000)⟩, ⟨289, true, (193217/500000)⟩, ⟨127, true, (306097/1000000)⟩, ⟨259, true, (160371/500000)⟩, ⟨249, true, (96231/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [68, 2, 0, 67, 41], ⟨356, true, (240717/1000000)⟩⟩, ⟨.polynomial 6, [13, 63, 35, 71, 44], ⟨48, true, (146369/1000000)⟩⟩, ⟨.polynomial 46, [35, 40, 81, 72, 44], ⟨248, true, (51117/500000)⟩⟩, ⟨.polynomial 9, [14, 62, 87, 71, 53], ⟨139, true, (24359/200000)⟩⟩, ⟨.polynomial 47, [71, 14, 32, 16, 0, 90, 55], ⟨369, true, (103213/1000000)⟩⟩, ⟨.polynomial 48, [38, 20, 77, 94, 14, 91, 49], ⟨36, true, (26881/200000)⟩⟩, ⟨.polynomial 49, [78, 81, 73, 13, 9, 82, 51], ⟨146, true, (619/4000)⟩⟩, ⟨.polynomial 50, [74, 11, 9, 83, 38, 82, 52], ⟨168, true, (65179/500000)⟩⟩]
def state8 : List Endpoint := [⟨168, true, (65179/500000)⟩, ⟨146, true, (619/4000)⟩, ⟨36, true, (26881/200000)⟩, ⟨369, true, (103213/1000000)⟩, ⟨139, true, (24359/200000)⟩, ⟨248, true, (51117/500000)⟩, ⟨48, true, (146369/1000000)⟩, ⟨356, true, (240717/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [100, 75, 94, 17, 97, 80, 62], ⟨246, true, (146371/1000000)⟩⟩, ⟨.polynomial 14, [43, 76, 94, 81, 95, 77, 63], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 16, [1, 6, 85, 82, 17, 77, 57], ⟨469, true, (9743/62500)⟩⟩, ⟨.polynomial 51, [71, 20, 85, 83, 8, 77, 52], ⟨247, true, (130377/1000000)⟩⟩, ⟨.polynomial 17, [90, 8, 87, 80, 18, 79, 59], ⟨569, true, (27399/200000)⟩⟩, ⟨.polynomial 18, [43, 9, 17, 80, 88, 44, 60], ⟨689, true, (13691/100000)⟩⟩, ⟨.polynomial 52, [107, 4, 15, 100, 105, 17, 69], ⟨246, true, (158427/1000000)⟩⟩, ⟨.polynomial 21, [108, 51, 103, 89, 106, 78, 63], ⟨78, true, (22613/200000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (22613/200000)⟩, ⟨246, true, (158427/1000000)⟩, ⟨689, true, (13691/100000)⟩, ⟨569, true, (27399/200000)⟩, ⟨247, true, (130377/1000000)⟩, ⟨469, true, (9743/62500)⟩, ⟨456, true, (25257/125000)⟩, ⟨246, true, (146371/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [89, 0, 50, 79, 104, 76, 72], ⟨578, true, (29427/250000)⟩⟩, ⟨.polynomial 23, [89, 91, 96, 80, 26, 77, 66], ⟨178, true, (24567/125000)⟩⟩, ⟨.polynomial 53, [87, 92, 25, 81, 26, 78, 67], ⟨789, true, (6809/50000)⟩⟩, ⟨.polynomial 24, [13, 34, 86], ⟨13, true, (346971/1000000)⟩⟩, ⟨.polynomial 25, [106, 105, 10], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 26, [102, 9, 92], ⟨234, true, (316377/1000000)⟩⟩, ⟨.polynomial 27, [7, 97, 11], ⟨249, true, (81463/200000)⟩⟩, ⟨.polynomial 28, [101, 98, 10], ⟨259, true, (64599/200000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (64599/200000)⟩, ⟨249, true, (81463/200000)⟩, ⟨234, true, (316377/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨13, true, (346971/1000000)⟩, ⟨789, true, (6809/50000)⟩, ⟨178, true, (24567/125000)⟩, ⟨578, true, (29427/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨259, true, (64599/200000)⟩, ⟨249, true, (81463/200000)⟩, ⟨234, true, (316377/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨13, true, (346971/1000000)⟩, ⟨789, true, (6809/50000)⟩, ⟨178, true, (24567/125000)⟩, ⟨578, true, (29427/250000)⟩, ⟨246, true, (158427/1000000)⟩, ⟨689, true, (13691/100000)⟩, ⟨247, true, (130377/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨168, true, (65179/500000)⟩, ⟨146, true, (619/4000)⟩, ⟨36, true, (26881/200000)⟩, ⟨369, true, (103213/1000000)⟩, ⟨139, true, (24359/200000)⟩, ⟨48, true, (146369/1000000)⟩, ⟨356, true, (240717/1000000)⟩, ⟨368, true, (147223/500000)⟩, ⟨346, true, (67673/200000)⟩, ⟨127, true, (306097/1000000)⟩, ⟨123, true, (33541/100000)⟩, ⟨34, true, (182823/500000)⟩, ⟨27, true, (52141/500000)⟩, ⟨16, true, (59783/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨268, true, (80399/500000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 36, 37, 39, 42, 48, 49, 53, 54, 62, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [30, 63, 9], ⟨289, true, (97677/250000)⟩⟩, ⟨.polynomial 31, [56, 54, 7], ⟨138, true, (47817/125000)⟩⟩, ⟨.polynomial 32, [21, 38], ⟨268, true, (1697/10000)⟩⟩, ⟨.polynomial 54, [22, 31], ⟨358, true, (118117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 22, 77, 18, 76, 20, 53], ⟨169, true, (19211/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 61, 30, 19, 22, 64, 36], ⟨468, true, (107883/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [47, 19, 31, 80, 87, 8, 28], ⟨236, true, (158409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [48, 20, 32, 81, 31, 17, 28], ⟨267, true, (133351/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (133351/1000000)⟩, ⟨236, true, (158409/1000000)⟩, ⟨468, true, (107883/1000000)⟩, ⟨169, true, (19211/200000)⟩, ⟨358, true, (118117/1000000)⟩, ⟨268, true, (1697/10000)⟩, ⟨138, true, (47817/125000)⟩, ⟨289, true, (97677/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 64, 73, 1, 9, 66, 59], ⟨469, true, (79431/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [45, 62, 71, 78, 89, 32, 26], ⟨47, true, (199279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [46, 63, 72, 79, 18, 30, 4], ⟨467, true, (33637/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 26, 74, 4, 89, 15, 83], ⟨16, true, (124367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [46, 25, 77, 20, 74, 62, 18], ⟨678, true, (55857/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [39, 61, 5, 78, 12, 60, 18], ⟨689, true, (144071/1000000)⟩⟩, ⟨.polynomial 55, [17, 59], ⟨345, true, (124491/1000000)⟩⟩, ⟨.polynomial 34, [90, 5, 75], ⟨34, true, (385279/1000000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (385279/1000000)⟩, ⟨345, true, (124491/1000000)⟩, ⟨689, true, (144071/1000000)⟩, ⟨678, true, (55857/500000)⟩, ⟨16, true, (124367/1000000)⟩, ⟨467, true, (33637/200000)⟩, ⟨47, true, (199279/1000000)⟩, ⟨469, true, (79431/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [30, 4, 72], ⟨13, true, (87943/250000)⟩⟩, ⟨.polynomial 36, [91, 87, 8], ⟨49, true, (172431/500000)⟩⟩, ⟨.polynomial 37, [11, 83, 74], ⟨123, true, (344409/1000000)⟩⟩, ⟨.polynomial 38, [12, 82, 34], ⟨239, true, (177311/500000)⟩⟩, ⟨.polynomial 39, [28, 83, 11], ⟨249, true, (410289/1000000)⟩⟩, ⟨.polynomial 41, [86, 13, 69], ⟨127, true, (319351/1000000)⟩⟩, ⟨.polynomial 56, [87, 19, 34], ⟨128, true, (196529/500000)⟩⟩, ⟨.polynomial 42, [20, 86, 9], ⟨289, true, (406771/1000000)⟩⟩]
def state13 : List Endpoint := [⟨289, true, (406771/1000000)⟩, ⟨128, true, (196529/500000)⟩, ⟨127, true, (319351/1000000)⟩, ⟨249, true, (410289/1000000)⟩, ⟨239, true, (177311/500000)⟩, ⟨123, true, (344409/1000000)⟩, ⟨49, true, (172431/500000)⟩, ⟨13, true, (87943/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [84, 78, 13], ⟨346, true, (70837/200000)⟩⟩, ⟨.polynomial 44, [79, 78, 12], ⟨368, true, (148857/500000)⟩⟩, ⟨.polynomial 1, [107, 22, 102, 94, 69], ⟨235, true, (139429/500000)⟩⟩, ⟨.polynomial 5, [84, 1, 23, 83, 59], ⟨356, true, (244457/1000000)⟩⟩, ⟨.polynomial 6, [12, 80, 31, 87, 61], ⟨48, true, (76457/500000)⟩⟩, ⟨.polynomial 57, [4, 81, 88, 40, 62], ⟨468, true, (109987/1000000)⟩⟩, ⟨.polynomial 9, [13, 79, 102, 87, 70], ⟨139, true, (24841/200000)⟩⟩, ⟨.polynomial 58, [99, 62, 8, 90, 63], ⟨248, true, (263/2500)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (263/2500)⟩, ⟨139, true, (24841/200000)⟩, ⟨468, true, (109987/1000000)⟩, ⟨48, true, (76457/500000)⟩, ⟨356, true, (244457/1000000)⟩, ⟨235, true, (139429/500000)⟩, ⟨368, true, (148857/500000)⟩, ⟨346, true, (70837/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨248, true, (263/2500)⟩, ⟨139, true, (24841/200000)⟩, ⟨468, true, (109987/1000000)⟩, ⟨48, true, (76457/500000)⟩, ⟨356, true, (244457/1000000)⟩, ⟨235, true, (139429/500000)⟩, ⟨368, true, (148857/500000)⟩, ⟨346, true, (70837/200000)⟩, ⟨289, true, (406771/1000000)⟩, ⟨127, true, (319351/1000000)⟩, ⟨249, true, (410289/1000000)⟩, ⟨239, true, (177311/500000)⟩, ⟨123, true, (344409/1000000)⟩, ⟨49, true, (172431/500000)⟩, ⟨34, true, (385279/1000000)⟩, ⟨345, true, (124491/1000000)⟩, ⟨16, true, (124367/1000000)⟩, ⟨169, true, (19211/200000)⟩, ⟨138, true, (47817/125000)⟩, ⟨259, true, (64599/200000)⟩, ⟨234, true, (316377/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨578, true, (29427/250000)⟩, ⟨246, true, (158427/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 20, 27, 30, 32, 34, 35, 39, 40, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [53, 13, 17, 14, 1, 70, 39], ⟨369, true, (107081/1000000)⟩⟩, ⟨.polynomial 48, [21, 17, 59, 74, 13, 71, 33], ⟨36, true, (27527/200000)⟩⟩, ⟨.polynomial 49, [60, 62, 55, 12, 9, 63, 35], ⟨146, true, (159837/1000000)⟩⟩, ⟨.polynomial 50, [56, 11, 9, 64, 21, 63, 36], ⟨168, true, (26851/200000)⟩⟩, ⟨.polynomial 14, [25, 57, 73, 62, 74, 58, 46], ⟨456, true, (101977/500000)⟩⟩, ⟨.polynomial 16, [28, 6, 65, 63, 15, 58, 40], ⟨469, true, (32453/200000)⟩⟩, ⟨.polynomial 51, [54, 18, 65, 64, 6, 58, 36], ⟨247, true, (131989/1000000)⟩⟩, ⟨.polynomial 17, [70, 8, 67, 61, 26, 60, 42], ⟨569, true, (34413/250000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (34413/250000)⟩, ⟨247, true, (131989/1000000)⟩, ⟨469, true, (32453/200000)⟩, ⟨456, true, (101977/500000)⟩, ⟨168, true, (26851/200000)⟩, ⟨146, true, (159837/1000000)⟩, ⟨36, true, (27527/200000)⟩, ⟨369, true, (107081/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 52, [85, 3, 13, 78, 83, 15, 51], ⟨246, true, (16397/100000)⟩⟩, ⟨.polynomial 21, [86, 31, 81, 68, 84, 59, 45], ⟨78, true, (22883/200000)⟩⟩, ⟨.polynomial 22, [25, 0, 31, 60, 82, 58, 54], ⟨578, true, (119547/1000000)⟩⟩, ⟨.polynomial 23, [69, 70, 75, 61, 23, 59, 48], ⟨178, true, (49451/250000)⟩⟩, ⟨.polynomial 53, [67, 71, 22, 62, 23, 60, 49], ⟨789, true, (142461/1000000)⟩⟩, ⟨.polynomial 24, [11, 29, 66], ⟨13, true, (177501/500000)⟩⟩, ⟨.polynomial 25, [84, 83, 9], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 26, [81, 8, 72], ⟨234, true, (317989/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (317989/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨13, true, (177501/500000)⟩, ⟨789, true, (142461/1000000)⟩, ⟨178, true, (49451/250000)⟩, ⟨578, true, (119547/1000000)⟩, ⟨78, true, (22883/200000)⟩, ⟨246, true, (16397/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [7, 76, 10], ⟨249, true, (83847/200000)⟩⟩, ⟨.polynomial 28, [80, 77, 9], ⟨259, true, (80913/250000)⟩⟩, ⟨.polynomial 31, [70, 68, 6], ⟨138, true, (95951/250000)⟩⟩, ⟨.polynomial 32, [25, 53], ⟨268, true, (171583/1000000)⟩⟩, ⟨.polynomial 59, [36, 48], ⟨69, true, (18819/200000)⟩⟩, ⟨.polynomial 54, [27, 48], ⟨358, true, (29857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 26, 91, 20, 90, 23, 69], ⟨169, true, (9631/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [63, 18, 92, 93, 66, 38], ⟨356, false, (122497/200000)⟩⟩]
def state17 : List Endpoint := [⟨356, false, (122497/200000)⟩, ⟨169, true, (9631/100000)⟩, ⟨358, true, (29857/250000)⟩, ⟨69, true, (18819/200000)⟩, ⟨268, true, (171583/1000000)⟩, ⟨138, true, (95951/250000)⟩, ⟨259, true, (80913/250000)⟩, ⟨249, true, (83847/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [63, 21, 40, 94, 101, 8, 36], ⟨236, true, (161211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [64, 22, 41, 95, 49, 18, 34], ⟨267, true, (6771/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [60, 76, 85, 92, 102, 40, 29], ⟨47, true, (51807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [61, 77, 86, 93, 18, 34, 29], ⟨467, true, (17397/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 27, 88, 3, 102, 14, 96], ⟨16, true, (125359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [61, 26, 91, 20, 88, 77, 17], ⟨678, true, (56303/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [55, 76, 4, 92, 38, 75, 17], ⟨689, true, (147419/1000000)⟩⟩, ⟨.polynomial 55, [16, 74], ⟨345, true, (1251/10000)⟩⟩]
def state18 : List Endpoint := [⟨345, true, (1251/10000)⟩, ⟨689, true, (147419/1000000)⟩, ⟨678, true, (56303/500000)⟩, ⟨16, true, (125359/1000000)⟩, ⟨467, true, (17397/100000)⟩, ⟨47, true, (51807/250000)⟩, ⟨267, true, (6771/50000)⟩, ⟨236, true, (161211/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨345, true, (1251/10000)⟩, ⟨689, true, (147419/1000000)⟩, ⟨678, true, (56303/500000)⟩, ⟨16, true, (125359/1000000)⟩, ⟨467, true, (17397/100000)⟩, ⟨47, true, (51807/250000)⟩, ⟨267, true, (6771/50000)⟩, ⟨236, true, (161211/1000000)⟩, ⟨356, false, (122497/200000)⟩, ⟨169, true, (9631/100000)⟩, ⟨358, true, (29857/250000)⟩, ⟨69, true, (18819/200000)⟩, ⟨268, true, (171583/1000000)⟩, ⟨138, true, (95951/250000)⟩, ⟨259, true, (80913/250000)⟩, ⟨249, true, (83847/200000)⟩, ⟨234, true, (317989/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨578, true, (119547/1000000)⟩, ⟨246, true, (16397/100000)⟩, ⟨469, true, (32453/200000)⟩, ⟨456, true, (101977/500000)⟩, ⟨168, true, (26851/200000)⟩, ⟨36, true, (27527/200000)⟩, ⟨369, true, (107081/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 26, 27, 28, 30, 31, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 34, [71, 5, 57], ⟨34, true, (98307/250000)⟩⟩, ⟨.polynomial 35, [24, 4, 54], ⟨13, true, (177997/500000)⟩⟩, ⟨.polynomial 36, [72, 13, 22], ⟨49, true, (4367/12500)⟩⟩, ⟨.polynomial 37, [10, 65, 56], ⟨123, true, (347211/1000000)⟩⟩, ⟨.polynomial 38, [11, 64, 28], ⟨239, true, (90323/250000)⟩⟩, ⟨.polynomial 41, [67, 11, 51], ⟨127, true, (16071/50000)⟩⟩, ⟨.polynomial 56, [68, 18, 28], ⟨128, true, (199419/500000)⟩⟩, ⟨.polynomial 42, [19, 67, 8], ⟨289, true, (206001/500000)⟩⟩]
def state19 : List Endpoint := [⟨289, true, (206001/500000)⟩, ⟨128, true, (199419/500000)⟩, ⟨127, true, (16071/50000)⟩, ⟨239, true, (90323/250000)⟩, ⟨123, true, (347211/1000000)⟩, ⟨49, true, (4367/12500)⟩, ⟨13, true, (177997/500000)⟩, ⟨34, true, (98307/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [65, 59, 12], ⟨346, true, (35997/100000)⟩⟩, ⟨.polynomial 44, [60, 59, 11], ⟨368, true, (149303/500000)⟩⟩, ⟨.polynomial 1, [87, 20, 82, 75, 51], ⟨235, true, (8721/31250)⟩⟩, ⟨.polynomial 5, [65, 1, 21, 64, 41], ⟨356, true, (122659/500000)⟩⟩, ⟨.polynomial 6, [11, 61, 29, 68, 43], ⟨48, true, (154861/1000000)⟩⟩, ⟨.polynomial 57, [4, 62, 69, 34, 44], ⟨468, true, (55753/500000)⟩⟩, ⟨.polynomial 9, [12, 61, 82, 68, 52], ⟨139, true, (78/625)⟩⟩, ⟨.polynomial 58, [80, 44, 8, 71, 45], ⟨248, true, (105979/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (105979/1000000)⟩, ⟨139, true, (78/625)⟩, ⟨468, true, (55753/500000)⟩, ⟨48, true, (154861/1000000)⟩, ⟨356, true, (122659/500000)⟩, ⟨235, true, (8721/31250)⟩, ⟨368, true, (149303/500000)⟩, ⟨346, true, (35997/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [69, 13, 25, 15, 1, 86, 55], ⟨369, true, (108857/1000000)⟩⟩, ⟨.polynomial 48, [33, 20, 75, 90, 13, 87, 49], ⟨36, true, (3463/25000)⟩⟩, ⟨.polynomial 49, [76, 78, 71, 33, 9, 79, 51], ⟨146, true, (20207/125000)⟩⟩, ⟨.polynomial 50, [72, 11, 9, 80, 32, 79, 52], ⟨168, true, (2112/15625)⟩⟩, ⟨.polynomial 14, [37, 73, 89, 78, 90, 74, 62], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 16, [40, 6, 81, 79, 36, 74, 56], ⟨469, true, (164717/1000000)⟩⟩, ⟨.polynomial 51, [70, 18, 81, 80, 6, 74, 52], ⟨247, true, (16559/125000)⟩⟩, ⟨.polynomial 17, [86, 8, 83, 77, 37, 76, 58], ⟨569, true, (34457/250000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (34457/250000)⟩, ⟨247, true, (16559/125000)⟩, ⟨469, true, (164717/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨168, true, (2112/15625)⟩, ⟨146, true, (20207/125000)⟩, ⟨36, true, (3463/25000)⟩, ⟨369, true, (108857/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [101, 3, 13, 94, 99, 15, 67], ⟨246, true, (165863/1000000)⟩⟩, ⟨.polynomial 21, [102, 43, 97, 84, 100, 75, 61], ⟨78, true, (57321/500000)⟩⟩, ⟨.polynomial 22, [26, 0, 43, 76, 98, 74, 70], ⟨578, true, (29969/250000)⟩⟩, ⟨.polynomial 23, [85, 86, 91, 77, 23, 75, 64], ⟨178, true, (198199/1000000)⟩⟩, ⟨.polynomial 53, [83, 87, 43, 78, 23, 76, 65], ⟨789, true, (72331/500000)⟩⟩, ⟨.polynomial 24, [11, 32, 82], ⟨13, true, (356879/1000000)⟩⟩, ⟨.polynomial 25, [100, 99, 9], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 26, [97, 8, 88], ⟨234, true, (39809/125000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (39809/125000)⟩, ⟨45, true, (195111/500000)⟩, ⟨13, true, (356879/1000000)⟩, ⟨789, true, (72331/500000)⟩, ⟨178, true, (198199/1000000)⟩, ⟨578, true, (29969/250000)⟩, ⟨78, true, (57321/500000)⟩, ⟨246, true, (165863/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [7, 92, 10], ⟨249, true, (21179/50000)⟩⟩, ⟨.polynomial 28, [96, 93, 9], ⟨259, true, (80957/250000)⟩⟩, ⟨.polynomial 31, [86, 84, 6], ⟨138, true, (384199/1000000)⟩⟩, ⟨.polynomial 32, [25, 69], ⟨268, true, (172097/1000000)⟩⟩, ⟨.polynomial 59, [39, 64], ⟨69, true, (47423/500000)⟩⟩, ⟨.polynomial 54, [27, 45], ⟨358, true, (59913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 26, 107, 20, 106, 23, 85], ⟨169, true, (48187/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [79, 18, 108, 109, 82, 39], ⟨356, false, (612399/1000000)⟩⟩]
def state23 : List Endpoint := [⟨356, false, (612399/1000000)⟩, ⟨169, true, (48187/500000)⟩, ⟨358, true, (59913/500000)⟩, ⟨69, true, (47423/500000)⟩, ⟨268, true, (172097/1000000)⟩, ⟨138, true, (384199/1000000)⟩, ⟨259, true, (80957/250000)⟩, ⟨249, true, (21179/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨356, false, (612399/1000000)⟩, ⟨169, true, (48187/500000)⟩, ⟨358, true, (59913/500000)⟩, ⟨69, true, (47423/500000)⟩, ⟨268, true, (172097/1000000)⟩, ⟨138, true, (384199/1000000)⟩, ⟨259, true, (80957/250000)⟩, ⟨249, true, (21179/50000)⟩, ⟨234, true, (39809/125000)⟩, ⟨45, true, (195111/500000)⟩, ⟨13, true, (356879/1000000)⟩, ⟨789, true, (72331/500000)⟩, ⟨178, true, (198199/1000000)⟩, ⟨578, true, (29969/250000)⟩, ⟨246, true, (165863/1000000)⟩, ⟨247, true, (16559/125000)⟩, ⟨469, true, (164717/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨168, true, (2112/15625)⟩, ⟨146, true, (20207/125000)⟩, ⟨36, true, (3463/25000)⟩, ⟨369, true, (108857/1000000)⟩, ⟨468, true, (55753/500000)⟩, ⟨48, true, (154861/1000000)⟩, ⟨346, true, (35997/100000)⟩, ⟨289, true, (206001/500000)⟩, ⟨127, true, (16071/50000)⟩, ⟨123, true, (347211/1000000)⟩, ⟨34, true, (98307/250000)⟩, ⟨16, true, (125359/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 31, 32, 34, 36, 39, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [44, 19, 29, 75, 82, 8, 27], ⟨236, true, (80967/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [45, 20, 30, 76, 31, 16, 27], ⟨267, true, (135793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [41, 57, 66, 73, 83, 30, 25], ⟨47, true, (42009/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [42, 58, 67, 74, 17, 27, 25], ⟨467, true, (35297/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 25, 69, 3, 83, 14, 77], ⟨16, true, (125591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [42, 24, 72, 19, 69, 58, 17], ⟨678, true, (112907/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [37, 57, 4, 73, 31, 56, 17], ⟨689, true, (37133/250000)⟩⟩, ⟨.polynomial 55, [16, 55], ⟨345, true, (62593/500000)⟩⟩]
def state24 : List Endpoint := [⟨345, true, (62593/500000)⟩, ⟨689, true, (37133/250000)⟩, ⟨678, true, (112907/1000000)⟩, ⟨16, true, (125591/1000000)⟩, ⟨467, true, (35297/200000)⟩, ⟨47, true, (42009/200000)⟩, ⟨267, true, (135793/1000000)⟩, ⟨236, true, (80967/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [84, 5, 70], ⟨34, true, (79209/200000)⟩⟩, ⟨.polynomial 35, [29, 4, 67], ⟨13, true, (357111/1000000)⟩⟩, ⟨.polynomial 36, [85, 13, 26], ⟨49, true, (352563/1000000)⟩⟩, ⟨.polynomial 37, [10, 78, 69], ⟨123, true, (173967/500000)⟩⟩, ⟨.polynomial 38, [11, 77, 33], ⟨239, true, (363791/1000000)⟩⟩, ⟨.polynomial 41, [80, 11, 64], ⟨127, true, (321793/1000000)⟩⟩, ⟨.polynomial 56, [81, 18, 32], ⟨128, true, (80053/200000)⟩⟩, ⟨.polynomial 42, [19, 80, 8], ⟨289, true, (413629/1000000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (413629/1000000)⟩, ⟨128, true, (80053/200000)⟩, ⟨127, true, (321793/1000000)⟩, ⟨239, true, (363791/1000000)⟩, ⟨123, true, (173967/500000)⟩, ⟨49, true, (352563/1000000)⟩, ⟨13, true, (357111/1000000)⟩, ⟨34, true, (79209/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [78, 72, 12], ⟨346, true, (72497/200000)⟩⟩, ⟨.polynomial 44, [73, 72, 11], ⟨368, true, (298907/1000000)⟩⟩, ⟨.polynomial 1, [100, 20, 95, 88, 64], ⟨235, true, (279137/1000000)⟩⟩, ⟨.polynomial 5, [78, 1, 21, 77, 54], ⟨356, true, (245603/1000000)⟩⟩, ⟨.polynomial 6, [11, 74, 29, 81, 56], ⟨48, true, (155471/1000000)⟩⟩, ⟨.polynomial 57, [4, 75, 82, 38, 57], ⟨468, true, (112057/1000000)⟩⟩, ⟨.polynomial 9, [12, 74, 95, 81, 65], ⟨139, true, (124957/1000000)⟩⟩, ⟨.polynomial 58, [93, 57, 8, 84, 58], ⟨248, true, (26543/250000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (26543/250000)⟩, ⟨139, true, (124957/1000000)⟩, ⟨468, true, (112057/1000000)⟩, ⟨48, true, (155471/1000000)⟩, ⟨356, true, (245603/1000000)⟩, ⟨235, true, (279137/1000000)⟩, ⟨368, true, (298907/1000000)⟩, ⟨346, true, (72497/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [82, 13, 25, 15, 1, 99, 68], ⟨369, true, (54833/500000)⟩⟩, ⟨.polynomial 48, [33, 20, 88, 103, 13, 100, 62], ⟨36, true, (138751/1000000)⟩⟩, ⟨.polynomial 49, [89, 91, 84, 33, 9, 92, 64], ⟨146, true, (162503/1000000)⟩⟩, ⟨.polynomial 50, [85, 11, 9, 93, 32, 92, 65], ⟨168, true, (27091/200000)⟩⟩, ⟨.polynomial 14, [37, 86, 102, 91, 103, 87, 75], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 16, [43, 6, 94, 92, 36, 87, 69], ⟨469, true, (165727/1000000)⟩⟩, ⟨.polynomial 51, [83, 18, 94, 93, 6, 87, 65], ⟨247, true, (33149/250000)⟩⟩, ⟨.polynomial 17, [99, 8, 96, 90, 37, 89, 71], ⟨569, true, (1103/8000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (1103/8000)⟩, ⟨247, true, (33149/250000)⟩, ⟨469, true, (165727/1000000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨168, true, (27091/200000)⟩, ⟨146, true, (162503/1000000)⟩, ⟨36, true, (138751/1000000)⟩, ⟨369, true, (54833/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨569, true, (1103/8000)⟩, ⟨247, true, (33149/250000)⟩, ⟨469, true, (165727/1000000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨168, true, (27091/200000)⟩, ⟨146, true, (162503/1000000)⟩, ⟨36, true, (138751/1000000)⟩, ⟨369, true, (54833/500000)⟩, ⟨139, true, (124957/1000000)⟩, ⟨468, true, (112057/1000000)⟩, ⟨48, true, (155471/1000000)⟩, ⟨356, true, (245603/1000000)⟩, ⟨235, true, (279137/1000000)⟩, ⟨368, true, (298907/1000000)⟩, ⟨346, true, (72497/200000)⟩, ⟨289, true, (413629/1000000)⟩, ⟨127, true, (321793/1000000)⟩, ⟨239, true, (363791/1000000)⟩, ⟨123, true, (173967/500000)⟩, ⟨34, true, (79209/200000)⟩, ⟨345, true, (62593/500000)⟩, ⟨16, true, (125591/1000000)⟩, ⟨356, false, (612399/1000000)⟩, ⟨249, true, (21179/50000)⟩, ⟨45, true, (195111/500000)⟩, ⟨578, true, (29969/250000)⟩, ⟨27, true, (52141/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 27, 32, 39, 41, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [78, 3, 12, 71, 76, 14, 44], ⟨246, true, (83337/500000)⟩⟩, ⟨.polynomial 21, [79, 26, 74, 61, 77, 52, 38], ⟨78, true, (57341/500000)⟩⟩, ⟨.polynomial 22, [22, 0, 26, 53, 75, 51, 47], ⟨578, true, (29981/250000)⟩⟩, ⟨.polynomial 23, [62, 63, 68, 54, 21, 52, 41], ⟨178, true, (198301/1000000)⟩⟩, ⟨.polynomial 53, [60, 64, 27, 55, 21, 53, 42], ⟨789, true, (72813/500000)⟩⟩, ⟨.polynomial 24, [11, 26, 59], ⟨13, true, (178671/500000)⟩⟩, ⟨.polynomial 25, [77, 76, 9], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 26, [74, 8, 65], ⟨234, true, (79649/250000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (79649/250000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨13, true, (178671/500000)⟩, ⟨789, true, (72813/500000)⟩, ⟨178, true, (198301/1000000)⟩, ⟨578, true, (29981/250000)⟩, ⟨78, true, (57341/500000)⟩, ⟨246, true, (83337/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [7, 69, 10], ⟨249, true, (425401/1000000)⟩⟩, ⟨.polynomial 28, [73, 70, 9], ⟨259, true, (2591/8000)⟩⟩, ⟨.polynomial 31, [63, 61, 6], ⟨138, true, (384301/1000000)⟩⟩, ⟨.polynomial 32, [24, 46], ⟨268, true, (172271/1000000)⟩⟩, ⟨.polynomial 59, [33, 41], ⟨69, true, (95021/1000000)⟩⟩, ⟨.polynomial 54, [26, 35], ⟨358, true, (29993/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 25, 84, 20, 83, 22, 62], ⟨169, true, (9639/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [56, 18, 85, 86, 59, 35], ⟨356, false, (612387/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, false, (612387/1000000)⟩, ⟨169, true, (9639/100000)⟩, ⟨358, true, (29993/250000)⟩, ⟨69, true, (95021/1000000)⟩, ⟨268, true, (172271/1000000)⟩, ⟨138, true, (384301/1000000)⟩, ⟨259, true, (2591/8000)⟩, ⟨249, true, (425401/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [56, 21, 37, 87, 94, 8, 34], ⟨236, true, (162113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [57, 22, 38, 88, 43, 18, 33], ⟨267, true, (33967/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [53, 69, 78, 85, 95, 37, 28], ⟨47, true, (105499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [54, 70, 79, 86, 18, 33, 28], ⟨467, true, (177513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 27, 81, 3, 95, 14, 89], ⟨16, true, (7853/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [54, 26, 84, 20, 81, 70, 17], ⟨678, true, (1766/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [49, 69, 4, 85, 37, 68, 17], ⟨689, true, (148921/1000000)⟩⟩, ⟨.polynomial 55, [16, 67], ⟨345, true, (62599/500000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (62599/500000)⟩, ⟨689, true, (148921/1000000)⟩, ⟨678, true, (1766/15625)⟩, ⟨16, true, (7853/62500)⟩, ⟨467, true, (177513/1000000)⟩, ⟨47, true, (105499/500000)⟩, ⟨267, true, (33967/250000)⟩, ⟨236, true, (162113/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [96, 5, 82], ⟨34, true, (198499/500000)⟩⟩, ⟨.polynomial 35, [31, 4, 79], ⟨13, true, (357399/1000000)⟩⟩, ⟨.polynomial 36, [97, 13, 28], ⟨49, true, (88437/250000)⟩⟩, ⟨.polynomial 37, [10, 90, 81], ⟨123, true, (348113/1000000)⟩⟩, ⟨.polynomial 38, [11, 89, 35], ⟨239, true, (364779/1000000)⟩⟩, ⟨.polynomial 41, [92, 11, 76], ⟨127, true, (80467/250000)⟩⟩, ⟨.polynomial 56, [93, 18, 34], ⟨128, true, (200363/500000)⟩⟩, ⟨.polynomial 42, [19, 92, 8], ⟨289, true, (25887/62500)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (25887/62500)⟩, ⟨128, true, (200363/500000)⟩, ⟨127, true, (80467/250000)⟩, ⟨239, true, (364779/1000000)⟩, ⟨123, true, (348113/1000000)⟩, ⟨49, true, (88437/250000)⟩, ⟨13, true, (357399/1000000)⟩, ⟨34, true, (198499/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨289, true, (25887/62500)⟩, ⟨128, true, (200363/500000)⟩, ⟨127, true, (80467/250000)⟩, ⟨239, true, (364779/1000000)⟩, ⟨123, true, (348113/1000000)⟩, ⟨49, true, (88437/250000)⟩, ⟨13, true, (357399/1000000)⟩, ⟨34, true, (198499/500000)⟩, ⟨345, true, (62599/500000)⟩, ⟨678, true, (1766/15625)⟩, ⟨16, true, (7853/62500)⟩, ⟨467, true, (177513/1000000)⟩, ⟨356, false, (612387/1000000)⟩, ⟨169, true, (9639/100000)⟩, ⟨358, true, (29993/250000)⟩, ⟨138, true, (384301/1000000)⟩, ⟨259, true, (2591/8000)⟩, ⟨249, true, (425401/1000000)⟩, ⟨234, true, (79649/250000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨578, true, (29981/250000)⟩, ⟨246, true, (83337/500000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 21, 22, 23, 24, 25, 29, 31, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [55, 49, 11], ⟨346, true, (363513/1000000)⟩⟩, ⟨.polynomial 44, [50, 49, 10], ⟨368, true, (18689/62500)⟩⟩, ⟨.polynomial 1, [77, 16, 72, 65, 41], ⟨235, true, (279161/1000000)⟩⟩, ⟨.polynomial 5, [55, 1, 17, 54, 31], ⟨356, true, (15357/62500)⟩⟩, ⟨.polynomial 6, [11, 51, 23, 58, 33], ⟨48, true, (155667/1000000)⟩⟩, ⟨.polynomial 57, [4, 52, 59, 27, 34], ⟨468, true, (112267/1000000)⟩⟩, ⟨.polynomial 9, [12, 51, 72, 58, 42], ⟨139, true, (62499/500000)⟩⟩, ⟨.polynomial 58, [70, 34, 8, 61, 35], ⟨248, true, (53117/500000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (53117/500000)⟩, ⟨139, true, (62499/500000)⟩, ⟨468, true, (112267/1000000)⟩, ⟨48, true, (155667/1000000)⟩, ⟨356, true, (15357/62500)⟩, ⟨235, true, (279161/1000000)⟩, ⟨368, true, (18689/62500)⟩, ⟨346, true, (363513/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [59, 13, 21, 15, 1, 76, 45], ⟨369, true, (27487/250000)⟩⟩, ⟨.polynomial 48, [27, 19, 65, 80, 13, 77, 39], ⟨36, true, (17351/125000)⟩⟩, ⟨.polynomial 49, [66, 68, 61, 27, 9, 69, 41], ⟨146, true, (32571/200000)⟩⟩, ⟨.polynomial 50, [62, 11, 9, 70, 26, 69, 42], ⟨168, true, (2118/15625)⟩⟩, ⟨.polynomial 14, [31, 63, 79, 68, 80, 64, 52], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 16, [34, 6, 71, 69, 30, 64, 46], ⟨469, true, (166147/1000000)⟩⟩, ⟨.polynomial 51, [60, 18, 71, 70, 6, 64, 42], ⟨247, true, (33157/250000)⟩⟩, ⟨.polynomial 17, [76, 8, 73, 67, 31, 66, 48], ⟨569, true, (137887/1000000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (137887/1000000)⟩, ⟨247, true, (33157/250000)⟩, ⟨469, true, (166147/1000000)⟩, ⟨456, true, (40853/200000)⟩, ⟨168, true, (2118/15625)⟩, ⟨146, true, (32571/200000)⟩, ⟨36, true, (17351/125000)⟩, ⟨369, true, (27487/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [91, 3, 13, 84, 89, 15, 57], ⟨246, true, (41751/250000)⟩⟩, ⟨.polynomial 21, [92, 37, 87, 74, 90, 65, 51], ⟨78, true, (1792/15625)⟩⟩, ⟨.polynomial 22, [26, 0, 37, 66, 88, 64, 60], ⟨578, true, (119931/1000000)⟩⟩, ⟨.polynomial 23, [75, 76, 81, 67, 23, 65, 54], ⟨178, true, (99163/500000)⟩⟩, ⟨.polynomial 53, [73, 77, 37, 68, 23, 66, 55], ⟨789, true, (73011/500000)⟩⟩, ⟨.polynomial 24, [11, 31, 72], ⟨13, true, (22341/62500)⟩⟩, ⟨.polynomial 25, [90, 89, 9], ⟨45, true, (78053/200000)⟩⟩, ⟨.polynomial 26, [87, 8, 78], ⟨234, true, (79657/250000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (79657/250000)⟩, ⟨45, true, (78053/200000)⟩, ⟨13, true, (22341/62500)⟩, ⟨789, true, (73011/500000)⟩, ⟨178, true, (99163/500000)⟩, ⟨578, true, (119931/1000000)⟩, ⟨78, true, (1792/15625)⟩, ⟨246, true, (41751/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [7, 82, 10], ⟨249, true, (426151/1000000)⟩⟩, ⟨.polynomial 28, [86, 83, 9], ⟨259, true, (323887/1000000)⟩⟩, ⟨.polynomial 31, [76, 74, 6], ⟨138, true, (192163/500000)⟩⟩, ⟨.polynomial 32, [25, 59], ⟨268, true, (86169/500000)⟩⟩, ⟨.polynomial 59, [38, 54], ⟨69, true, (19013/200000)⟩⟩, ⟨.polynomial 54, [27, 41], ⟨358, true, (60011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 26, 97, 20, 96, 23, 75], ⟨169, true, (19279/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 18, 98, 99, 72, 39], ⟨356, false, (122477/200000)⟩⟩]
def state35 : List Endpoint := [⟨356, false, (122477/200000)⟩, ⟨169, true, (19279/200000)⟩, ⟨358, true, (60011/500000)⟩, ⟨69, true, (19013/200000)⟩, ⟨268, true, (86169/500000)⟩, ⟨138, true, (192163/500000)⟩, ⟨259, true, (323887/1000000)⟩, ⟨249, true, (426151/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [69, 21, 42, 100, 107, 8, 36], ⟨236, true, (81079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [70, 22, 43, 101, 56, 18, 35], ⟨267, true, (27177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [66, 82, 91, 98, 108, 41, 29], ⟨47, true, (105657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [67, 83, 92, 99, 18, 34, 29], ⟨467, true, (44481/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 27, 94, 3, 108, 14, 102], ⟨16, true, (62831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [67, 26, 97, 20, 94, 83, 17], ⟨678, true, (28267/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [62, 82, 4, 98, 38, 81, 17], ⟨689, true, (18633/125000)⟩⟩, ⟨.polynomial 34, [108, 4, 94], ⟨34, true, (198657/500000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (198657/500000)⟩, ⟨689, true, (18633/125000)⟩, ⟨678, true, (28267/250000)⟩, ⟨16, true, (62831/500000)⟩, ⟨467, true, (44481/250000)⟩, ⟨47, true, (105657/500000)⟩, ⟨267, true, (27177/200000)⟩, ⟨236, true, (81079/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨34, true, (198657/500000)⟩, ⟨689, true, (18633/125000)⟩, ⟨678, true, (28267/250000)⟩, ⟨16, true, (62831/500000)⟩, ⟨467, true, (44481/250000)⟩, ⟨236, true, (81079/500000)⟩, ⟨356, false, (122477/200000)⟩, ⟨169, true, (19279/200000)⟩, ⟨358, true, (60011/500000)⟩, ⟨69, true, (19013/200000)⟩, ⟨268, true, (86169/500000)⟩, ⟨138, true, (192163/500000)⟩, ⟨259, true, (323887/1000000)⟩, ⟨249, true, (426151/1000000)⟩, ⟨234, true, (79657/250000)⟩, ⟨45, true, (78053/200000)⟩, ⟨578, true, (119931/1000000)⟩, ⟨246, true, (41751/250000)⟩, ⟨469, true, (166147/1000000)⟩, ⟨456, true, (40853/200000)⟩, ⟨168, true, (2118/15625)⟩, ⟨36, true, (17351/125000)⟩, ⟨146, false, (130963/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 26, 27, 28, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [21, 3, 45], ⟨13, true, (35747/100000)⟩⟩, ⟨.polynomial 36, [62, 10, 19], ⟨49, true, (88553/250000)⟩⟩, ⟨.polynomial 37, [7, 55, 47], ⟨123, true, (174079/500000)⟩⟩, ⟨.polynomial 56, [56, 13, 23], ⟨128, true, (40089/100000)⟩⟩, ⟨.polynomial 42, [14, 55, 5], ⟨289, true, (207201/500000)⟩⟩, ⟨.polynomial 43, [53, 48, 9], ⟨346, true, (90981/250000)⟩⟩, ⟨.polynomial 44, [49, 48, 8], ⟨368, true, (74767/250000)⟩⟩, ⟨.polynomial 1, [75, 15, 70, 63, 42], ⟨235, true, (279169/1000000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (279169/1000000)⟩, ⟨368, true, (74767/250000)⟩, ⟨346, true, (90981/250000)⟩, ⟨289, true, (207201/500000)⟩, ⟨128, true, (40089/100000)⟩, ⟨123, true, (174079/500000)⟩, ⟨49, true, (88553/250000)⟩, ⟨13, true, (35747/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 5, [54, 1, 16, 53, 33], ⟨356, true, (245753/1000000)⟩⟩, ⟨.polynomial 6, [9, 50, 24, 56, 35], ⟨48, true, (155731/1000000)⟩⟩, ⟨.polynomial 57, [4, 51, 57, 29, 36], ⟨468, true, (2247/20000)⟩⟩, ⟨.polynomial 9, [10, 50, 70, 57, 44], ⟨139, true, (7813/62500)⟩⟩, ⟨.polynomial 58, [68, 36, 8, 59, 37], ⟨248, true, (6641/62500)⟩⟩, ⟨.polynomial 47, [58, 11, 20, 13, 1, 74, 47], ⟨369, true, (2201/20000)⟩⟩, ⟨.polynomial 48, [28, 17, 63, 78, 11, 75, 41], ⟨36, true, (69411/500000)⟩⟩, ⟨.polynomial 49, [64, 66, 60, 28, 9, 67, 43], ⟨146, true, (162999/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (162999/1000000)⟩, ⟨36, true, (69411/500000)⟩, ⟨369, true, (2201/20000)⟩, ⟨248, true, (6641/62500)⟩, ⟨139, true, (7813/62500)⟩, ⟨468, true, (2247/20000)⟩, ⟨48, true, (155731/1000000)⟩, ⟨356, true, (245753/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 50, [61, 11, 9, 68, 27, 67, 44], ⟨168, true, (67793/500000)⟩⟩, ⟨.polynomial 14, [32, 62, 77, 66, 78, 63, 53], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 16, [35, 6, 69, 67, 31, 63, 48], ⟨469, true, (83159/500000)⟩⟩, ⟨.polynomial 51, [59, 16, 69, 68, 6, 63, 44], ⟨247, true, (132637/1000000)⟩⟩, ⟨.polynomial 17, [74, 8, 71, 66, 32, 65, 50], ⟨569, true, (137891/1000000)⟩⟩, ⟨.polynomial 52, [89, 3, 13, 82, 87, 15, 58], ⟨246, true, (5223/31250)⟩⟩, ⟨.polynomial 21, [90, 38, 85, 72, 88, 64, 53], ⟨78, true, (114689/1000000)⟩⟩, ⟨.polynomial 23, [72, 73, 78, 65, 20, 63, 55], ⟨178, true, (49583/250000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (49583/250000)⟩, ⟨78, true, (114689/1000000)⟩, ⟨246, true, (5223/31250)⟩, ⟨569, true, (137891/1000000)⟩, ⟨247, true, (132637/1000000)⟩, ⟨469, true, (83159/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨168, true, (67793/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [9, 27, 69], ⟨13, true, (89371/250000)⟩⟩, ⟨.polynomial 26, [82, 5, 73], ⟨234, true, (318637/1000000)⟩⟩, ⟨.polynomial 27, [4, 77, 7], ⟨249, true, (213227/500000)⟩⟩, ⟨.polynomial 28, [81, 78, 6], ⟨259, true, (323891/1000000)⟩⟩, ⟨.polynomial 32, [21, 57], ⟨268, true, (43091/250000)⟩⟩, ⟨.polynomial 59, [32, 52], ⟨69, true, (3803/40000)⟩⟩, ⟨.polynomial 54, [23, 36], ⟨358, true, (3001/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 22, 91, 16, 90, 19, 70], ⟨169, true, (24099/250000)⟩⟩]
def state40 : List Endpoint := [⟨169, true, (24099/250000)⟩, ⟨358, true, (3001/25000)⟩, ⟨69, true, (3803/40000)⟩, ⟨268, true, (43091/250000)⟩, ⟨259, true, (323891/1000000)⟩, ⟨249, true, (213227/500000)⟩, ⟨234, true, (318637/1000000)⟩, ⟨13, true, (89371/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨169, true, (24099/250000)⟩, ⟨358, true, (3001/25000)⟩, ⟨69, true, (3803/40000)⟩, ⟨268, true, (43091/250000)⟩, ⟨259, true, (323891/1000000)⟩, ⟨249, true, (213227/500000)⟩, ⟨234, true, (318637/1000000)⟩, ⟨13, true, (89371/250000)⟩, ⟨178, true, (49583/250000)⟩, ⟨78, true, (114689/1000000)⟩, ⟨246, true, (5223/31250)⟩, ⟨469, true, (83159/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨168, true, (67793/500000)⟩, ⟨146, true, (162999/1000000)⟩, ⟨36, true, (69411/500000)⟩, ⟨369, true, (2201/20000)⟩, ⟨468, true, (2247/20000)⟩, ⟨48, true, (155731/1000000)⟩, ⟨346, true, (90981/250000)⟩, ⟨123, true, (174079/500000)⟩, ⟨34, true, (198657/500000)⟩, ⟨16, true, (62831/500000)⟩, ⟨356, false, (122477/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 26, 29, 32, 35, 38, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [34, 14, 22, 59, 66, 6, 20], ⟨236, true, (162169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [31, 42, 50, 57, 66, 22, 19], ⟨47, true, (105709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [32, 43, 51, 58, 12, 21, 19], ⟨467, true, (22261/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [32, 19, 53, 2, 66, 10, 61], ⟨16, true, (25133/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [32, 18, 56, 14, 53, 43, 12], ⟨678, true, (22617/200000)⟩⟩, ⟨.polynomial 34, [65, 3, 52], ⟨34, true, (198709/500000)⟩⟩, ⟨.polynomial 35, [21, 2, 50], ⟨13, true, (357487/1000000)⟩⟩, ⟨.polynomial 36, [66, 9, 18], ⟨49, true, (354393/1000000)⟩⟩]
def state41 : List Endpoint := [⟨49, true, (354393/1000000)⟩, ⟨13, true, (357487/1000000)⟩, ⟨34, true, (198709/500000)⟩, ⟨678, true, (22617/200000)⟩, ⟨16, true, (25133/200000)⟩, ⟨467, true, (22261/125000)⟩, ⟨47, true, (105709/500000)⟩, ⟨236, true, (162169/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [7, 60, 52], ⟨123, true, (348169/1000000)⟩⟩, ⟨.polynomial 56, [61, 12, 22], ⟨128, true, (8019/20000)⟩⟩, ⟨.polynomial 43, [57, 52, 7], ⟨346, true, (45511/125000)⟩⟩, ⟨.polynomial 44, [53, 52, 6], ⟨368, true, (59817/200000)⟩⟩, ⟨.polynomial 1, [78, 13, 73, 67, 47], ⟨235, true, (69793/250000)⟩⟩, ⟨.polynomial 57, [2, 53, 59, 25, 40], ⟨468, true, (56191/500000)⟩⟩, ⟨.polynomial 9, [7, 52, 72, 59, 47], ⟨139, true, (12501/100000)⟩⟩, ⟨.polynomial 58, [70, 40, 5, 61, 41], ⟨248, true, (13283/125000)⟩⟩]
def state42 : List Endpoint := [⟨248, true, (13283/125000)⟩, ⟨139, true, (12501/100000)⟩, ⟨468, true, (56191/500000)⟩, ⟨235, true, (69793/250000)⟩, ⟨368, true, (59817/200000)⟩, ⟨346, true, (45511/125000)⟩, ⟨128, true, (8019/20000)⟩, ⟨123, true, (348169/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [60, 8, 16, 10, 1, 75, 50], ⟨369, true, (55043/500000)⟩⟩, ⟨.polynomial 48, [23, 13, 65, 79, 8, 76, 45], ⟨36, true, (69413/500000)⟩⟩, ⟨.polynomial 49, [66, 68, 62, 23, 7, 69, 47], ⟨146, true, (10191/62500)⟩⟩, ⟨.polynomial 16, [29, 4, 69, 67, 24, 63, 50], ⟨469, true, (83193/500000)⟩⟩, ⟨.polynomial 51, [59, 11, 69, 68, 4, 63, 46], ⟨247, true, (829/6250)⟩⟩, ⟨.polynomial 52, [87, 33, 8, 80, 85, 10, 57], ⟨246, true, (167189/1000000)⟩⟩, ⟨.polynomial 23, [70, 71, 76, 63, 13, 61, 54], ⟨178, true, (99167/500000)⟩⟩, ⟨.polynomial 24, [5, 19, 67], ⟨13, true, (357491/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (357491/1000000)⟩, ⟨178, true, (99167/500000)⟩, ⟨246, true, (167189/1000000)⟩, ⟨247, true, (829/6250)⟩, ⟨469, true, (83193/500000)⟩, ⟨146, true, (10191/62500)⟩, ⟨36, true, (69413/500000)⟩, ⟨369, true, (55043/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨13, true, (357491/1000000)⟩, ⟨178, true, (99167/500000)⟩, ⟨246, true, (167189/1000000)⟩, ⟨247, true, (829/6250)⟩, ⟨469, true, (83193/500000)⟩, ⟨146, true, (10191/62500)⟩, ⟨36, true, (69413/500000)⟩, ⟨369, true, (55043/500000)⟩, ⟨468, true, (56191/500000)⟩, ⟨368, true, (59817/200000)⟩, ⟨346, true, (45511/125000)⟩, ⟨123, true, (348169/1000000)⟩, ⟨16, true, (25133/200000)⟩, ⟨259, true, (323891/1000000)⟩, ⟨78, true, (114689/1000000)⟩, ⟨456, true, (102133/500000)⟩, ⟨356, false, (122477/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 15, 20, 28, 33, 36, 47, 48, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 26, [44, 3, 36], ⟨234, true, (3983/12500)⟩⟩, ⟨.polynomial 27, [3, 40, 5], ⟨249, true, (17063/40000)⟩⟩, ⟨.polynomial 54, [11, 18], ⟨358, true, (120047/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [27, 8, 15, 50, 55, 2, 14], ⟨236, true, (40543/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,6, true⟩, [25, 35, 42, 48, 53, 10, 49], ⟨67, true, (102833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [26, 36, 43, 49, 7, 15, 13], ⟨467, true, (178153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 13, 45, 2, 56, 6, 52], ⟨16, true, (62833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [26, 12, 48, 9, 45, 36, 8], ⟨678, true, (28273/250000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (28273/250000)⟩, ⟨16, true, (62833/500000)⟩, ⟨467, true, (178153/1000000)⟩, ⟨67, true, (102833/1000000)⟩, ⟨236, true, (40543/250000)⟩, ⟨358, true, (120047/1000000)⟩, ⟨249, true, (17063/40000)⟩, ⟨234, true, (3983/12500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [14, 1, 41], ⟨13, true, (89373/250000)⟩⟩, ⟨.polynomial 60, [2, 4, 36], ⟨17, true, (321499/1000000)⟩⟩, ⟨.polynomial 37, [6, 51, 43], ⟨123, true, (87043/250000)⟩⟩, ⟨.polynomial 43, [47, 43, 5], ⟨346, true, (364153/1000000)⟩⟩, ⟨.polynomial 44, [44, 43, 4], ⟨368, true, (74773/250000)⟩⟩, ⟨.polynomial 1, [65, 10, 61, 56, 38], ⟨235, true, (279173/1000000)⟩⟩, ⟨.polynomial 57, [2, 44, 49, 29, 32], ⟨468, true, (22479/200000)⟩⟩, ⟨.polynomial 9, [6, 43, 61, 49, 38], ⟨139, true, (125011/1000000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (125011/1000000)⟩, ⟨468, true, (22479/200000)⟩, ⟨235, true, (279173/1000000)⟩, ⟨368, true, (74773/250000)⟩, ⟨346, true, (364153/1000000)⟩, ⟨123, true, (87043/250000)⟩, ⟨17, true, (321499/1000000)⟩, ⟨13, true, (89373/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [15, 9, 53, 65, 5, 63, 35], ⟨36, true, (138827/1000000)⟩⟩, ⟨.polynomial 49, [54, 56, 50, 15, 5, 57, 37], ⟨146, true, (163079/1000000)⟩⟩, ⟨.polynomial 16, [20, 2, 57, 55, 16, 51, 40], ⟨469, true, (166413/1000000)⟩⟩, ⟨.polynomial 17, [61, 3, 58, 53, 32, 52, 41], ⟨569, true, (34473/250000)⟩⟩, ⟨.polynomial 52, [72, 35, 6, 67, 71, 8, 46], ⟨246, true, (167209/1000000)⟩⟩, ⟨.polynomial 24, [4, 14, 54], ⟨13, true, (357493/1000000)⟩⟩, ⟨.polynomial 27, [1, 61, 3], ⟨249, true, (213311/500000)⟩⟩, ⟨.polynomial 28, [65, 62, 3], ⟨259, true, (80973/250000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (80973/250000)⟩, ⟨249, true, (213311/500000)⟩, ⟨13, true, (357493/1000000)⟩, ⟨246, true, (167209/1000000)⟩, ⟨569, true, (34473/250000)⟩, ⟨469, true, (166413/1000000)⟩, ⟨146, true, (163079/1000000)⟩, ⟨36, true, (138827/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨259, true, (80973/250000)⟩, ⟨249, true, (213311/500000)⟩, ⟨13, true, (357493/1000000)⟩, ⟨246, true, (167209/1000000)⟩, ⟨146, true, (163079/1000000)⟩, ⟨468, true, (22479/200000)⟩, ⟨368, true, (74773/250000)⟩, ⟨346, true, (364153/1000000)⟩, ⟨17, true, (321499/1000000)⟩, ⟨16, true, (62833/500000)⟩, ⟨178, true, (99167/500000)⟩, ⟨78, true, (114689/1000000)⟩, ⟨456, true, (102133/500000)⟩, ⟨356, false, (122477/200000)⟩, ⟨146, false, (130963/250000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 6, 9, 11, 12, 14, 17, 25, 38, 39, 40, 41, 43, 44, 45, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 74, 75, 76] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [6, 13], ⟨358, true, (2401/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [18, 24, 30, 35, 4, 8, 6], ⟨467, true, (178179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [17, 6, 34, 5, 31, 23, 12], ⟨678, true, (56547/500000)⟩⟩, ⟨.polynomial 43, [30, 27, 1], ⟨346, true, (364179/1000000)⟩⟩, ⟨.polynomial 44, [28, 27, 1], ⟨368, true, (149547/500000)⟩⟩, ⟨.polynomial 1, [45, 4, 42, 38, 23], ⟨235, true, (139587/500000)⟩⟩, ⟨.polynomial 49, [34, 36, 31, 7, 2, 37, 22], ⟨146, true, (10193/62500)⟩⟩, ⟨.polynomial 52, [47, 19, 1, 43, 46, 3, 26], ⟨246, true, (83609/500000)⟩⟩]
def state47 : List Endpoint := [⟨246, true, (83609/500000)⟩, ⟨146, true, (10193/62500)⟩, ⟨235, true, (139587/500000)⟩, ⟨368, true, (149547/500000)⟩, ⟨346, true, (364179/1000000)⟩, ⟨678, true, (56547/500000)⟩, ⟨467, true, (178179/1000000)⟩, ⟨358, true, (2401/20000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [23, 1, 40, 0, 37, 29, 18], ⟨678, true, (22619/200000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (22619/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-357493/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-80973/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-62833/500000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-321499/1000000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-22619/200000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-114689/1000000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (33443089/25000000)
end CoordinateRelation28
def factor28 : Polynomial := [((-130963/250000),[11]), ((20346789/25000000),[5, 10]), ((-20346789/25000000),[5]), ((130963/250000),[3, 10]), ((33443089/25000000),[7]), ((-33443089/25000000),[3, 6]), ((33443089/25000000),[6, 11]), ((-33443089/25000000),[7, 10])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (357493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((357493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (80973/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((80973/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (62833/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((62833/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (321499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((321499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (22619/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((22619/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (114689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((114689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (1367/2500) (3049/10000) (33443089/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (1367/2500) (149547/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (149547/500000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (130963/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((130963/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((156781/1000000),(276271/1000000)), ((67741/500000),(214019/1000000)), ((348891/500000),(724029/1000000)), ((348891/500000),(724029/1000000)), ((348891/500000),(724029/1000000)), ((348891/500000),(843219/1000000)), ((27981/125000),(5086/15625)), ((359831/1000000),(46217/100000)), ((285217/500000),(724029/1000000)), ((156781/1000000),(125237/500000)), ((120741/125000),1), ((87019/200000),(509399/1000000)), ((67741/500000),(413359/1000000)), ((832461/1000000),1)]

def box0 : Box := [((31/251),(117157/250000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(220/251)), ((132843/250000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((702049/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(552603/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(117157/250000)⟩, ⟨0,5,true,(132843/250000)⟩, ⟨1,1,false,(48971/125000)⟩, ⟨1,2,true,(76029/125000)⟩, ⟨1,11,true,(370523/1000000)⟩, ⟨2,12,false,(552603/1000000)⟩, ⟨3,2,false,(204049/250000)⟩, ⟨3,3,true,(151977/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(117157/250000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((132843/250000),(871191/1000000)), ((168073/1000000),(459611/1000000)), ((266669/1000000),(577851/1000000)), ((11749/31250),(845881/1000000)), ((134259/1000000),(133933/250000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(552603/1000000)), ((35491/50000),1)]
def cutGroup1 : List Cut := [⟨3,10,true,(879949/1000000)⟩, ⟨4,4,false,(1691/2000)⟩, ⟨5,5,false,(871191/1000000)⟩, ⟨5,13,true,(35491/50000)⟩, ⟨6,6,true,(168073/1000000)⟩, ⟨7,6,false,(459611/1000000)⟩, ⟨7,7,false,(577851/1000000)⟩, ⟨8,9,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(45999/100000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((132843/250000),(871191/1000000)), ((43301/200000),(459611/1000000)), ((931/3125),(577851/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(439647/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(552603/1000000)), ((35491/50000),1)]
def cutGroup2 : List Cut := [⟨9,8,false,(204049/250000)⟩, ⟨10,8,true,(53749/125000)⟩, ⟨11,9,false,(220597/500000)⟩, ⟨12,0,false,(45999/100000)⟩, ⟨12,7,true,(931/3125)⟩, ⟨13,9,false,(439647/1000000)⟩, ⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(461527/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134259/1000000),(45999/100000)), ((31/251),(48971/125000)), ((76029/125000),(814249/1000000)), ((151977/250000),(865363/1000000)), ((529671/1000000),(814249/1000000)), ((151977/250000),(871191/1000000)), ((43301/200000),(459611/1000000)), ((931/3125),(577851/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(552603/1000000)), ((35491/50000),1)]
def cutGroup3 : List Cut := [⟨15,9,false,(12629/31250)⟩, ⟨16,3,false,(871191/1000000)⟩, ⟨16,5,true,(151977/250000)⟩, ⟨17,4,false,(204049/250000)⟩, ⟨18,0,true,(134259/1000000)⟩, ⟨19,2,false,(814249/1000000)⟩, ⟨20,4,false,(814249/1000000)⟩, ⟨21,3,false,(865363/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(45999/100000)), ((31801/250000),(182023/500000)), ((76029/125000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((151977/250000),(865363/1000000)), ((43301/200000),(979/2500)), ((931/3125),(577851/1000000)), ((115879/250000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31801/250000),(552603/1000000)), ((35491/50000),1)]
def cutGroup4 : List Cut := [⟨22,5,false,(865363/1000000)⟩, ⟨23,12,true,(31801/250000)⟩, ⟨24,1,true,(31801/250000)⟩, ⟨25,8,true,(115879/250000)⟩, ⟨26,3,false,(814249/1000000)⟩, ⟨26,4,true,(151977/250000)⟩, ⟨27,1,false,(182023/500000)⟩, ⟨28,6,false,(979/2500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67681/500000),(426317/1000000)), ((127397/1000000),(329523/1000000)), ((612123/1000000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((151977/250000),(865363/1000000)), ((43301/200000),(979/2500)), ((931/3125),(577851/1000000)), ((115879/250000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((406201/1000000),(31657/55000)), ((127397/1000000),(490357/1000000)), ((35491/50000),1)]
def cutGroup5 : List Cut := [⟨29,0,true,(67681/500000)⟩, ⟨30,1,true,(127397/1000000)⟩, ⟨0,0,false,(426317/1000000)⟩, ⟨31,12,true,(127397/1000000)⟩, ⟨1,1,false,(329523/1000000)⟩, ⟨1,2,true,(612123/1000000)⟩, ⟨1,11,true,(406201/1000000)⟩, ⟨2,12,false,(490357/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67681/500000),(426317/1000000)), ((127397/1000000),(329523/1000000)), ((612123/1000000),(386043/500000)), ((645967/1000000),(814249/1000000)), ((151977/250000),(404289/500000)), ((151977/250000),(863473/1000000)), ((43301/200000),(979/2500)), ((931/3125),(500889/1000000)), ((115879/250000),(204049/250000)), ((134259/1000000),(12629/31250)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((127397/1000000),(490357/1000000)), ((784701/1000000),1)]
def cutGroup6 : List Cut := [⟨3,2,false,(386043/500000)⟩, ⟨3,3,true,(645967/1000000)⟩, ⟨3,10,true,(919837/1000000)⟩, ⟨3,11,false,(574483/1000000)⟩, ⟨4,4,false,(404289/500000)⟩, ⟨5,5,false,(863473/1000000)⟩, ⟨5,13,true,(784701/1000000)⟩, ⟨7,7,false,(500889/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67681/500000),(342101/1000000)), ((127397/1000000),(329523/1000000)), ((612123/1000000),(386043/500000)), ((645967/1000000),(814249/1000000)), ((151977/250000),(404289/500000)), ((645967/1000000),(863473/1000000)), ((220397/1000000),(979/2500)), ((33891/100000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((127397/1000000),(490357/1000000)), ((784701/1000000),1)]
def cutGroup7 : List Cut := [⟨8,9,true,(28851/200000)⟩, ⟨32,8,false,(770531/1000000)⟩, ⟨12,0,false,(342101/1000000)⟩, ⟨12,7,true,(33891/100000)⟩, ⟨14,6,true,(220397/1000000)⟩, ⟨15,8,true,(244133/500000)⟩, ⟨15,9,false,(87221/250000)⟩, ⟨16,5,true,(645967/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((28851/200000),(342101/1000000)), ((130711/1000000),(37319/125000)), ((612123/1000000),(386043/500000)), ((645967/1000000),(386043/500000)), ((645967/1000000),(386043/500000)), ((645967/1000000),(171149/200000)), ((220397/1000000),(979/2500)), ((33891/100000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((130711/1000000),(490357/1000000)), ((784701/1000000),1)]
def cutGroup8 : List Cut := [⟨17,4,false,(386043/500000)⟩, ⟨18,0,true,(28851/200000)⟩, ⟨22,5,false,(171149/200000)⟩, ⟨23,12,true,(130711/1000000)⟩, ⟨24,1,true,(130711/1000000)⟩, ⟨26,3,false,(386043/500000)⟩, ⟨26,4,true,(645967/1000000)⟩, ⟨27,1,false,(37319/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((29/200),(342101/1000000)), ((4089/31250),(8951/31250)), ((645967/1000000),(724029/1000000)), ((645967/1000000),(386043/500000)), ((645967/1000000),(386043/500000)), ((645967/1000000),(171149/200000)), ((220397/1000000),(979/2500)), ((33891/100000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((919837/1000000),1), ((87019/200000),(574483/1000000)), ((4089/31250),(224097/500000)), ((784701/1000000),1)]
def cutGroup9 : List Cut := [⟨33,2,true,(645967/1000000)⟩, ⟨29,0,true,(29/200)⟩, ⟨30,1,true,(4089/31250)⟩, ⟨31,12,true,(4089/31250)⟩, ⟨1,1,false,(8951/31250)⟩, ⟨1,11,true,(87019/200000)⟩, ⟨2,12,false,(224097/500000)⟩, ⟨3,2,false,(724029/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((29/200),(342101/1000000)), ((4089/31250),(8951/31250)), ((645967/1000000),(724029/1000000)), ((348891/500000),(386043/500000)), ((645967/1000000),(11673/15625)), ((16797/25000),(849081/1000000)), ((220397/1000000),(5086/15625)), ((33891/100000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((120741/125000),1), ((87019/200000),(509399/1000000)), ((4089/31250),(224097/500000)), ((832461/1000000),1)]
def cutGroup10 : List Cut := [⟨3,3,true,(348891/500000)⟩, ⟨3,10,true,(120741/125000)⟩, ⟨3,11,false,(509399/1000000)⟩, ⟨4,4,false,(11673/15625)⟩, ⟨5,5,false,(849081/1000000)⟩, ⟨5,13,true,(832461/1000000)⟩, ⟨7,5,true,(16797/25000)⟩, ⟨7,6,false,(5086/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((29/200),(276271/1000000)), ((4089/31250),(8951/31250)), ((645967/1000000),(724029/1000000)), ((348891/500000),(386043/500000)), ((645967/1000000),(11673/15625)), ((16797/25000),(849081/1000000)), ((220397/1000000),(5086/15625)), ((359831/1000000),(46217/100000)), ((244133/500000),(724029/1000000)), ((156781/1000000),(166141/500000)), ((120741/125000),1), ((87019/200000),(509399/1000000)), ((4089/31250),(224097/500000)), ((832461/1000000),1)]
def cutGroup11 : List Cut := [⟨7,7,false,(46217/100000)⟩, ⟨8,9,true,(156781/1000000)⟩, ⟨32,8,false,(182893/250000)⟩, ⟨9,8,false,(724029/1000000)⟩, ⟨11,9,false,(173807/500000)⟩, ⟨12,0,false,(276271/1000000)⟩, ⟨12,7,true,(359831/1000000)⟩, ⟨13,9,false,(166141/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((156781/1000000),(276271/1000000)), ((4089/31250),(8951/31250)), ((645967/1000000),(724029/1000000)), ((348891/500000),(386043/500000)), ((645967/1000000),(724029/1000000)), ((348891/500000),(843219/1000000)), ((27981/125000),(5086/15625)), ((359831/1000000),(46217/100000)), ((285217/500000),(724029/1000000)), ((156781/1000000),(125237/500000)), ((120741/125000),1), ((87019/200000),(509399/1000000)), ((4089/31250),(413359/1000000)), ((832461/1000000),1)]
def cutGroup12 : List Cut := [⟨14,6,true,(27981/125000)⟩, ⟨14,12,false,(413359/1000000)⟩, ⟨15,8,true,(285217/500000)⟩, ⟨15,9,false,(125237/500000)⟩, ⟨16,5,true,(348891/500000)⟩, ⟨17,4,false,(724029/1000000)⟩, ⟨18,0,true,(156781/1000000)⟩, ⟨22,5,false,(843219/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨23,12,true,(67741/500000)⟩, ⟨24,1,true,(67741/500000)⟩, ⟨26,3,false,(724029/1000000)⟩, ⟨26,4,true,(348891/500000)⟩, ⟨27,1,false,(214019/1000000)⟩, ⟨33,2,true,(348891/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) true hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((-107456182217/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-413164337949/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-75450737/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-25014324989/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-160382357807/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8674946891/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-11433537763/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-282254084369/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-25252899731/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-49354420031/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-186139/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((26247/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-25014362579/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-58903/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-111827/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-226754175891/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-299576710737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-65123460539/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-90654794937/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-115999198867/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-198138279383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (0,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
          [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((67532184673/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (3,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hm := p.domain.triangle_checked (t := (3,8,4)) (sg := true)
    (ps := []) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 4 true
      [(1,[3, 10]), (-1,[2, 3]), (-1,[11]), (1,[2, 11])] ((21830263903/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  exact Stage1.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmpp
