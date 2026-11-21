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

/-! The scalar contradiction of the HA/CR route Rmppmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmmp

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

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (7,0,4) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) true hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,9) false (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,2,5) true (171572834129159/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171572834129159/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(-1,[134, 278]), (-1,[148, 237]), (1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (1,[235, 78]), (-1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(1,[34, 789]), (-1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(1,[234, 178]), (-1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(1,[247, 138]), (-1,[478, 123]), (-1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 54, 60, 56, 13], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 1, [69, 34, 61, 47, 15], ⟨235, true, (54951/200000)⟩⟩, ⟨.polynomial 2, [70, 31, 1, 48, 16], ⟨236, true, (105409/1000000)⟩⟩, ⟨.polynomial 3, [63, 39, 61, 42, 20], ⟨358, true, (100491/1000000)⟩⟩, ⟨.polynomial 4, [65, 30, 61, 40, 8], ⟨48, true, (7633/62500)⟩⟩, ⟨.polynomial 5, [43, 31, 41, 32, 9], ⟨148, true, (25831/200000)⟩⟩, ⟨.polynomial 6, [45, 28, 40, 31, 6], ⟨359, true, (25831/200000)⟩⟩, ⟨.polynomial 7, [52, 39, 51, 45, 16], ⟨146, true, (149273/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨148, true, (25831/200000)⟩, ⟨48, true, (7633/62500)⟩, ⟨358, true, (100491/1000000)⟩, ⟨236, true, (105409/1000000)⟩, ⟨235, true, (54951/200000)⟩, ⟨36, true, (122101/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 30, 50, 42, 14], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 9, [54, 31, 51, 36, 15], ⟨149, true, (1583/15625)⟩⟩, ⟨.polynomial 10, [59, 62, 48, 72, 58, 65, 17], ⟨39, true, (143507/500000)⟩⟩, ⟨.polynomial 11, [45, 52, 33, 8, 4, 55, 12], ⟨256, true, (20601/200000)⟩⟩, ⟨.polynomial 12, [50, 52, 6, 59, 48, 55, 14], ⟨247, true, (63201/500000)⟩⟩, ⟨.polynomial 13, [70, 45, 67, 51, 69, 47, 28], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 14, [70, 5, 64, 52, 69, 46, 29], ⟨469, true, (5743/40000)⟩⟩, ⟨.polynomial 15, [64, 34, 53, 56, 63, 0, 22], ⟨369, true, (26301/200000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (26301/200000)⟩, ⟨469, true, (5743/40000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨247, true, (63201/500000)⟩, ⟨256, true, (20601/200000)⟩, ⟨39, true, (143507/500000)⟩, ⟨149, true, (1583/15625)⟩, ⟨139, true, (210237/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 37, 76, 56, 82, 44, 26], ⟨78, true, (111363/1000000)⟩⟩, ⟨.polynomial 17, [56, 0, 74, 45, 77, 41, 34], ⟨578, true, (3337/31250)⟩⟩, ⟨.polynomial 18, [53, 1, 73, 46, 7, 42, 35], ⟨789, true, (96083/1000000)⟩⟩, ⟨.polynomial 19, [57, 59, 64, 47, 67, 43, 30], ⟨178, true, (188587/1000000)⟩⟩, ⟨.polynomial 20, [84, 74, 8], ⟨25, true, (57801/200000)⟩⟩, ⟨.polynomial 21, [20, 71, 5], ⟨39, true, (173303/500000)⟩⟩, ⟨.polynomial 22, [78, 76, 8], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 23, [79, 73, 8], ⟨49, true, (13183/40000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (13183/40000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨39, true, (173303/500000)⟩, ⟨25, true, (57801/200000)⟩, ⟨178, true, (188587/1000000)⟩, ⟨789, true, (96083/1000000)⟩, ⟨578, true, (3337/31250)⟩, ⟨78, true, (111363/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 11, 61], ⟨234, true, (156201/500000)⟩⟩, ⟨.polynomial 25, [56, 53, 5], ⟨138, true, (374587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [44, 14, 80, 90, 78, 68, 48], ⟨169, true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 59, 80, 26, 3, 62, 17], ⟨469, true, (153877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [42, 56, 11, 87, 4, 63, 51], ⟨479, true, (161589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [42, 15, 83, 85, 97, 4, 27], ⟨236, true, (14941/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [43, 16, 84, 86, 47, 34], ⟨346, false, (664923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [44, 17, 85, 87, 47, 70], ⟨356, false, (612623/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, false, (612623/1000000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨236, true, (14941/100000)⟩, ⟨479, true, (161589/1000000)⟩, ⟨469, true, (153877/1000000)⟩, ⟨169, true, (23661/200000)⟩, ⟨138, true, (374587/1000000)⟩, ⟨234, true, (156201/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [45, 18, 86, 88, 44, 59], ⟨146, false, (130963/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [45, 25, 86, 89, 96, 20, 76], ⟨267, true, (120097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [42, 62, 74, 81, 101, 95, 29], ⟨47, true, (89823/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,1, false⟩, [43, 63, 75, 82, 80, 73, 29], ⟨147, true, (301039/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [41, 9, 77, 80, 23, 0, 7], ⟨467, true, (161087/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [42, 10, 78, 81, 77, 17, 18], ⟨678, true, (109311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [7, 1, 68, 75, 106, 105, 102], ⟨27, true, (52141/500000)⟩⟩, ⟨.polynomial 26, [84, 44], ⟨249, true, (245491/1000000)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (245491/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨678, true, (109311/1000000)⟩, ⟨467, true, (161087/1000000)⟩, ⟨147, true, (301039/1000000)⟩, ⟨47, true, (89823/500000)⟩, ⟨267, true, (120097/1000000)⟩, ⟨146, false, (130963/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨249, true, (245491/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨678, true, (109311/1000000)⟩, ⟨467, true, (161087/1000000)⟩, ⟨47, true, (89823/500000)⟩, ⟨267, true, (120097/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨236, true, (14941/100000)⟩, ⟨469, true, (153877/1000000)⟩, ⟨169, true, (23661/200000)⟩, ⟨138, true, (374587/1000000)⟩, ⟨234, true, (156201/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨39, true, (173303/500000)⟩, ⟨25, true, (57801/200000)⟩, ⟨578, true, (3337/31250)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨148, true, (25831/200000)⟩, ⟨358, true, (100491/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 22, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 90, 91, 92, 93, 94, 96, 99, 100, 104, 105, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [68, 4, 53], ⟨34, true, (182823/500000)⟩⟩, ⟨.polynomial 28, [68, 63, 11], ⟨49, true, (339877/1000000)⟩⟩, ⟨.polynomial 29, [11, 60, 51], ⟨123, true, (33541/100000)⟩⟩, ⟨.polynomial 30, [61, 8, 43], ⟨127, true, (306097/1000000)⟩⟩, ⟨.polynomial 31, [62, 61, 15], ⟨129, true, (60861/200000)⟩⟩, ⟨.polynomial 32, [58, 52, 8], ⟨346, true, (347087/1000000)⟩⟩, ⟨.polynomial 33, [53, 52, 8], ⟨368, true, (295311/1000000)⟩⟩, ⟨.polynomial 0, [6, 73, 76, 74, 41], ⟨36, true, (62949/500000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (62949/500000)⟩, ⟨368, true, (295311/1000000)⟩, ⟨346, true, (347087/1000000)⟩, ⟨129, true, (60861/200000)⟩, ⟨127, true, (306097/1000000)⟩, ⟨123, true, (33541/100000)⟩, ⟨49, true, (339877/1000000)⟩, ⟨34, true, (182823/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 1, [81, 29, 77, 68, 43], ⟨235, true, (275979/1000000)⟩⟩, ⟨.polynomial 34, [64, 21, 61, 59, 34], ⟨358, true, (108983/1000000)⟩⟩, ⟨.polynomial 35, [60, 3, 0, 59, 34], ⟨356, true, (241381/1000000)⟩⟩, ⟨.polynomial 4, [10, 55, 25, 63, 37], ⟨48, true, (146369/1000000)⟩⟩, ⟨.polynomial 36, [25, 32, 71, 64, 37], ⟨248, true, (51117/500000)⟩⟩, ⟨.polynomial 8, [10, 54, 8, 63, 41], ⟨139, true, (116403/500000)⟩⟩, ⟨.polynomial 9, [73, 55, 9, 59, 42], ⟨149, true, (52547/500000)⟩⟩, ⟨.polynomial 11, [65, 72, 56, 24, 34, 73, 38], ⟨256, true, (13617/125000)⟩⟩]
def state6 : List Endpoint := [⟨256, true, (13617/125000)⟩, ⟨149, true, (52547/500000)⟩, ⟨139, true, (116403/500000)⟩, ⟨248, true, (51117/500000)⟩, ⟨48, true, (146369/1000000)⟩, ⟨356, true, (241381/1000000)⟩, ⟨358, true, (108983/1000000)⟩, ⟨235, true, (275979/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 13, [30, 65, 82, 70, 83, 66, 52], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 14, [84, 3, 79, 71, 15, 66, 53], ⟨469, true, (77667/500000)⟩⟩, ⟨.polynomial 37, [60, 15, 74, 72, 5, 66, 42], ⟨247, true, (130377/1000000)⟩⟩, ⟨.polynomial 38, [4, 28, 14, 13, 19, 68, 48], ⟨369, true, (32893/200000)⟩⟩, ⟨.polynomial 39, [93, 3, 11, 87, 36, 14, 57], ⟨246, true, (82583/500000)⟩⟩, ⟨.polynomial 16, [94, 38, 90, 77, 37, 67, 52], ⟨78, true, (114301/1000000)⟩⟩, ⟨.polynomial 17, [77, 0, 36, 68, 91, 64, 60], ⟨578, true, (117891/1000000)⟩⟩, ⟨.polynomial 18, [74, 1, 21, 69, 38, 65, 61], ⟨789, true, (110399/1000000)⟩⟩]
def state7 : List Endpoint := [⟨789, true, (110399/1000000)⟩, ⟨578, true, (117891/1000000)⟩, ⟨78, true, (114301/1000000)⟩, ⟨246, true, (82583/500000)⟩, ⟨369, true, (32893/200000)⟩, ⟨247, true, (130377/1000000)⟩, ⟨469, true, (77667/500000)⟩, ⟨456, true, (25257/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [78, 80, 83, 70, 21, 66, 56], ⟨178, true, (24567/125000)⟩⟩, ⟨.polynomial 20, [95, 91, 9], ⟨25, true, (36867/125000)⟩⟩, ⟨.polynomial 21, [18, 88, 6], ⟨39, true, (383363/1000000)⟩⟩, ⟨.polynomial 22, [94, 93, 10], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 23, [95, 90, 10], ⟨49, true, (170667/500000)⟩⟩, ⟨.polynomial 24, [90, 10, 82], ⟨234, true, (316377/1000000)⟩⟩, ⟨.polynomial 40, [23, 37], ⟨358, true, (1851/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 15, 97, 101, 95, 26, 72], ⟨169, true, (30437/250000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (30437/250000)⟩, ⟨358, true, (1851/15625)⟩, ⟨234, true, (316377/1000000)⟩, ⟨49, true, (170667/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨39, true, (383363/1000000)⟩, ⟨25, true, (36867/125000)⟩, ⟨178, true, (24567/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 21, 98, 24, 20, 84, 76], ⟨468, true, (107697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 82, 98, 25, 4, 84, 18], ⟨469, true, (158251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [67, 52, 99, 101, 107, 4, 31], ⟨236, true, (2352/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [68, 53, 100, 102, 36, 16, 31], ⟨267, true, (13243/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [66, 82, 92, 97, 108, 35, 24], ⟨47, true, (199279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [67, 83, 93, 98, 16, 31, 4], ⟨467, true, (42849/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [65, 6, 95, 96, 94, 13, 14], ⟨678, true, (112991/1000000)⟩⟩, ⟨.polynomial 41, [11, 76], ⟨345, true, (124491/1000000)⟩⟩]
def state9 : List Endpoint := [⟨345, true, (124491/1000000)⟩, ⟨678, true, (112991/1000000)⟩, ⟨467, true, (42849/250000)⟩, ⟨47, true, (199279/1000000)⟩, ⟨267, true, (13243/100000)⟩, ⟨236, true, (2352/15625)⟩, ⟨469, true, (158251/1000000)⟩, ⟨468, true, (107697/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨345, true, (124491/1000000)⟩, ⟨678, true, (112991/1000000)⟩, ⟨467, true, (42849/250000)⟩, ⟨47, true, (199279/1000000)⟩, ⟨267, true, (13243/100000)⟩, ⟨236, true, (2352/15625)⟩, ⟨469, true, (158251/1000000)⟩, ⟨169, true, (30437/250000)⟩, ⟨358, true, (1851/15625)⟩, ⟨45, true, (48507/125000)⟩, ⟨39, true, (383363/1000000)⟩, ⟨25, true, (36867/125000)⟩, ⟨578, true, (117891/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨146, false, (130963/250000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 17, 23, 40, 41, 46, 47, 48, 58, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [64, 3, 50], ⟨34, true, (385279/1000000)⟩⟩, ⟨.polynomial 28, [64, 59, 7], ⟨49, true, (344251/1000000)⟩⟩, ⟨.polynomial 29, [7, 56, 48], ⟨123, true, (21033/62500)⟩⟩, ⟨.polynomial 30, [57, 7, 41], ⟨127, true, (31843/100000)⟩⟩, ⟨.polynomial 31, [58, 57, 11], ⟨129, true, (76937/250000)⟩⟩, ⟨.polynomial 32, [55, 50, 7], ⟨346, true, (89349/250000)⟩⟩, ⟨.polynomial 33, [51, 50, 7], ⟨368, true, (298991/1000000)⟩⟩, ⟨.polynomial 0, [6, 69, 72, 70, 39], ⟨36, true, (128659/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (128659/1000000)⟩, ⟨368, true, (298991/1000000)⟩, ⟨346, true, (89349/250000)⟩, ⟨129, true, (76937/250000)⟩, ⟨127, true, (31843/100000)⟩, ⟨123, true, (21033/62500)⟩, ⟨49, true, (344251/1000000)⟩, ⟨34, true, (385279/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 1, [77, 16, 73, 64, 41], ⟨235, true, (55783/200000)⟩⟩, ⟨.polynomial 4, [8, 51, 18, 58, 33], ⟨48, true, (76457/500000)⟩⟩, ⟨.polynomial 42, [4, 52, 59, 23, 34], ⟨468, true, (55311/500000)⟩⟩, ⟨.polynomial 6, [11, 50, 58, 52, 32], ⟨359, true, (2587/20000)⟩⟩, ⟨.polynomial 9, [67, 51, 7, 55, 38], ⟨149, true, (105609/1000000)⟩⟩, ⟨.polynomial 11, [60, 66, 52, 18, 1, 67, 35], ⟨256, true, (109113/1000000)⟩⟩, ⟨.polynomial 12, [65, 66, 34, 71, 63, 10, 37], ⟨247, true, (131717/1000000)⟩⟩, ⟨.polynomial 13, [24, 61, 77, 66, 78, 62, 49], ⟨456, true, (101977/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (101977/500000)⟩, ⟨247, true, (131717/1000000)⟩, ⟨256, true, (109113/1000000)⟩, ⟨149, true, (105609/1000000)⟩, ⟨359, true, (2587/20000)⟩, ⟨468, true, (55311/500000)⟩, ⟨48, true, (76457/500000)⟩, ⟨235, true, (55783/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [3, 21, 11, 10, 30, 62, 43], ⟨369, true, (169671/1000000)⟩⟩, ⟨.polynomial 39, [86, 1, 8, 80, 28, 11, 52], ⟨246, true, (21437/125000)⟩⟩, ⟨.polynomial 16, [87, 30, 83, 70, 29, 62, 47], ⟨78, true, (23281/200000)⟩⟩, ⟨.polynomial 17, [19, 0, 28, 63, 84, 59, 55], ⟨578, true, (29961/250000)⟩⟩, ⟨.polynomial 18, [68, 1, 18, 64, 30, 60, 56], ⟨789, true, (28903/250000)⟩⟩, ⟨.polynomial 19, [72, 73, 76, 65, 18, 61, 51], ⟨178, true, (196693/1000000)⟩⟩, ⟨.polynomial 20, [88, 84, 8], ⟨25, true, (295113/1000000)⟩⟩, ⟨.polynomial 21, [15, 81, 6], ⟨39, true, (39133/100000)⟩⟩]
def state12 : List Endpoint := [⟨39, true, (39133/100000)⟩, ⟨25, true, (295113/1000000)⟩, ⟨178, true, (196693/1000000)⟩, ⟨789, true, (28903/250000)⟩, ⟨578, true, (29961/250000)⟩, ⟨78, true, (23281/200000)⟩, ⟨246, true, (21437/125000)⟩, ⟨369, true, (169671/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [87, 86, 8], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 24, [82, 10, 75], ⟨234, true, (317717/1000000)⟩⟩, ⟨.polynomial 40, [19, 43], ⟨358, true, (5997/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 13, 89, 93, 87, 22, 66], ⟨169, true, (122217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [62, 74, 89, 20, 26, 76, 15], ⟨469, true, (159031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [61, 13, 91, 92, 64, 29], ⟨356, false, (122497/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [61, 49, 91, 93, 99, 4, 27], ⟨236, true, (150831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [62, 50, 92, 94, 46, 16, 27], ⟨267, true, (134119/1000000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (134119/1000000)⟩, ⟨236, true, (150831/1000000)⟩, ⟨356, false, (122497/200000)⟩, ⟨469, true, (159031/1000000)⟩, ⟨169, true, (122217/1000000)⟩, ⟨358, true, (5997/50000)⟩, ⟨234, true, (317717/1000000)⟩, ⟨45, true, (194977/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [60, 76, 84, 89, 100, 31, 22], ⟨47, true, (51807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [61, 77, 85, 90, 15, 27, 22], ⟨467, true, (44159/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [59, 6, 87, 88, 86, 12, 13], ⟨678, true, (113879/1000000)⟩⟩, ⟨.polynomial 41, [10, 70], ⟨345, true, (1251/10000)⟩⟩, ⟨.polynomial 27, [100, 3, 86], ⟨34, true, (98307/250000)⟩⟩, ⟨.polynomial 28, [100, 95, 8], ⟨49, true, (345031/1000000)⟩⟩, ⟨.polynomial 29, [7, 92, 84], ⟨123, true, (336831/1000000)⟩⟩, ⟨.polynomial 30, [93, 7, 77], ⟨127, true, (320119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (320119/1000000)⟩, ⟨123, true, (336831/1000000)⟩, ⟨49, true, (345031/1000000)⟩, ⟨34, true, (98307/250000)⟩, ⟨345, true, (1251/10000)⟩, ⟨678, true, (113879/1000000)⟩, ⟨467, true, (44159/250000)⟩, ⟨47, true, (51807/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨127, true, (320119/1000000)⟩, ⟨123, true, (336831/1000000)⟩, ⟨49, true, (345031/1000000)⟩, ⟨34, true, (98307/250000)⟩, ⟨345, true, (1251/10000)⟩, ⟨678, true, (113879/1000000)⟩, ⟨467, true, (44159/250000)⟩, ⟨236, true, (150831/1000000)⟩, ⟨356, false, (122497/200000)⟩, ⟨169, true, (122217/1000000)⟩, ⟨358, true, (5997/50000)⟩, ⟨45, true, (194977/500000)⟩, ⟨39, true, (39133/100000)⟩, ⟨25, true, (295113/1000000)⟩, ⟨578, true, (29961/250000)⟩, ⟨456, true, (101977/500000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨27, true, (52141/500000)⟩, ⟨146, false, (130963/250000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 15, 16, 17, 20, 24, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [55, 54, 9], ⟨129, true, (308217/1000000)⟩⟩, ⟨.polynomial 32, [52, 47, 7], ⟨346, true, (90659/250000)⟩⟩, ⟨.polynomial 33, [48, 47, 7], ⟨368, true, (299879/1000000)⟩⟩, ⟨.polynomial 43, [72, 14, 16, 6, 39], ⟨24, true, (86887/500000)⟩⟩, ⟨.polynomial 0, [7, 67, 70, 68, 37], ⟨36, true, (129777/1000000)⟩⟩, ⟨.polynomial 1, [74, 15, 71, 62, 39], ⟨235, true, (69789/250000)⟩⟩, ⟨.polynomial 4, [9, 49, 17, 56, 31], ⟨48, true, (154861/1000000)⟩⟩, ⟨.polynomial 42, [5, 50, 57, 22, 32], ⟨468, true, (56017/500000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (56017/500000)⟩, ⟨48, true, (154861/1000000)⟩, ⟨235, true, (69789/250000)⟩, ⟨36, true, (129777/1000000)⟩, ⟨24, true, (86887/500000)⟩, ⟨368, true, (299879/1000000)⟩, ⟨346, true, (90659/250000)⟩, ⟨129, true, (308217/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [12, 48, 56, 50, 30], ⟨359, true, (12947/100000)⟩⟩, ⟨.polynomial 9, [65, 49, 8, 53, 36], ⟨149, true, (105679/1000000)⟩⟩, ⟨.polynomial 11, [58, 64, 50, 17, 1, 65, 33], ⟨256, true, (10917/100000)⟩⟩, ⟨.polynomial 12, [63, 64, 32, 69, 61, 11, 35], ⟨247, true, (16493/125000)⟩⟩, ⟨.polynomial 13, [23, 59, 75, 64, 76, 60, 47], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 38, [3, 20, 12, 11, 29, 60, 41], ⟨369, true, (171753/1000000)⟩⟩, ⟨.polynomial 39, [83, 1, 8, 78, 27, 12, 50], ⟨246, true, (173387/1000000)⟩⟩, ⟨.polynomial 16, [84, 29, 81, 68, 28, 60, 45], ⟨78, true, (116669/1000000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (116669/1000000)⟩, ⟨246, true, (173387/1000000)⟩, ⟨369, true, (171753/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨247, true, (16493/125000)⟩, ⟨256, true, (10917/100000)⟩, ⟨149, true, (105679/1000000)⟩, ⟨359, true, (12947/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [20, 0, 27, 61, 82, 57, 53], ⟨578, true, (120181/1000000)⟩⟩, ⟨.polynomial 18, [66, 1, 19, 62, 29, 58, 54], ⟨789, true, (58333/500000)⟩⟩, ⟨.polynomial 19, [70, 71, 74, 63, 19, 59, 49], ⟨178, true, (3074/15625)⟩⟩, ⟨.polynomial 20, [86, 82, 8], ⟨25, true, (29517/100000)⟩⟩, ⟨.polynomial 21, [15, 79, 6], ⟨39, true, (39453/100000)⟩⟩, ⟨.polynomial 22, [85, 84, 8], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 24, [80, 10, 73], ⟨234, true, (39743/125000)⟩⟩, ⟨.polynomial 40, [20, 31], ⟨358, true, (120337/1000000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (120337/1000000)⟩, ⟨234, true, (39743/125000)⟩, ⟨45, true, (195111/500000)⟩, ⟨39, true, (39453/100000)⟩, ⟨25, true, (29517/100000)⟩, ⟨178, true, (3074/15625)⟩, ⟨789, true, (58333/500000)⟩, ⟨578, true, (120181/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 13, 87, 91, 85, 23, 64], ⟨169, true, (3057/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 72, 87, 20, 27, 74, 15], ⟨469, true, (19899/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [59, 13, 89, 90, 62, 30], ⟨356, false, (612399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [59, 47, 89, 91, 96, 4, 28], ⟨236, true, (150897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [60, 48, 90, 92, 45, 16, 28], ⟨267, true, (33589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [58, 74, 82, 87, 25, 32, 22], ⟨47, true, (210067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [59, 75, 83, 88, 15, 28, 22], ⟨467, true, (178973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [57, 6, 85, 86, 84, 12, 13], ⟨678, true, (5703/50000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (5703/50000)⟩, ⟨467, true, (178973/1000000)⟩, ⟨47, true, (210067/1000000)⟩, ⟨267, true, (33589/250000)⟩, ⟨236, true, (150897/1000000)⟩, ⟨356, false, (612399/1000000)⟩, ⟨469, true, (19899/125000)⟩, ⟨169, true, (3057/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨678, true, (5703/50000)⟩, ⟨467, true, (178973/1000000)⟩, ⟨47, true, (210067/1000000)⟩, ⟨267, true, (33589/250000)⟩, ⟨236, true, (150897/1000000)⟩, ⟨356, false, (612399/1000000)⟩, ⟨469, true, (19899/125000)⟩, ⟨169, true, (3057/25000)⟩, ⟨358, true, (120337/1000000)⟩, ⟨45, true, (195111/500000)⟩, ⟨39, true, (39453/100000)⟩, ⟨25, true, (29517/100000)⟩, ⟨578, true, (120181/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨24, true, (86887/500000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 19, 28, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [17, 1, 44, 49, 67, 14, 65], ⟨27, true, (104297/1000000)⟩⟩, ⟨.polynomial 41, [10, 35], ⟨345, true, (62593/500000)⟩⟩, ⟨.polynomial 27, [65, 4, 51], ⟨34, true, (396067/1000000)⟩⟩, ⟨.polynomial 28, [65, 60, 9], ⟨49, true, (43149/125000)⟩⟩, ⟨.polynomial 29, [8, 57, 49], ⟨123, true, (336897/1000000)⟩⟩, ⟨.polynomial 30, [58, 8, 42], ⟨127, true, (80089/250000)⟩⟩, ⟨.polynomial 31, [59, 58, 13], ⟨129, true, (7707/25000)⟩⟩, ⟨.polynomial 32, [56, 51, 8], ⟨346, true, (364973/1000000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (364973/1000000)⟩, ⟨129, true, (7707/25000)⟩, ⟨127, true, (80089/250000)⟩, ⟨123, true, (336897/1000000)⟩, ⟨49, true, (43149/125000)⟩, ⟨34, true, (396067/1000000)⟩, ⟨345, true, (62593/500000)⟩, ⟨27, true, (104297/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [52, 51, 8], ⟨368, true, (15003/50000)⟩⟩, ⟨.polynomial 43, [76, 18, 20, 6, 43], ⟨24, true, (2731/15625)⟩⟩, ⟨.polynomial 0, [7, 71, 74, 72, 41], ⟨36, true, (2034/15625)⟩⟩, ⟨.polynomial 1, [78, 19, 75, 66, 43], ⟨235, true, (279221/1000000)⟩⟩, ⟨.polynomial 4, [9, 53, 21, 60, 35], ⟨48, true, (38869/250000)⟩⟩, ⟨.polynomial 42, [5, 54, 61, 26, 36], ⟨468, true, (112549/1000000)⟩⟩, ⟨.polynomial 6, [12, 52, 60, 54, 34], ⟨359, true, (129487/1000000)⟩⟩, ⟨.polynomial 9, [69, 53, 8, 57, 40], ⟨149, true, (13211/125000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (13211/125000)⟩, ⟨359, true, (129487/1000000)⟩, ⟨468, true, (112549/1000000)⟩, ⟨48, true, (38869/250000)⟩, ⟨235, true, (279221/1000000)⟩, ⟨36, true, (2034/15625)⟩, ⟨24, true, (2731/15625)⟩, ⟨368, true, (15003/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [62, 68, 54, 20, 1, 69, 37], ⟨256, true, (109181/1000000)⟩⟩, ⟨.polynomial 12, [67, 68, 36, 73, 65, 11, 39], ⟨247, true, (16497/125000)⟩⟩, ⟨.polynomial 13, [27, 63, 79, 68, 80, 64, 51], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 38, [3, 23, 12, 11, 34, 64, 45], ⟨369, true, (172611/1000000)⟩⟩, ⟨.polynomial 39, [87, 1, 8, 82, 31, 12, 54], ⟨246, true, (2722/15625)⟩⟩, ⟨.polynomial 16, [88, 33, 85, 72, 32, 64, 49], ⟨78, true, (116717/1000000)⟩⟩, ⟨.polynomial 17, [20, 0, 31, 65, 86, 61, 57], ⟨578, true, (12023/100000)⟩⟩, ⟨.polynomial 18, [70, 1, 19, 66, 33, 62, 58], ⟨789, true, (1829/15625)⟩⟩]
def state21 : List Endpoint := [⟨789, true, (1829/15625)⟩, ⟨578, true, (12023/100000)⟩, ⟨78, true, (116717/1000000)⟩, ⟨246, true, (2722/15625)⟩, ⟨369, true, (172611/1000000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨247, true, (16497/125000)⟩, ⟨256, true, (109181/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [74, 75, 78, 67, 19, 63, 53], ⟨178, true, (39349/200000)⟩⟩, ⟨.polynomial 20, [90, 86, 8], ⟨25, true, (295181/1000000)⟩⟩, ⟨.polynomial 21, [15, 83, 6], ⟨39, true, (395787/1000000)⟩⟩, ⟨.polynomial 22, [89, 88, 8], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 24, [84, 10, 77], ⟨234, true, (39747/125000)⟩⟩, ⟨.polynomial 40, [20, 34], ⟨358, true, (60217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 13, 91, 95, 89, 23, 68], ⟨169, true, (122289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 76, 91, 20, 27, 78, 15], ⟨469, true, (159221/1000000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (159221/1000000)⟩, ⟨169, true, (122289/1000000)⟩, ⟨358, true, (60217/500000)⟩, ⟨234, true, (39747/125000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨39, true, (395787/1000000)⟩, ⟨25, true, (295181/1000000)⟩, ⟨178, true, (39349/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [63, 13, 93, 94, 66, 30], ⟨356, false, (612387/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [63, 51, 93, 95, 100, 4, 28], ⟨236, true, (150909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [64, 52, 94, 96, 33, 16, 28], ⟨267, true, (84/625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [62, 78, 86, 91, 25, 32, 22], ⟨47, true, (52811/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [63, 79, 87, 92, 15, 28, 22], ⟨467, true, (22493/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [61, 6, 89, 90, 88, 12, 13], ⟨678, true, (57063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [55, 1, 82, 87, 105, 28, 103], ⟨27, true, (52219/500000)⟩⟩, ⟨.polynomial 41, [11, 73], ⟨345, true, (62599/500000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (62599/500000)⟩, ⟨27, true, (52219/500000)⟩, ⟨678, true, (57063/500000)⟩, ⟨467, true, (22493/125000)⟩, ⟨47, true, (52811/250000)⟩, ⟨267, true, (84/625)⟩, ⟨236, true, (150909/1000000)⟩, ⟨356, false, (612387/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨345, true, (62599/500000)⟩, ⟨27, true, (52219/500000)⟩, ⟨678, true, (57063/500000)⟩, ⟨467, true, (22493/125000)⟩, ⟨47, true, (52811/250000)⟩, ⟨267, true, (84/625)⟩, ⟨236, true, (150909/1000000)⟩, ⟨356, false, (612387/1000000)⟩, ⟨469, true, (159221/1000000)⟩, ⟨169, true, (122289/1000000)⟩, ⟨358, true, (60217/500000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨39, true, (395787/1000000)⟩, ⟨25, true, (295181/1000000)⟩, ⟨578, true, (12023/100000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 21, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [64, 4, 50], ⟨34, true, (99311/250000)⟩⟩, ⟨.polynomial 28, [64, 59, 9], ⟨49, true, (345221/1000000)⟩⟩, ⟨.polynomial 29, [8, 56, 48], ⟨123, true, (336909/1000000)⟩⟩, ⟨.polynomial 30, [57, 8, 41], ⟨127, true, (801/2500)⟩⟩, ⟨.polynomial 31, [58, 57, 13], ⟨129, true, (308289/1000000)⟩⟩, ⟨.polynomial 32, [55, 50, 8], ⟨346, true, (45743/125000)⟩⟩, ⟨.polynomial 33, [51, 50, 8], ⟨368, true, (150063/500000)⟩⟩, ⟨.polynomial 43, [75, 18, 20, 6, 42], ⟨24, true, (175189/1000000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (175189/1000000)⟩, ⟨368, true, (150063/500000)⟩, ⟨346, true, (45743/125000)⟩, ⟨129, true, (308289/1000000)⟩, ⟨127, true, (801/2500)⟩, ⟨123, true, (336909/1000000)⟩, ⟨49, true, (345221/1000000)⟩, ⟨34, true, (99311/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [7, 70, 73, 71, 40], ⟨36, true, (65171/500000)⟩⟩, ⟨.polynomial 1, [77, 19, 74, 65, 42], ⟨235, true, (69809/250000)⟩⟩, ⟨.polynomial 4, [9, 52, 21, 59, 34], ⟨48, true, (38929/250000)⟩⟩, ⟨.polynomial 42, [5, 53, 60, 26, 35], ⟨468, true, (28187/250000)⟩⟩, ⟨.polynomial 6, [12, 51, 59, 53, 33], ⟨359, true, (129489/1000000)⟩⟩, ⟨.polynomial 9, [68, 52, 8, 56, 39], ⟨149, true, (10569/100000)⟩⟩, ⟨.polynomial 11, [61, 67, 53, 20, 1, 68, 36], ⟨256, true, (109183/1000000)⟩⟩, ⟨.polynomial 12, [66, 67, 35, 72, 64, 11, 38], ⟨247, true, (65991/500000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (65991/500000)⟩, ⟨256, true, (109183/1000000)⟩, ⟨149, true, (10569/100000)⟩, ⟨359, true, (129489/1000000)⟩, ⟨468, true, (28187/250000)⟩, ⟨48, true, (38929/250000)⟩, ⟨235, true, (69809/250000)⟩, ⟨36, true, (65171/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 13, [27, 62, 78, 67, 79, 63, 50], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 39, [85, 0, 7, 80, 30, 11, 52], ⟨246, true, (87271/500000)⟩⟩, ⟨.polynomial 16, [86, 32, 83, 70, 31, 62, 47], ⟨78, true, (4669/40000)⟩⟩, ⟨.polynomial 17, [19, 0, 30, 63, 84, 59, 55], ⟨578, true, (120237/1000000)⟩⟩, ⟨.polynomial 18, [68, 1, 18, 64, 32, 60, 56], ⟨789, true, (58601/500000)⟩⟩, ⟨.polynomial 19, [72, 73, 76, 65, 18, 61, 51], ⟨178, true, (196747/1000000)⟩⟩, ⟨.polynomial 20, [88, 84, 7], ⟨25, true, (295183/1000000)⟩⟩, ⟨.polynomial 22, [86, 85, 6], ⟨45, true, (78053/200000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (78053/200000)⟩, ⟨25, true, (295183/1000000)⟩, ⟨178, true, (196747/1000000)⟩, ⟨789, true, (58601/500000)⟩, ⟨578, true, (120237/1000000)⟩, ⟨78, true, (4669/40000)⟩, ⟨246, true, (87271/500000)⟩, ⟨456, true, (40853/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [81, 8, 74], ⟨234, true, (158991/500000)⟩⟩, ⟨.polynomial 40, [18, 32], ⟨358, true, (7529/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 11, 88, 92, 86, 21, 65], ⟨169, true, (12229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [61, 73, 88, 18, 25, 75, 13], ⟨469, true, (79613/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [60, 11, 90, 91, 63, 28], ⟨356, false, (122477/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [60, 48, 90, 92, 97, 4, 26], ⟨236, true, (150911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [61, 49, 91, 93, 31, 14, 26], ⟨267, true, (8407/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [59, 75, 83, 88, 23, 30, 20], ⟨47, true, (211721/1000000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (211721/1000000)⟩, ⟨267, true, (8407/62500)⟩, ⟨236, true, (150911/1000000)⟩, ⟨356, false, (122477/200000)⟩, ⟨469, true, (79613/500000)⟩, ⟨169, true, (12229/100000)⟩, ⟨358, true, (7529/62500)⟩, ⟨234, true, (158991/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨47, true, (211721/1000000)⟩, ⟨267, true, (8407/62500)⟩, ⟨236, true, (150911/1000000)⟩, ⟨356, false, (122477/200000)⟩, ⟨469, true, (79613/500000)⟩, ⟨169, true, (12229/100000)⟩, ⟨358, true, (7529/62500)⟩, ⟨45, true, (78053/200000)⟩, ⟨25, true, (295183/1000000)⟩, ⟨178, true, (196747/1000000)⟩, ⟨789, true, (58601/500000)⟩, ⟨578, true, (120237/1000000)⟩, ⟨246, true, (87271/500000)⟩, ⟨456, true, (40853/200000)⟩, ⟨149, true, (10569/100000)⟩, ⟨468, true, (28187/250000)⟩, ⟨24, true, (175189/1000000)⟩, ⟨346, true, (45743/125000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 24, 26, 48, 49, 50, 51, 52, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [27, 40, 48, 53, 12, 17, 15], ⟨467, true, (90169/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [26, 6, 50, 51, 49, 10, 11], ⟨678, true, (114151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [22, 1, 43, 48, 65, 18, 63], ⟨27, true, (20899/200000)⟩⟩, ⟨.polynomial 27, [62, 3, 49], ⟨34, true, (397721/1000000)⟩⟩, ⟨.polynomial 28, [62, 58, 8], ⟨49, true, (172613/500000)⟩⟩, ⟨.polynomial 29, [7, 55, 47], ⟨123, true, (336911/1000000)⟩⟩, ⟨.polynomial 30, [56, 7, 42], ⟨127, true, (5008/15625)⟩⟩, ⟨.polynomial 31, [57, 56, 12], ⟨129, true, (30829/100000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (30829/100000)⟩, ⟨127, true, (5008/15625)⟩, ⟨123, true, (336911/1000000)⟩, ⟨49, true, (172613/500000)⟩, ⟨34, true, (397721/1000000)⟩, ⟨27, true, (20899/200000)⟩, ⟨678, true, (114151/1000000)⟩, ⟨467, true, (90169/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [54, 49, 7], ⟨346, true, (183169/500000)⟩⟩, ⟨.polynomial 33, [50, 49, 7], ⟨368, true, (300151/1000000)⟩⟩, ⟨.polynomial 43, [73, 17, 18, 6, 44], ⟨24, true, (21919/125000)⟩⟩, ⟨.polynomial 0, [7, 68, 71, 69, 42], ⟨36, true, (130409/1000000)⟩⟩, ⟨.polynomial 1, [75, 18, 72, 64, 44], ⟨235, true, (279241/1000000)⟩⟩, ⟨.polynomial 4, [9, 52, 20, 58, 37], ⟨48, true, (155811/1000000)⟩⟩, ⟨.polynomial 42, [5, 53, 59, 27, 38], ⟨468, true, (112827/1000000)⟩⟩, ⟨.polynomial 12, [62, 63, 37, 68, 60, 8, 38], ⟨247, true, (131997/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (131997/1000000)⟩, ⟨468, true, (112827/1000000)⟩, ⟨48, true, (155811/1000000)⟩, ⟨235, true, (279241/1000000)⟩, ⟨36, true, (130409/1000000)⟩, ⟨24, true, (21919/125000)⟩, ⟨368, true, (300151/1000000)⟩, ⟨346, true, (183169/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [23, 58, 73, 63, 74, 59, 49], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 39, [80, 0, 4, 75, 25, 8, 51], ⟨246, true, (43669/250000)⟩⟩, ⟨.polynomial 16, [81, 29, 78, 66, 26, 58, 46], ⟨78, true, (58363/500000)⟩⟩, ⟨.polynomial 22, [77, 76, 2], ⟨45, true, (195133/500000)⟩⟩, ⟨.polynomial 24, [73, 4, 66], ⟨234, true, (317997/1000000)⟩⟩, ⟨.polynomial 40, [11, 24], ⟨358, true, (4819/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [55, 64, 78, 10, 17, 66, 36], ⟨469, true, (159227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 44, 79, 81, 86, 2, 17], ⟨236, true, (150913/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (150913/1000000)⟩, ⟨469, true, (159227/1000000)⟩, ⟨358, true, (4819/40000)⟩, ⟨234, true, (317997/1000000)⟩, ⟨45, true, (195133/500000)⟩, ⟨78, true, (58363/500000)⟩, ⟨246, true, (43669/250000)⟩, ⟨456, true, (102133/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [54, 45, 80, 82, 21, 8, 17], ⟨267, true, (134571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [52, 65, 73, 78, 14, 21, 11], ⟨47, true, (26489/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [53, 66, 74, 79, 8, 17, 11], ⟨467, true, (11281/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [47, 0, 68, 73, 90, 16, 88], ⟨27, true, (52259/500000)⟩⟩, ⟨.polynomial 27, [87, 2, 74], ⟨34, true, (49739/125000)⟩⟩, ⟨.polynomial 28, [87, 83, 6], ⟨49, true, (345227/1000000)⟩⟩, ⟨.polynomial 29, [6, 80, 72], ⟨123, true, (336913/1000000)⟩⟩, ⟨.polynomial 30, [81, 6, 67], ⟨127, true, (320571/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (320571/1000000)⟩, ⟨123, true, (336913/1000000)⟩, ⟨49, true, (345227/1000000)⟩, ⟨34, true, (49739/125000)⟩, ⟨27, true, (52259/500000)⟩, ⟨467, true, (11281/62500)⟩, ⟨47, true, (26489/125000)⟩, ⟨267, true, (134571/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨127, true, (320571/1000000)⟩, ⟨123, true, (336913/1000000)⟩, ⟨49, true, (345227/1000000)⟩, ⟨34, true, (49739/125000)⟩, ⟨27, true, (52259/500000)⟩, ⟨467, true, (11281/62500)⟩, ⟨236, true, (150913/1000000)⟩, ⟨358, true, (4819/40000)⟩, ⟨45, true, (195133/500000)⟩, ⟨78, true, (58363/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨129, true, (30829/100000)⟩, ⟨169, true, (12229/100000)⟩, ⟨25, true, (295183/1000000)⟩, ⟨149, true, (10569/100000)⟩, ⟨249, true, (245491/1000000)⟩, ⟨146, false, (130963/250000)⟩, ⟨346, false, (664923/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 8, 10, 12, 13, 15, 24, 37, 40, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [40, 36, 5], ⟨346, true, (11453/31250)⟩⟩, ⟨.polynomial 43, [58, 9, 14, 4, 30], ⟨24, true, (21927/125000)⟩⟩, ⟨.polynomial 0, [5, 53, 56, 54, 29], ⟨36, true, (32609/250000)⟩⟩, ⟨.polynomial 1, [60, 10, 57, 49, 31], ⟨235, true, (279243/1000000)⟩⟩, ⟨.polynomial 4, [7, 38, 12, 43, 25], ⟨48, true, (155849/1000000)⟩⟩, ⟨.polynomial 42, [4, 39, 44, 15, 26], ⟨468, true, (112859/1000000)⟩⟩, ⟨.polynomial 12, [47, 48, 25, 53, 45, 6, 26], ⟨247, true, (26401/200000)⟩⟩, ⟨.polynomial 38, [21, 13, 18, 6, 22, 44, 30], ⟨369, true, (173153/1000000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (173153/1000000)⟩, ⟨247, true, (26401/200000)⟩, ⟨468, true, (112859/1000000)⟩, ⟨48, true, (155849/1000000)⟩, ⟨235, true, (279243/1000000)⟩, ⟨36, true, (32609/250000)⟩, ⟨24, true, (21927/125000)⟩, ⟨346, true, (11453/31250)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [65, 18, 4, 60, 21, 7, 37], ⟨246, true, (174729/1000000)⟩⟩, ⟨.polynomial 19, [50, 51, 54, 44, 10, 42, 34], ⟨178, true, (49187/250000)⟩⟩, ⟨.polynomial 21, [7, 58, 2], ⟨39, true, (396589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [37, 29, 61, 63, 15, 4, 11], ⟨267, true, (134597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [36, 47, 54, 59, 10, 15, 7], ⟨47, true, (211989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [37, 48, 55, 60, 4, 12, 7], ⟨467, true, (2257/12500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [31, 0, 50, 54, 71, 12, 69], ⟨27, true, (104527/1000000)⟩⟩, ⟨.polynomial 27, [68, 2, 55], ⟨34, true, (397989/1000000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (397989/1000000)⟩, ⟨27, true, (104527/1000000)⟩, ⟨467, true, (2257/12500)⟩, ⟨47, true, (211989/1000000)⟩, ⟨267, true, (134597/1000000)⟩, ⟨39, true, (396589/1000000)⟩, ⟨178, true, (49187/250000)⟩, ⟨246, true, (174729/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [60, 4, 47], ⟨127, true, (320597/1000000)⟩⟩, ⟨.polynomial 43, [74, 25, 30, 1, 46], ⟨24, true, (87721/500000)⟩⟩, ⟨.polynomial 0, [2, 69, 72, 70, 45], ⟨36, true, (65223/500000)⟩⟩, ⟨.polynomial 4, [3, 53, 27, 58, 40], ⟨48, true, (19483/125000)⟩⟩, ⟨.polynomial 12, [61, 62, 39, 67, 59, 3, 40], ⟨247, true, (132009/1000000)⟩⟩, ⟨.polynomial 18, [59, 30, 23, 56, 10, 54, 51], ⟨789, true, (29323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [48, 40, 72, 74, 7, 1, 5], ⟨267, true, (134607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,4, true⟩, [47, 58, 65, 70, 5, 7, 3], ⟨47, true, (10601/50000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (10601/50000)⟩, ⟨267, true, (134607/1000000)⟩, ⟨789, true, (29323/250000)⟩, ⟨247, true, (132009/1000000)⟩, ⟨48, true, (19483/125000)⟩, ⟨36, true, (65223/500000)⟩, ⟨24, true, (87721/500000)⟩, ⟨127, true, (320597/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨47, true, (10601/50000)⟩, ⟨267, true, (134607/1000000)⟩, ⟨789, true, (29323/250000)⟩, ⟨36, true, (65223/500000)⟩, ⟨178, true, (49187/250000)⟩, ⟨78, true, (58363/500000)⟩, ⟨129, true, (30829/100000)⟩, ⟨169, true, (12229/100000)⟩, ⟨146, false, (130963/250000)⟩, ⟨148, true, (25831/200000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 5, 14, 33, 35, 36, 40, 43, 44, 46, 48, 51, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 0,6, true⟩, [12, 18, 24, 28, 35, 3, 29], ⟨67, true, (20207/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 7,8, false⟩, [12, 8, 26, 27, 25, 5, 3], ⟨678, true, (57083/500000)⟩⟩, ⟨.polynomial 27, [35, 2, 24], ⟨34, true, (19901/50000)⟩⟩, ⟨.polynomial 44, [33, 2, 17], ⟨17, true, (57407/200000)⟩⟩, ⟨.polynomial 30, [30, 5, 18], ⟨127, true, (320607/1000000)⟩⟩, ⟨.polynomial 33, [24, 23, 3], ⟨368, true, (150083/500000)⟩⟩, ⟨.polynomial 0, [3, 37, 40, 38, 19], ⟨36, true, (130451/1000000)⟩⟩, ⟨.polynomial 12, [30, 31, 16, 35, 28, 2, 17], ⟨247, true, (13201/100000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (13201/100000)⟩, ⟨36, true, (130451/1000000)⟩, ⟨368, true, (150083/500000)⟩, ⟨127, true, (320607/1000000)⟩, ⟨17, true, (57407/200000)⟩, ⟨34, true, (19901/50000)⟩, ⟨678, true, (57083/500000)⟩, ⟨67, true, (20207/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [1, 38, 28], ⟨13, true, (316451/1000000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (316451/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-316451/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-30829/100000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-57407/200000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-57083/500000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-58363/500000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-13201/100000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (2093809/1562500)
end CoordinateRelation27
def factor27 : Polynomial := [((-130963/250000),[11]), ((5101161/6250000),[5, 10]), ((-5101161/6250000),[5]), ((130963/250000),[3, 10]), ((2093809/1562500),[7]), ((-2093809/1562500),[3, 6]), ((2093809/1562500),[6, 11]), ((-2093809/1562500),[7, 10])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (316451/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((316451/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨129, true, (30829/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((30829/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (57407/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((57407/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (57083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((57083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have he := hb (⟨78, true, (58363/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((58363/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (13201/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((13201/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (2739/5000) (3049/10000) (2093809/1562500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (2739/5000) (150083/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (150083/500000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (130963/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((130963/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((167073/1000000),(297559/1000000)), ((157949/1000000),(26491/100000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(188967/250000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(188967/250000)), ((179189/1000000),(252617/1000000)), ((334253/1000000),(229063/500000)), ((620223/1000000),(700163/1000000)), ((167073/1000000),(53417/250000)), ((983003/1000000),1), ((451413/1000000),(48931/100000)), ((319223/1000000),(45449/125000)), ((9417/10000),1)]

def box0 : Box := [((31/251),(515453/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((58541/250000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(515453/1000000)⟩, ⟨1,1,false,(48971/125000)⟩, ⟨1,2,true,(76029/125000)⟩, ⟨1,11,true,(370523/1000000)⟩, ⟨2,12,true,(58541/250000)⟩, ⟨3,2,false,(204049/250000)⟩, ⟨3,3,true,(151977/250000)⟩, ⟨3,10,true,(879949/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(515453/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((529671/1000000),(6783/8000)), ((128387/1000000),(89961/200000)), ((266669/1000000),(300281/500000)), ((11749/31250),(204049/250000)), ((134259/1000000),(133933/250000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((58541/250000),(31657/55000)), ((192481/250000),1)]
def cutGroup1 : List Cut := [⟨4,4,false,(1691/2000)⟩, ⟨5,5,false,(6783/8000)⟩, ⟨5,13,true,(192481/250000)⟩, ⟨6,6,true,(128387/1000000)⟩, ⟨7,6,false,(89961/200000)⟩, ⟨7,7,false,(300281/500000)⟩, ⟨8,9,true,(134259/1000000)⟩, ⟨9,8,false,(204049/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(246391/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((529671/1000000),(6783/8000)), ((128387/1000000),(414357/1000000)), ((34837/125000),(300281/500000)), ((51047/125000),(204049/250000)), ((134259/1000000),(443637/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((58541/250000),(31657/55000)), ((192481/250000),1)]
def cutGroup2 : List Cut := [⟨10,0,false,(496201/1000000)⟩, ⟨10,8,true,(79251/200000)⟩, ⟨11,9,false,(461903/1000000)⟩, ⟨12,0,false,(246391/500000)⟩, ⟨12,7,true,(34837/125000)⟩, ⟨13,9,false,(443637/1000000)⟩, ⟨14,8,true,(51047/125000)⟩, ⟨15,6,false,(414357/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134259/1000000),(246391/500000)), ((31/251),(48971/125000)), ((76029/125000),(100647/125000)), ((151977/250000),(6783/8000)), ((529671/1000000),(100647/125000)), ((151977/250000),(6783/8000)), ((128387/1000000),(414357/1000000)), ((34837/125000),(300281/500000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((58541/250000),(31657/55000)), ((192481/250000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(461527/1000000)⟩, ⟨16,9,false,(12629/31250)⟩, ⟨17,3,false,(6783/8000)⟩, ⟨17,5,true,(151977/250000)⟩, ⟨18,4,false,(204049/250000)⟩, ⟨19,0,true,(134259/1000000)⟩, ⟨20,2,false,(100647/125000)⟩, ⟨21,4,false,(100647/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(246391/500000)), ((66157/500000),(70541/200000)), ((76029/125000),(100647/125000)), ((151977/250000),(100647/125000)), ((151977/250000),(100647/125000)), ((151977/250000),(209283/250000)), ((128387/1000000),(97731/250000)), ((34837/125000),(300281/500000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((58541/250000),(567987/1000000)), ((192481/250000),1)]
def cutGroup4 : List Cut := [⟨22,3,false,(209283/250000)⟩, ⟨22,12,false,(567987/1000000)⟩, ⟨23,5,false,(209283/250000)⟩, ⟨24,1,true,(66157/500000)⟩, ⟨25,3,false,(100647/125000)⟩, ⟨25,4,true,(151977/250000)⟩, ⟨26,1,false,(70541/200000)⟩, ⟨27,6,false,(97731/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((27643/200000),(27757/62500)), ((133063/1000000),(6409/20000)), ((617789/1000000),(761581/1000000)), ((151977/250000),(100647/125000)), ((151977/250000),(100647/125000)), ((151977/250000),(209283/250000)), ((128387/1000000),(97731/250000)), ((34837/125000),(300281/500000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((103777/250000),(31657/55000)), ((150223/500000),(567987/1000000)), ((192481/250000),1)]
def cutGroup5 : List Cut := [⟨28,0,true,(27643/200000)⟩, ⟨29,1,true,(133063/1000000)⟩, ⟨0,0,false,(27757/62500)⟩, ⟨1,1,false,(6409/20000)⟩, ⟨1,2,true,(617789/1000000)⟩, ⟨1,11,true,(103777/250000)⟩, ⟨2,12,true,(150223/500000)⟩, ⟨3,2,false,(761581/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((27643/200000),(27757/62500)), ((133063/1000000),(6409/20000)), ((617789/1000000),(761581/1000000)), ((658429/1000000),(100647/125000)), ((151977/250000),(796373/1000000)), ((151977/250000),(812473/1000000)), ((137929/1000000),(97731/250000)), ((34837/125000),(300281/500000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((46517/50000),1), ((103777/250000),(112371/200000)), ((150223/500000),(34949/62500)), ((872611/1000000),1)]
def cutGroup6 : List Cut := [⟨3,3,true,(658429/1000000)⟩, ⟨3,10,true,(46517/50000)⟩, ⟨3,11,false,(112371/200000)⟩, ⟨4,4,false,(796373/1000000)⟩, ⟨5,5,false,(812473/1000000)⟩, ⟨5,12,false,(34949/62500)⟩, ⟨5,13,true,(872611/1000000)⟩, ⟨6,6,true,(137929/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((27643/200000),(4169/10000)), ((133063/1000000),(6409/20000)), ((617789/1000000),(761581/1000000)), ((658429/1000000),(100647/125000)), ((151977/250000),(796373/1000000)), ((151977/250000),(812473/1000000)), ((137929/1000000),(385877/1000000)), ((302967/1000000),(543213/1000000)), ((461527/1000000),(761581/1000000)), ((147967/1000000),(12629/31250)), ((46517/50000),1), ((103777/250000),(112371/200000)), ((150223/500000),(34949/62500)), ((872611/1000000),1)]
def cutGroup7 : List Cut := [⟨7,6,false,(385877/1000000)⟩, ⟨7,7,false,(543213/1000000)⟩, ⟨8,9,true,(147967/1000000)⟩, ⟨30,8,false,(96207/125000)⟩, ⟨9,8,false,(761581/1000000)⟩, ⟨10,0,false,(21779/50000)⟩, ⟨12,0,false,(4169/10000)⟩, ⟨12,7,true,(302967/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((147967/1000000),(4169/10000)), ((133063/1000000),(6409/20000)), ((617789/1000000),(761581/1000000)), ((658429/1000000),(199581/250000)), ((151977/250000),(761581/1000000)), ((658429/1000000),(812473/1000000)), ((158563/1000000),(362489/1000000)), ((302967/1000000),(543213/1000000)), ((63569/125000),(761581/1000000)), ((147967/1000000),(326281/1000000)), ((46517/50000),1), ((103777/250000),(112371/200000)), ((150223/500000),(34949/62500)), ((872611/1000000),1)]
def cutGroup8 : List Cut := [⟨31,6,true,(158563/1000000)⟩, ⟨15,6,false,(362489/1000000)⟩, ⟨16,8,true,(63569/125000)⟩, ⟨16,9,false,(326281/1000000)⟩, ⟨17,5,true,(658429/1000000)⟩, ⟨18,4,false,(761581/1000000)⟩, ⟨19,0,true,(147967/1000000)⟩, ⟨22,3,false,(199581/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((150343/1000000),(4169/10000)), ((71499/500000),(56097/200000)), ((658429/1000000),(761581/1000000)), ((658429/1000000),(761581/1000000)), ((658429/1000000),(761581/1000000)), ((658429/1000000),(199581/250000)), ((158563/1000000),(362489/1000000)), ((302967/1000000),(543213/1000000)), ((63569/125000),(761581/1000000)), ((147967/1000000),(326281/1000000)), ((46517/50000),1), ((103777/250000),(112371/200000)), ((150223/500000),(48931/100000)), ((872611/1000000),1)]
def cutGroup9 : List Cut := [⟨22,12,false,(48931/100000)⟩, ⟨23,5,false,(199581/250000)⟩, ⟨24,1,true,(71499/500000)⟩, ⟨25,3,false,(761581/1000000)⟩, ⟨25,4,true,(658429/1000000)⟩, ⟨26,1,false,(56097/200000)⟩, ⟨32,2,true,(658429/1000000)⟩, ⟨28,0,true,(150343/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((150343/1000000),(191403/500000)), ((71761/500000),(66253/250000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(761581/1000000)), ((658429/1000000),(761581/1000000)), ((658429/1000000),(199581/250000)), ((158563/1000000),(362489/1000000)), ((302967/1000000),(543213/1000000)), ((63569/125000),(761581/1000000)), ((147967/1000000),(326281/1000000)), ((983003/1000000),1), ((451413/1000000),(112371/200000)), ((319223/1000000),(48931/100000)), ((872611/1000000),1)]
def cutGroup10 : List Cut := [⟨29,1,true,(71761/500000)⟩, ⟨0,0,false,(191403/500000)⟩, ⟨1,1,false,(66253/250000)⟩, ⟨1,11,true,(451413/1000000)⟩, ⟨2,12,true,(319223/1000000)⟩, ⟨3,2,false,(700163/1000000)⟩, ⟨3,3,true,(180921/250000)⟩, ⟨3,10,true,(983003/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((150343/1000000),(191403/500000)), ((71761/500000),(66253/250000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(761581/1000000)), ((658429/1000000),(178307/250000)), ((658429/1000000),(763963/1000000)), ((158563/1000000),(75191/250000)), ((302967/1000000),(229063/500000)), ((63569/125000),(761581/1000000)), ((167073/1000000),(326281/1000000)), ((983003/1000000),1), ((451413/1000000),(48931/100000)), ((319223/1000000),(440957/1000000)), ((9417/10000),1)]
def cutGroup11 : List Cut := [⟨3,11,false,(48931/100000)⟩, ⟨4,4,false,(178307/250000)⟩, ⟨5,5,false,(763963/1000000)⟩, ⟨5,12,false,(440957/1000000)⟩, ⟨5,13,true,(9417/10000)⟩, ⟨7,6,false,(75191/250000)⟩, ⟨7,7,false,(229063/500000)⟩, ⟨8,9,true,(167073/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((150343/1000000),(297559/1000000)), ((71761/500000),(66253/250000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(761581/1000000)), ((658429/1000000),(178307/250000)), ((658429/1000000),(763963/1000000)), ((179189/1000000),(252617/1000000)), ((334253/1000000),(229063/500000)), ((63569/125000),(700163/1000000)), ((167073/1000000),(157697/500000)), ((983003/1000000),1), ((451413/1000000),(48931/100000)), ((319223/1000000),(440957/1000000)), ((9417/10000),1)]
def cutGroup12 : List Cut := [⟨30,8,false,(355433/500000)⟩, ⟨9,8,false,(700163/1000000)⟩, ⟨10,0,false,(354009/1000000)⟩, ⟨12,0,false,(297559/1000000)⟩, ⟨12,7,true,(334253/1000000)⟩, ⟨13,9,false,(157697/500000)⟩, ⟨31,6,true,(179189/1000000)⟩, ⟨15,6,false,(252617/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((167073/1000000),(297559/1000000)), ((71761/500000),(26491/100000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(188967/250000)), ((658429/1000000),(700163/1000000)), ((180921/250000),(763963/1000000)), ((179189/1000000),(252617/1000000)), ((334253/1000000),(229063/500000)), ((620223/1000000),(700163/1000000)), ((167073/1000000),(53417/250000)), ((983003/1000000),1), ((451413/1000000),(48931/100000)), ((319223/1000000),(45449/125000)), ((9417/10000),1)]
def cutGroup13 : List Cut := [⟨16,1,false,(26491/100000)⟩, ⟨16,8,true,(620223/1000000)⟩, ⟨16,9,false,(53417/250000)⟩, ⟨17,5,true,(180921/250000)⟩, ⟨18,4,false,(700163/1000000)⟩, ⟨19,0,true,(167073/1000000)⟩, ⟨22,3,false,(188967/250000)⟩, ⟨22,12,false,(45449/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨23,5,false,(188967/250000)⟩, ⟨24,1,true,(157949/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor25.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor25 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_false p hbox hs hstate36


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmmp
