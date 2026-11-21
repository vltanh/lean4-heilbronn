module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmpmp

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmpm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13558709325319/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-274147907/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-57454998037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((52459033/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-100609147481/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-263402459847/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-28548518909/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-63723/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-943220382329/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10014491/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-159137195793/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((362341880792633/3937562500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (20928365349/31500500000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (117570467/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25919126359/31500500000)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48711868791117/251000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((20928365349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51938619837/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51938619837/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (117570467/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((117570467/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25919126359/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25919126359/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81550450748319/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81550450748319/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (48711868791117/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-48711868791117/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86584078719883/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86584078719883/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 2 3 5 9
def clause : Clause := [[(1,[235, 479]), (-1,[359, 247]), (-1,[259, 347]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 70, 39], ⟨45, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [32, 30, 29], ⟨158, true, (380071/1000000)⟩⟩, ⟨.polynomial 2, [83, 71, 81, 75, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [79, 73, 78, 75, 24], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 4, [76, 73, 75, 74, 25], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 5, [81, 51, 80, 54, 10], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 6, [71, 53, 70, 57, 10], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 7, [72, 53, 0, 56, 12], ⟨237, true, (53033/500000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (53033/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨68, true, (68411/500000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, true, (380071/1000000)⟩, ⟨45, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 52, 70, 53, 22], ⟨389, true, (57431/500000)⟩⟩, ⟨.polynomial 9, [59, 55, 58, 56, 14], ⟨137, true, (209847/1000000)⟩⟩, ⟨.polynomial 10, [71, 59, 70, 60, 25], ⟨147, true, (9419/62500)⟩⟩, ⟨.polynomial 11, [62, 41, 58, 47, 14], ⟨359, true, (160557/1000000)⟩⟩, ⟨.polynomial 12, [86, 42, 79, 59, 30], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 13, [71, 56, 68, 60, 26], ⟨156, true, (30811/250000)⟩⟩, ⟨.polynomial 14, [11, 59, 83, 77, 21], ⟨38, true, (28241/250000)⟩⟩, ⟨.polynomial 15, [84, 41, 10, 44, 15], ⟨78, true, (58149/500000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (58149/500000)⟩, ⟨38, true, (28241/250000)⟩, ⟨156, true, (30811/250000)⟩, ⟨139, true, (2279/20000)⟩, ⟨359, true, (160557/1000000)⟩, ⟨147, true, (9419/62500)⟩, ⟨137, true, (209847/1000000)⟩, ⟨389, true, (57431/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 11, 2, 1, 59, 85, 32], ⟨356, true, (200447/1000000)⟩⟩, ⟨.polynomial 17, [68, 71, 57, 9, 64, 77, 21], ⟨257, true, (31991/200000)⟩⟩, ⟨.polynomial 18, [65, 70, 61, 74, 1, 71, 30], ⟨156, true, (62317/500000)⟩⟩, ⟨.polynomial 19, [98, 67, 88, 84, 16, 70, 43], ⟨258, true, (301861/1000000)⟩⟩, ⟨.polynomial 20, [100, 63, 92, 84, 97, 70, 42], ⟨246, true, (138693/1000000)⟩⟩, ⟨.polynomial 21, [20, 64, 91, 71, 93, 68, 43], ⟨456, true, (95331/500000)⟩⟩, ⟨.polynomial 22, [1, 9, 74, 72, 81, 65, 35], ⟨469, true, (138167/1000000)⟩⟩, ⟨.polynomial 23, [80, 10, 75, 70, 79, 66, 36], ⟨569, true, (130007/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (130007/1000000)⟩, ⟨469, true, (138167/1000000)⟩, ⟨456, true, (95331/500000)⟩, ⟨246, true, (138693/1000000)⟩, ⟨258, true, (301861/1000000)⟩, ⟨156, true, (62317/500000)⟩, ⟨257, true, (31991/200000)⟩, ⟨356, true, (200447/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 16, 80, 73, 83, 70, 35], ⟨379, true, (4669/50000)⟩⟩, ⟨.polynomial 25, [104, 59, 5, 97, 22, 3, 42], ⟨246, true, (28659/200000)⟩⟩, ⟨.polynomial 26, [105, 59, 95, 86, 23, 64, 33], ⟨47, true, (60563/500000)⟩⟩, ⟨.polynomial 27, [72, 95, 96, 70, 12, 8, 50], ⟨168, true, (59651/500000)⟩⟩, ⟨.polynomial 28, [73, 94, 97, 70, 13, 4, 51], ⟨689, true, (23999/200000)⟩⟩, ⟨.polynomial 29, [94, 57, 90, 70, 93, 62, 33], ⟨278, true, (2907/25000)⟩⟩, ⟨.polynomial 30, [24, 3, 79], ⟨34, true, (19291/50000)⟩⟩, ⟨.polynomial 31, [27, 99, 74], ⟨13, true, (308101/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (308101/1000000)⟩, ⟨34, true, (19291/50000)⟩, ⟨278, true, (2907/25000)⟩, ⟨689, true, (23999/200000)⟩, ⟨168, true, (59651/500000)⟩, ⟨47, true, (60563/500000)⟩, ⟨246, true, (28659/200000)⟩, ⟨379, true, (4669/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 102, 10], ⟨45, true, (188331/500000)⟩⟩, ⟨.polynomial 33, [6, 17, 66], ⟨48, true, (41303/125000)⟩⟩, ⟨.polynomial 34, [102, 29, 6], ⟨18, true, (87281/250000)⟩⟩, ⟨.polynomial 35, [30, 101, 6], ⟨89, true, (349817/1000000)⟩⟩, ⟨.polynomial 36, [28, 96, 85], ⟨234, true, (146033/500000)⟩⟩, ⟨.polynomial 37, [11, 89, 14], ⟨249, true, (187231/500000)⟩⟩, ⟨.polynomial 38, [98, 8, 71], ⟨248, true, (7557/25000)⟩⟩, ⟨.polynomial 39, [96, 91, 15], ⟨259, true, (316007/1000000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (316007/1000000)⟩, ⟨248, true, (7557/25000)⟩, ⟨249, true, (187231/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨89, true, (349817/1000000)⟩, ⟨18, true, (87281/250000)⟩, ⟨48, true, (41303/125000)⟩, ⟨45, true, (188331/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 10, 69], ⟨258, true, (73847/200000)⟩⟩, ⟨.polynomial 41, [90, 16, 73], ⟨349, true, (13969/50000)⟩⟩, ⟨.polynomial 42, [2, 67], ⟨59, true, (1441/12500)⟩⟩, ⟨.polynomial 43, [6], ⟨123, true, (146033/500000)⟩⟩, ⟨.polynomial 44, [95], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 28, 115, 41, 112, 32, 75], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 89, 114, 42, 115, 91, 44], ⟨568, true, (22261/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 90, 115, 43, 31, 88, 75], ⟨678, true, (48141/500000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (48141/500000)⟩, ⟨568, true, (22261/62500)⟩, ⟨169, true, (47611/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146033/500000)⟩, ⟨59, true, (1441/12500)⟩, ⟨349, true, (13969/50000)⟩, ⟨258, true, (73847/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨678, true, (48141/500000)⟩, ⟨568, true, (22261/62500)⟩, ⟨169, true, (47611/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146033/500000)⟩, ⟨59, true, (1441/12500)⟩, ⟨349, true, (13969/50000)⟩, ⟨258, true, (73847/200000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨248, true, (7557/25000)⟩, ⟨249, true, (187231/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨89, true, (349817/1000000)⟩, ⟨18, true, (87281/250000)⟩, ⟨48, true, (41303/125000)⟩, ⟨45, true, (188331/500000)⟩, ⟨13, true, (308101/1000000)⟩, ⟨34, true, (19291/50000)⟩, ⟨278, true, (2907/25000)⟩, ⟨168, true, (59651/500000)⟩, ⟨47, true, (60563/500000)⟩, ⟨246, true, (28659/200000)⟩, ⟨456, true, (95331/500000)⟩, ⟨156, true, (62317/500000)⟩, ⟨78, true, (58149/500000)⟩, ⟨38, true, (28241/250000)⟩, ⟨359, true, (160557/1000000)⟩, ⟨147, true, (9419/62500)⟩, ⟨137, true, (209847/1000000)⟩, ⟨389, true, (57431/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 29, 32, 33, 36, 37, 38, 39, 41, 44, 45, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 108, 109, 111, 114, 115, 116, 117, 118, 120, 123, 125, 126, 127, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [52, 67, 85, 31, 12, 29, 55], ⟨689, true, (132269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 23, 88, 89, 18, 90], ⟨36, true, (25747/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [53, 24, 89, 90, 16, 88], ⟨68, true, (144053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [54, 25, 90, 91, 96, 14, 33], ⟨236, true, (144111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [55, 26, 91, 92, 36, 13, 11], ⟨268, true, (21079/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [56, 27, 92, 93, 30, 76, 73], ⟨368, true, (12491/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [57, 28, 93, 94, 53, 68], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [56, 66, 31, 27, 100, 18, 89], ⟨237, true, (24749/200000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (24749/200000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨368, true, (12491/100000)⟩, ⟨268, true, (21079/125000)⟩, ⟨236, true, (144111/1000000)⟩, ⟨68, true, (144053/1000000)⟩, ⟨36, true, (25747/200000)⟩, ⟨689, true, (132269/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [54, 80, 88, 0, 87, 78, 72], ⟨157, true, (26493/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 76, 86, 5, 19, 15, 69], ⟨469, true, (39731/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 77, 87, 6, 18, 36, 68], ⟨569, true, (133943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [51, 70, 29, 91, 103, 26, 97], ⟨57, true, (88671/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [52, 71, 30, 92, 102, 100, 9], ⟨67, true, (100193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [53, 72, 31, 93, 91, 35, 14], ⟨567, true, (147291/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 37, 91, 92, 25, 88, 87], ⟨346, true, (154699/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [54, 38, 92, 93, 95, 78, 42], ⟨467, true, (49747/500000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (49747/500000)⟩, ⟨346, true, (154699/500000)⟩, ⟨567, true, (147291/1000000)⟩, ⟨67, true, (100193/1000000)⟩, ⟨57, true, (88671/250000)⟩, ⟨569, true, (133943/1000000)⟩, ⟨469, true, (39731/250000)⟩, ⟨157, true, (26493/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [53, 15, 91, 11, 107, 29, 100], ⟨16, true, (4807/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 80, 86, 89, 21, 98, 96], ⟨127, true, (70227/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [52, 74, 77, 45, 29, 22, 100], ⟨237, true, (35543/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [53, 75, 78, 46, 4, 86, 13], ⟨367, true, (126113/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 76, 77, 11, 109, 36, 45], ⟨37, true, (5687/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [14, 21, 78, 7, 107, 18], ⟨78, true, (130029/1000000)⟩⟩, ⟨.polynomial 45, [30, 65], ⟨359, true, (187357/1000000)⟩⟩, ⟨.polynomial 46, [10, 23], ⟨58, true, (28133/40000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (28133/40000)⟩, ⟨359, true, (187357/1000000)⟩, ⟨78, true, (130029/1000000)⟩, ⟨37, true, (5687/31250)⟩, ⟨367, true, (126113/1000000)⟩, ⟨237, true, (35543/250000)⟩, ⟨127, true, (70227/200000)⟩, ⟨16, true, (4807/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [3, 44, 96], ⟨34, true, (39611/100000)⟩⟩, ⟨.polynomial 48, [23, 8, 92], ⟨13, true, (34191/100000)⟩⟩, ⟨.polynomial 49, [46, 4, 85], ⟨48, true, (68831/200000)⟩⟩, ⟨.polynomial 50, [115, 110, 17], ⟨49, true, (86231/250000)⟩⟩, ⟨.polynomial 51, [11, 25, 47], ⟨18, true, (38353/100000)⟩⟩, ⟨.polynomial 52, [10, 109, 101], ⟨234, true, (82043/250000)⟩⟩, ⟨.polynomial 53, [26, 107, 97], ⟨123, true, (330111/1000000)⟩⟩, ⟨.polynomial 54, [27, 106, 97], ⟨239, true, (330111/1000000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (330111/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (82043/250000)⟩, ⟨18, true, (38353/100000)⟩, ⟨49, true, (86231/250000)⟩, ⟨48, true, (68831/200000)⟩, ⟨13, true, (34191/100000)⟩, ⟨34, true, (39611/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨239, true, (330111/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (82043/250000)⟩, ⟨18, true, (38353/100000)⟩, ⟨49, true, (86231/250000)⟩, ⟨48, true, (68831/200000)⟩, ⟨13, true, (34191/100000)⟩, ⟨34, true, (39611/100000)⟩, ⟨58, true, (28133/40000)⟩, ⟨359, true, (187357/1000000)⟩, ⟨367, true, (126113/1000000)⟩, ⟨237, true, (35543/250000)⟩, ⟨127, true, (70227/200000)⟩, ⟨16, true, (4807/40000)⟩, ⟨467, true, (49747/500000)⟩, ⟨67, true, (100193/1000000)⟩, ⟨57, true, (88671/250000)⟩, ⟨569, true, (133943/1000000)⟩, ⟨469, true, (39731/250000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨268, true, (21079/125000)⟩, ⟨689, true, (132269/1000000)⟩, ⟨678, true, (48141/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨59, true, (1441/12500)⟩, ⟨258, true, (73847/200000)⟩, ⟨45, true, (188331/500000)⟩, ⟨246, true, (28659/200000)⟩, ⟨38, true, (28241/250000)⟩, ⟨147, true, (9419/62500)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 31, 32, 34, 35, 37, 39, 47, 53, 57, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [29, 70, 18], ⟨249, true, (395219/1000000)⟩⟩, ⟨.polynomial 56, [74, 71, 18], ⟨259, true, (319943/1000000)⟩⟩, ⟨.polynomial 57, [23, 72, 24], ⟨289, true, (393901/1000000)⟩⟩, ⟨.polynomial 58, [70, 13, 17], ⟨346, true, (318607/1000000)⟩⟩, ⟨.polynomial 59, [18, 60, 27], ⟨468, true, (36097/125000)⟩⟩, ⟨.polynomial 1, [24, 59, 58], ⟨158, true, (49743/125000)⟩⟩, ⟨.polynomial 2, [92, 14, 91, 36, 57], ⟨28, true, (110583/1000000)⟩⟩, ⟨.polynomial 4, [88, 15, 12, 87, 56], ⟨68, true, (29459/200000)⟩⟩]
def state10 : List Endpoint := [⟨68, true, (29459/200000)⟩, ⟨28, true, (110583/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨468, true, (36097/125000)⟩, ⟨346, true, (318607/1000000)⟩, ⟨289, true, (393901/1000000)⟩, ⟨259, true, (319943/1000000)⟩, ⟨249, true, (395219/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [77, 71, 4, 74, 43], ⟨356, true, (222139/1000000)⟩⟩, ⟨.polynomial 61, [17, 67, 35, 68, 58], ⟨589, true, (115111/1000000)⟩⟩, ⟨.polynomial 12, [16, 65, 89, 76, 57], ⟨139, true, (24563/200000)⟩⟩, ⟨.polynomial 62, [14, 66, 90, 5, 58], ⟨189, true, (55059/500000)⟩⟩, ⟨.polynomial 14, [5, 76, 20, 89, 50], ⟨38, true, (116493/1000000)⟩⟩, ⟨.polynomial 15, [21, 36, 5, 67, 33], ⟨78, true, (131973/1000000)⟩⟩, ⟨.polynomial 63, [91, 4, 11, 78, 52], ⟨389, true, (2919/20000)⟩⟩, ⟨.polynomial 64, [78, 19, 39, 22, 4, 96, 63], ⟨369, true, (107861/1000000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (107861/1000000)⟩, ⟨389, true, (2919/20000)⟩, ⟨78, true, (131973/1000000)⟩, ⟨38, true, (116493/1000000)⟩, ⟨189, true, (55059/500000)⟩, ⟨139, true, (24563/200000)⟩, ⟨589, true, (115111/1000000)⟩, ⟨356, true, (222139/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [18, 29, 84, 99, 17, 97, 57], ⟨36, true, (5457/40000)⟩⟩, ⟨.polynomial 17, [86, 29, 78, 28, 83, 92, 52], ⟨257, true, (47001/250000)⟩⟩, ⟨.polynomial 66, [86, 88, 81, 17, 14, 89, 61], ⟨146, true, (76909/500000)⟩⟩, ⟨.polynomial 18, [85, 89, 82, 17, 10, 90, 62], ⟨156, true, (13237/100000)⟩⟩, ⟨.polynomial 21, [48, 83, 100, 88, 101, 86, 70], ⟨456, true, (202619/1000000)⟩⟩, ⟨.polynomial 67, [101, 53, 36, 87, 37, 84, 71], ⟨567, true, (79979/500000)⟩⟩, ⟨.polynomial 23, [95, 11, 92, 88, 20, 85, 66], ⟨569, true, (68513/500000)⟩⟩, ⟨.polynomial 24, [81, 34, 21, 90, 22, 88, 65], ⟨379, true, (120557/1000000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (120557/1000000)⟩, ⟨569, true, (68513/500000)⟩, ⟨567, true, (79979/500000)⟩, ⟨456, true, (202619/1000000)⟩, ⟨156, true, (13237/100000)⟩, ⟨146, true, (76909/500000)⟩, ⟨257, true, (47001/250000)⟩, ⟨36, true, (5457/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [109, 19, 51, 105, 17, 3, 70], ⟨246, true, (78331/500000)⟩⟩, ⟨.polynomial 26, [110, 81, 33, 100, 18, 85, 63], ⟨47, true, (61501/500000)⟩⟩, ⟨.polynomial 68, [35, 101, 24, 93, 26, 86, 71], ⟨479, true, (51713/500000)⟩⟩, ⟨.polynomial 27, [91, 40, 35, 90, 14, 7, 78], ⟨168, true, (16309/125000)⟩⟩, ⟨.polynomial 28, [92, 106, 36, 12, 15, 5, 79], ⟨689, true, (26873/200000)⟩⟩, ⟨.polynomial 29, [31, 82, 105, 91, 30, 85, 64], ⟨278, true, (126921/1000000)⟩⟩, ⟨.polynomial 31, [13, 43, 93], ⟨13, true, (437/1250)⟩⟩, ⟨.polynomial 32, [112, 111, 10], ⟨45, true, (388619/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (388619/1000000)⟩, ⟨13, true, (437/1250)⟩, ⟨278, true, (126921/1000000)⟩, ⟨689, true, (26873/200000)⟩, ⟨168, true, (16309/125000)⟩, ⟨479, true, (51713/500000)⟩, ⟨47, true, (61501/500000)⟩, ⟨246, true, (78331/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [6, 18, 88], ⟨48, true, (13919/40000)⟩⟩, ⟨.polynomial 69, [79, 19, 87], ⟨57, false, (325761/500000)⟩⟩, ⟨.polynomial 34, [47, 26, 6], ⟨18, true, (198971/500000)⟩⟩, ⟨.polynomial 38, [110, 5, 91], ⟨248, true, (312921/1000000)⟩⟩, ⟨.polynomial 39, [109, 106, 13], ⟨259, true, (161513/500000)⟩⟩, ⟨.polynomial 40, [19, 7, 91], ⟨258, true, (16317/40000)⟩⟩, ⟨.polynomial 70, [59, 108, 9], ⟨289, true, (395997/1000000)⟩⟩, ⟨.polynomial 41, [106, 15, 12], ⟨349, true, (316983/1000000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (316983/1000000)⟩, ⟨289, true, (395997/1000000)⟩, ⟨258, true, (16317/40000)⟩, ⟨259, true, (161513/500000)⟩, ⟨248, true, (312921/1000000)⟩, ⟨18, true, (198971/500000)⟩, ⟨57, false, (325761/500000)⟩, ⟨48, true, (13919/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨349, true, (316983/1000000)⟩, ⟨289, true, (395997/1000000)⟩, ⟨258, true, (16317/40000)⟩, ⟨259, true, (161513/500000)⟩, ⟨248, true, (312921/1000000)⟩, ⟨18, true, (198971/500000)⟩, ⟨57, false, (325761/500000)⟩, ⟨48, true, (13919/40000)⟩, ⟨45, true, (388619/1000000)⟩, ⟨13, true, (437/1250)⟩, ⟨278, true, (126921/1000000)⟩, ⟨168, true, (16309/125000)⟩, ⟨47, true, (61501/500000)⟩, ⟨246, true, (78331/500000)⟩, ⟨567, true, (79979/500000)⟩, ⟨456, true, (202619/1000000)⟩, ⟨146, true, (76909/500000)⟩, ⟨36, true, (5457/40000)⟩, ⟨369, true, (107861/1000000)⟩, ⟨389, true, (2919/20000)⟩, ⟨78, true, (131973/1000000)⟩, ⟨38, true, (116493/1000000)⟩, ⟨189, true, (55059/500000)⟩, ⟨139, true, (24563/200000)⟩, ⟨356, true, (222139/1000000)⟩, ⟨28, true, (110583/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨346, true, (318607/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (82043/250000)⟩, ⟨49, true, (86231/250000)⟩, ⟨58, true, (28133/40000)⟩, ⟨359, true, (187357/1000000)⟩, ⟨16, true, (4807/40000)⟩, ⟨467, true, (49747/500000)⟩, ⟨67, true, (100193/1000000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (9419/62500)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 41, 42, 44, 48, 49, 53, 54, 55, 59, 60, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [3, 60], ⟨59, true, (117841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 25, 89, 18, 88, 24, 64], ⟨169, true, (96163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 73, 35, 19, 32, 2, 67], ⟨469, true, (169283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 74, 36, 20, 23, 73, 64], ⟨678, true, (98491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 19, 92, 93, 11, 35], ⟨68, true, (147833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [62, 20, 93, 94, 30, 9, 7], ⟨268, true, (180847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 22, 39, 95, 100, 35, 34], ⟨236, true, (159817/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [13, 21, 42, 95, 28, 79, 77], ⟨368, true, (127371/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (127371/1000000)⟩, ⟨236, true, (159817/1000000)⟩, ⟨268, true, (180847/1000000)⟩, ⟨68, true, (147833/1000000)⟩, ⟨678, true, (98491/1000000)⟩, ⟨469, true, (169283/1000000)⟩, ⟨169, true, (96163/1000000)⟩, ⟨59, true, (117841/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 79, 88, 1, 11, 40, 71], ⟨569, true, (138709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 80, 89, 2, 10, 28, 31], ⟨689, true, (3109/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [58, 74, 20, 93, 103, 18, 41], ⟨57, true, (5623/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [59, 75, 21, 94, 102, 100, 6], ⟨67, true, (50363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 2, 90, 6, 104, 17, 99], ⟨16, true, (25071/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 81, 86, 88, 41, 97, 95], ⟨127, true, (74827/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 75, 78, 53, 43, 42, 99], ⟨237, true, (15133/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [57, 76, 79, 54, 42, 86, 7], ⟨367, true, (127743/1000000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (127743/1000000)⟩, ⟨237, true, (15133/100000)⟩, ⟨127, true, (74827/200000)⟩, ⟨16, true, (25071/200000)⟩, ⟨67, true, (50363/500000)⟩, ⟨57, true, (5623/15625)⟩, ⟨689, true, (3109/20000)⟩, ⟨569, true, (138709/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 77, 78, 52, 106, 25, 37], ⟨37, true, (189399/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [54, 13, 79, 31, 48, 12], ⟨78, true, (33643/250000)⟩⟩, ⟨.polynomial 45, [21, 69], ⟨359, true, (191519/1000000)⟩⟩, ⟨.polynomial 46, [7, 15], ⟨58, true, (706067/1000000)⟩⟩, ⟨.polynomial 47, [3, 32, 95], ⟨34, true, (405401/1000000)⟩⟩, ⟨.polynomial 48, [38, 8, 92], ⟨13, true, (17739/50000)⟩⟩, ⟨.polynomial 49, [34, 4, 86], ⟨48, true, (175287/500000)⟩⟩, ⟨.polynomial 50, [112, 109, 20], ⟨49, true, (355283/1000000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (355283/1000000)⟩, ⟨48, true, (175287/500000)⟩, ⟨13, true, (17739/50000)⟩, ⟨34, true, (405401/1000000)⟩, ⟨58, true, (706067/1000000)⟩, ⟨359, true, (191519/1000000)⟩, ⟨78, true, (33643/250000)⟩, ⟨37, true, (189399/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨49, true, (355283/1000000)⟩, ⟨48, true, (175287/500000)⟩, ⟨13, true, (17739/50000)⟩, ⟨34, true, (405401/1000000)⟩, ⟨58, true, (706067/1000000)⟩, ⟨359, true, (191519/1000000)⟩, ⟨367, true, (127743/1000000)⟩, ⟨237, true, (15133/100000)⟩, ⟨127, true, (74827/200000)⟩, ⟨16, true, (25071/200000)⟩, ⟨67, true, (50363/500000)⟩, ⟨57, true, (5623/15625)⟩, ⟨689, true, (3109/20000)⟩, ⟨569, true, (138709/1000000)⟩, ⟨236, true, (159817/1000000)⟩, ⟨268, true, (180847/1000000)⟩, ⟨68, true, (147833/1000000)⟩, ⟨678, true, (98491/1000000)⟩, ⟨469, true, (169283/1000000)⟩, ⟨169, true, (96163/1000000)⟩, ⟨59, true, (117841/1000000)⟩, ⟨258, true, (16317/40000)⟩, ⟨45, true, (388619/1000000)⟩, ⟨168, true, (16309/125000)⟩, ⟨246, true, (78331/500000)⟩, ⟨369, true, (107861/1000000)⟩, ⟨38, true, (116493/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨467, true, (49747/500000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 32, 35, 37, 42, 45, 50, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [9, 16, 23], ⟨18, true, (20183/50000)⟩⟩, ⟨.polynomial 52, [8, 76, 68], ⟨234, true, (33733/100000)⟩⟩, ⟨.polynomial 53, [16, 74, 65], ⟨123, true, (345817/1000000)⟩⟩, ⟨.polynomial 54, [17, 73, 28], ⟨239, true, (180339/500000)⟩⟩, ⟨.polynomial 55, [28, 74, 22], ⟨249, true, (83789/200000)⟩⟩, ⟨.polynomial 56, [78, 75, 18], ⟨259, true, (324709/1000000)⟩⟩, ⟨.polynomial 57, [21, 76, 18], ⟨289, true, (429297/1000000)⟩⟩, ⟨.polynomial 58, [74, 13, 35], ⟨346, true, (320237/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (320237/1000000)⟩, ⟨289, true, (429297/1000000)⟩, ⟨259, true, (324709/1000000)⟩, ⟨249, true, (83789/200000)⟩, ⟨239, true, (180339/500000)⟩, ⟨123, true, (345817/1000000)⟩, ⟨234, true, (33733/100000)⟩, ⟨18, true, (20183/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [36, 64, 25], ⟨468, true, (58197/200000)⟩⟩, ⟨.polynomial 2, [95, 13, 94, 35, 60], ⟨28, true, (55999/500000)⟩⟩, ⟨.polynomial 4, [91, 14, 11, 90, 59], ⟨68, true, (18573/125000)⟩⟩, ⟨.polynomial 6, [9, 77, 8, 80, 46], ⟨235, true, (39241/125000)⟩⟩, ⟨.polynomial 60, [81, 75, 4, 78, 47], ⟨356, true, (55781/250000)⟩⟩, ⟨.polynomial 61, [17, 71, 33, 72, 62], ⟨589, true, (115857/1000000)⟩⟩, ⟨.polynomial 12, [16, 69, 93, 80, 61], ⟨139, true, (124629/1000000)⟩⟩, ⟨.polynomial 62, [14, 70, 94, 42, 62], ⟨189, true, (22591/200000)⟩⟩]
def state19 : List Endpoint := [⟨189, true, (22591/200000)⟩, ⟨139, true, (124629/1000000)⟩, ⟨589, true, (115857/1000000)⟩, ⟨356, true, (55781/250000)⟩, ⟨235, true, (39241/125000)⟩, ⟨68, true, (18573/125000)⟩, ⟨28, true, (55999/500000)⟩, ⟨468, true, (58197/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [6, 80, 20, 93, 54], ⟨38, true, (117279/1000000)⟩⟩, ⟨.polynomial 15, [21, 34, 6, 71, 47], ⟨78, true, (135123/1000000)⟩⟩, ⟨.polynomial 63, [95, 4, 11, 82, 56], ⟨389, true, (31597/200000)⟩⟩, ⟨.polynomial 64, [82, 19, 38, 22, 4, 100, 67], ⟨369, true, (55523/500000)⟩⟩, ⟨.polynomial 65, [18, 29, 88, 103, 17, 101, 61], ⟨36, true, (141341/1000000)⟩⟩, ⟨.polynomial 17, [90, 29, 82, 28, 87, 96, 56], ⟨257, true, (24577/125000)⟩⟩, ⟨.polynomial 66, [90, 92, 85, 17, 14, 93, 65], ⟨146, true, (3139/20000)⟩⟩, ⟨.polynomial 18, [89, 93, 86, 17, 10, 94, 66], ⟨156, true, (3327/25000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (3327/25000)⟩, ⟨146, true, (3139/20000)⟩, ⟨257, true, (24577/125000)⟩, ⟨36, true, (141341/1000000)⟩, ⟨369, true, (55523/500000)⟩, ⟨389, true, (31597/200000)⟩, ⟨78, true, (135123/1000000)⟩, ⟨38, true, (117279/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [46, 87, 104, 92, 105, 90, 74], ⟨456, true, (12769/62500)⟩⟩, ⟨.polynomial 67, [105, 57, 35, 91, 36, 88, 75], ⟨567, true, (40279/250000)⟩⟩, ⟨.polynomial 24, [84, 33, 20, 93, 21, 91, 68], ⟨379, true, (31463/250000)⟩⟩, ⟨.polynomial 25, [112, 18, 48, 108, 17, 2, 73], ⟨246, true, (162013/1000000)⟩⟩, ⟨.polynomial 26, [113, 84, 32, 103, 18, 88, 66], ⟨47, true, (12347/100000)⟩⟩, ⟨.polynomial 71, [95, 104, 103, 96, 26, 89, 74], ⟨147, true, (75367/500000)⟩⟩, ⟨.polynomial 68, [35, 105, 24, 97, 26, 90, 75], ⟨479, true, (6769/62500)⟩⟩, ⟨.polynomial 27, [95, 40, 35, 94, 14, 7, 82], ⟨168, true, (1061/8000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (1061/8000)⟩, ⟨479, true, (6769/62500)⟩, ⟨147, true, (75367/500000)⟩, ⟨47, true, (12347/100000)⟩, ⟨246, true, (162013/1000000)⟩, ⟨379, true, (31463/250000)⟩, ⟨567, true, (40279/250000)⟩, ⟨456, true, (12769/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 72, [20, 85, 106, 94, 29, 86, 63], ⟨278, true, (129593/1000000)⟩⟩, ⟨.polynomial 31, [12, 42, 96], ⟨13, true, (22481/62500)⟩⟩, ⟨.polynomial 32, [115, 114, 9], ⟨45, true, (12197/31250)⟩⟩, ⟨.polynomial 33, [6, 17, 91], ⟨48, true, (351593/1000000)⟩⟩, ⟨.polynomial 69, [82, 18, 90], ⟨57, false, (162093/250000)⟩⟩, ⟨.polynomial 34, [46, 26, 5], ⟨18, true, (101641/250000)⟩⟩, ⟨.polynomial 38, [113, 5, 94], ⟨248, true, (315593/1000000)⟩⟩, ⟨.polynomial 40, [17, 6, 93], ⟨258, true, (419209/1000000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (419209/1000000)⟩, ⟨248, true, (315593/1000000)⟩, ⟨18, true, (101641/250000)⟩, ⟨57, false, (162093/250000)⟩, ⟨48, true, (351593/1000000)⟩, ⟨45, true, (12197/31250)⟩, ⟨13, true, (22481/62500)⟩, ⟨278, true, (129593/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 41, [107, 13, 9], ⟨349, true, (81789/250000)⟩⟩, ⟨.polynomial 42, [35, 93], ⟨59, true, (23691/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 29, 122, 21, 121, 27, 97], ⟨169, true, (19271/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [93, 106, 52, 22, 43, 2, 100], ⟨469, true, (174433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 107, 53, 23, 26, 106, 97], ⟨678, true, (19787/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [94, 20, 125, 126, 9, 49], ⟨68, true, (148727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [95, 21, 126, 127, 36, 7, 6], ⟨268, true, (183827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [95, 24, 56, 128, 133, 45, 44], ⟨236, true, (1649/10000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (1649/10000)⟩, ⟨268, true, (183827/1000000)⟩, ⟨68, true, (148727/1000000)⟩, ⟨678, true, (19787/200000)⟩, ⟨469, true, (174433/1000000)⟩, ⟨169, true, (19271/200000)⟩, ⟨59, true, (23691/200000)⟩, ⟨349, true, (81789/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨236, true, (1649/10000)⟩, ⟨268, true, (183827/1000000)⟩, ⟨68, true, (148727/1000000)⟩, ⟨678, true, (19787/200000)⟩, ⟨469, true, (174433/1000000)⟩, ⟨169, true, (19271/200000)⟩, ⟨59, true, (23691/200000)⟩, ⟨258, true, (419209/1000000)⟩, ⟨18, true, (101641/250000)⟩, ⟨57, false, (162093/250000)⟩, ⟨45, true, (12197/31250)⟩, ⟨13, true, (22481/62500)⟩, ⟨278, true, (129593/1000000)⟩, ⟨168, true, (1061/8000)⟩, ⟨147, true, (75367/500000)⟩, ⟨47, true, (12347/100000)⟩, ⟨246, true, (162013/1000000)⟩, ⟨567, true, (40279/250000)⟩, ⟨156, true, (3327/25000)⟩, ⟨36, true, (141341/1000000)⟩, ⟨369, true, (55523/500000)⟩, ⟨389, true, (31597/200000)⟩, ⟨38, true, (117279/1000000)⟩, ⟨189, true, (22591/200000)⟩, ⟨346, true, (320237/1000000)⟩, ⟨289, true, (429297/1000000)⟩, ⟨259, true, (324709/1000000)⟩, ⟨123, true, (345817/1000000)⟩, ⟨234, true, (33733/100000)⟩, ⟨58, true, (706067/1000000)⟩, ⟨359, true, (191519/1000000)⟩, ⟨67, true, (50363/500000)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 24, 27, 28, 29, 31, 32, 40, 41, 42, 45, 46, 52, 53, 58, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [9, 17, 31, 84, 22, 68, 66], ⟨368, true, (15991/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [49, 68, 77, 1, 27, 31, 60], ⟨569, true, (34883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [50, 69, 78, 2, 27, 23, 25], ⟨689, true, (40969/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [47, 63, 15, 82, 92, 13, 32], ⟨57, true, (361033/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [48, 64, 16, 83, 91, 89, 6], ⟨67, true, (25213/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [48, 23, 81, 82, 84, 69, 19], ⟨467, true, (99497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 3, 80, 7, 94, 14, 89], ⟨16, true, (12627/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [47, 71, 76, 78, 34, 87, 85], ⟨127, true, (383279/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (383279/1000000)⟩, ⟨16, true, (12627/100000)⟩, ⟨467, true, (99497/1000000)⟩, ⟨67, true, (25213/250000)⟩, ⟨57, true, (361033/1000000)⟩, ⟨689, true, (40969/250000)⟩, ⟨569, true, (34883/250000)⟩, ⟨368, true, (15991/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [46, 65, 68, 22, 36, 35, 89], ⟨237, true, (154401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [47, 66, 69, 23, 33, 76, 8], ⟨367, true, (128057/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 67, 68, 43, 96, 21, 32], ⟨37, true, (95573/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [45, 14, 69, 28, 40, 13], ⟨78, true, (135653/1000000)⟩⟩, ⟨.polynomial 45, [38, 59], ⟨359, true, (192517/1000000)⟩⟩, ⟨.polynomial 46, [8, 16], ⟨58, true, (706637/1000000)⟩⟩, ⟨.polynomial 47, [3, 29, 85], ⟨34, true, (6369/15625)⟩⟩, ⟨.polynomial 48, [34, 8, 82], ⟨13, true, (360611/1000000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (360611/1000000)⟩, ⟨34, true, (6369/15625)⟩, ⟨58, true, (706637/1000000)⟩, ⟨359, true, (192517/1000000)⟩, ⟨78, true, (135653/1000000)⟩, ⟨37, true, (95573/500000)⟩, ⟨367, true, (128057/1000000)⟩, ⟨237, true, (154401/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [31, 4, 76], ⟨48, true, (352123/1000000)⟩⟩, ⟨.polynomial 50, [102, 99, 21], ⟨49, true, (360433/1000000)⟩⟩, ⟨.polynomial 51, [11, 20, 31], ⟨18, true, (203811/500000)⟩⟩, ⟨.polynomial 52, [10, 98, 90], ⟨234, true, (340401/1000000)⟩⟩, ⟨.polynomial 53, [20, 96, 87], ⟨123, true, (3509/10000)⟩⟩, ⟨.polynomial 54, [21, 95, 41], ⟨239, true, (184473/500000)⟩⟩, ⟨.polynomial 55, [38, 96, 26], ⟨249, true, (214723/500000)⟩⟩, ⟨.polynomial 56, [100, 97, 21], ⟨259, true, (81383/250000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (81383/250000)⟩, ⟨249, true, (214723/500000)⟩, ⟨239, true, (184473/500000)⟩, ⟨123, true, (3509/10000)⟩, ⟨234, true, (340401/1000000)⟩, ⟨18, true, (203811/500000)⟩, ⟨49, true, (360433/1000000)⟩, ⟨48, true, (352123/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [25, 98, 21], ⟨289, true, (440703/1000000)⟩⟩, ⟨.polynomial 58, [96, 15, 19], ⟨346, true, (160277/500000)⟩⟩, ⟨.polynomial 59, [20, 86, 29], ⟨468, true, (36429/125000)⟩⟩, ⟨.polynomial 2, [117, 13, 116, 49, 82], ⟨28, true, (28077/250000)⟩⟩, ⟨.polynomial 4, [113, 14, 11, 112, 81], ⟨68, true, (74441/500000)⟩⟩, ⟨.polynomial 6, [9, 99, 8, 102, 68], ⟨235, true, (158701/500000)⟩⟩, ⟨.polynomial 60, [103, 97, 4, 100, 69], ⟨356, true, (55829/250000)⟩⟩, ⟨.polynomial 61, [17, 93, 37, 94, 84], ⟨589, true, (116023/1000000)⟩⟩]
def state27 : List Endpoint := [⟨589, true, (116023/1000000)⟩, ⟨356, true, (55829/250000)⟩, ⟨235, true, (158701/500000)⟩, ⟨68, true, (74441/500000)⟩, ⟨28, true, (28077/250000)⟩, ⟨468, true, (36429/125000)⟩, ⟨346, true, (160277/500000)⟩, ⟨289, true, (440703/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨589, true, (116023/1000000)⟩, ⟨356, true, (55829/250000)⟩, ⟨235, true, (158701/500000)⟩, ⟨68, true, (74441/500000)⟩, ⟨28, true, (28077/250000)⟩, ⟨468, true, (36429/125000)⟩, ⟨346, true, (160277/500000)⟩, ⟨289, true, (440703/1000000)⟩, ⟨259, true, (81383/250000)⟩, ⟨249, true, (214723/500000)⟩, ⟨239, true, (184473/500000)⟩, ⟨123, true, (3509/10000)⟩, ⟨234, true, (340401/1000000)⟩, ⟨18, true, (203811/500000)⟩, ⟨49, true, (360433/1000000)⟩, ⟨13, true, (360611/1000000)⟩, ⟨34, true, (6369/15625)⟩, ⟨58, true, (706637/1000000)⟩, ⟨359, true, (192517/1000000)⟩, ⟨237, true, (154401/1000000)⟩, ⟨127, true, (383279/1000000)⟩, ⟨16, true, (12627/100000)⟩, ⟨67, true, (25213/250000)⟩, ⟨57, true, (361033/1000000)⟩, ⟨678, true, (19787/200000)⟩, ⟨169, true, (19271/200000)⟩, ⟨258, true, (419209/1000000)⟩, ⟨45, true, (12197/31250)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 25, 27, 28, 35, 37, 39, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [15, 55, 79, 66, 47], ⟨139, true, (2509/20000)⟩⟩, ⟨.polynomial 62, [14, 56, 80, 29, 48], ⟨189, true, (113513/1000000)⟩⟩, ⟨.polynomial 14, [6, 66, 19, 79, 40], ⟨38, true, (14681/125000)⟩⟩, ⟨.polynomial 15, [20, 27, 6, 57, 33], ⟨78, true, (16971/125000)⟩⟩, ⟨.polynomial 63, [81, 4, 11, 68, 42], ⟨389, true, (32371/200000)⟩⟩, ⟨.polynomial 64, [68, 19, 30, 21, 4, 86, 53], ⟨369, true, (11217/100000)⟩⟩, ⟨.polynomial 65, [18, 27, 74, 89, 17, 87, 47], ⟨36, true, (5707/40000)⟩⟩, ⟨.polynomial 17, [76, 27, 68, 26, 73, 82, 42], ⟨257, true, (199959/1000000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (199959/1000000)⟩, ⟨36, true, (5707/40000)⟩, ⟨369, true, (11217/100000)⟩, ⟨389, true, (32371/200000)⟩, ⟨78, true, (16971/125000)⟩, ⟨38, true, (14681/125000)⟩, ⟨189, true, (113513/1000000)⟩, ⟨139, true, (2509/20000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [76, 78, 71, 17, 14, 79, 51], ⟨146, true, (79143/500000)⟩⟩, ⟨.polynomial 18, [75, 79, 72, 17, 10, 80, 52], ⟨156, true, (26641/200000)⟩⟩, ⟨.polynomial 21, [37, 73, 90, 78, 91, 76, 60], ⟨456, true, (102271/500000)⟩⟩, ⟨.polynomial 67, [91, 43, 33, 77, 34, 74, 61], ⟨567, true, (161381/1000000)⟩⟩, ⟨.polynomial 24, [70, 31, 20, 79, 21, 77, 54], ⟨379, true, (31969/250000)⟩⟩, ⟨.polynomial 25, [98, 18, 39, 94, 17, 2, 59], ⟨246, true, (32691/200000)⟩⟩, ⟨.polynomial 26, [99, 70, 31, 89, 18, 74, 52], ⟨47, true, (123569/1000000)⟩⟩, ⟨.polynomial 71, [81, 90, 89, 82, 26, 75, 60], ⟨147, true, (75681/500000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (75681/500000)⟩, ⟨47, true, (123569/1000000)⟩, ⟨246, true, (32691/200000)⟩, ⟨379, true, (31969/250000)⟩, ⟨567, true, (161381/1000000)⟩, ⟨456, true, (102271/500000)⟩, ⟨156, true, (26641/200000)⟩, ⟨146, true, (79143/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [34, 91, 24, 83, 26, 76, 61], ⟨479, true, (2191/20000)⟩⟩, ⟨.polynomial 27, [81, 38, 34, 80, 14, 7, 68], ⟨168, true, (133019/1000000)⟩⟩, ⟨.polynomial 72, [20, 71, 92, 80, 29, 72, 49], ⟨278, true, (130697/1000000)⟩⟩, ⟨.polynomial 31, [12, 40, 82], ⟨13, true, (72389/200000)⟩⟩, ⟨.polynomial 32, [101, 100, 9], ⟨45, true, (195271/500000)⟩⟩, ⟨.polynomial 33, [6, 17, 77], ⟨48, true, (352337/1000000)⟩⟩, ⟨.polynomial 69, [68, 18, 76], ⟨57, false, (647727/1000000)⟩⟩, ⟨.polynomial 34, [44, 26, 5], ⟨18, true, (408171/1000000)⟩⟩]
def state30 : List Endpoint := [⟨18, true, (408171/1000000)⟩, ⟨57, false, (647727/1000000)⟩, ⟨48, true, (352337/1000000)⟩, ⟨45, true, (195271/500000)⟩, ⟨13, true, (72389/200000)⟩, ⟨278, true, (130697/1000000)⟩, ⟨168, true, (133019/1000000)⟩, ⟨479, true, (2191/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [99, 5, 80], ⟨248, true, (316697/1000000)⟩⟩, ⟨.polynomial 40, [17, 6, 79], ⟨258, true, (52957/125000)⟩⟩, ⟨.polynomial 41, [93, 13, 9], ⟨349, true, (165213/500000)⟩⟩, ⟨.polynomial 42, [35, 79], ⟨59, true, (23751/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 29, 108, 21, 107, 27, 83], ⟨169, true, (96443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [79, 92, 50, 22, 43, 2, 86], ⟨469, true, (44027/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 93, 51, 23, 26, 92, 83], ⟨678, true, (49513/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 20, 111, 112, 9, 48], ⟨68, true, (9307/62500)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (9307/62500)⟩, ⟨678, true, (49513/500000)⟩, ⟨469, true, (44027/250000)⟩, ⟨169, true, (96443/1000000)⟩, ⟨59, true, (23751/200000)⟩, ⟨349, true, (165213/500000)⟩, ⟨258, true, (52957/125000)⟩, ⟨248, true, (316697/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [81, 21, 112, 113, 36, 7, 6], ⟨268, true, (18483/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [81, 24, 54, 114, 119, 45, 44], ⟨236, true, (166339/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 22, 56, 114, 31, 98, 96], ⟨368, true, (128051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [79, 98, 107, 1, 43, 53, 90], ⟨569, true, (139789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 99, 108, 2, 43, 31, 34], ⟨689, true, (166429/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [77, 93, 18, 112, 122, 16, 54], ⟨57, true, (361347/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [78, 94, 19, 113, 121, 119, 6], ⟨67, true, (50439/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [78, 29, 111, 112, 114, 99, 23], ⟨467, true, (6223/62500)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (6223/62500)⟩, ⟨67, true, (50439/500000)⟩, ⟨57, true, (361347/1000000)⟩, ⟨689, true, (166429/1000000)⟩, ⟨569, true, (139789/1000000)⟩, ⟨368, true, (128051/1000000)⟩, ⟨236, true, (166339/1000000)⟩, ⟨268, true, (18483/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨467, true, (6223/62500)⟩, ⟨67, true, (50439/500000)⟩, ⟨57, true, (361347/1000000)⟩, ⟨689, true, (166429/1000000)⟩, ⟨569, true, (139789/1000000)⟩, ⟨368, true, (128051/1000000)⟩, ⟨236, true, (166339/1000000)⟩, ⟨268, true, (18483/100000)⟩, ⟨68, true, (9307/62500)⟩, ⟨678, true, (49513/500000)⟩, ⟨469, true, (44027/250000)⟩, ⟨169, true, (96443/1000000)⟩, ⟨59, true, (23751/200000)⟩, ⟨258, true, (52957/125000)⟩, ⟨18, true, (408171/1000000)⟩, ⟨45, true, (195271/500000)⟩, ⟨13, true, (72389/200000)⟩, ⟨168, true, (133019/1000000)⟩, ⟨147, true, (75681/500000)⟩, ⟨47, true, (123569/1000000)⟩, ⟨246, true, (32691/200000)⟩, ⟨567, true, (161381/1000000)⟩, ⟨36, true, (5707/40000)⟩, ⟨369, true, (11217/100000)⟩, ⟨38, true, (14681/125000)⟩, ⟨346, true, (160277/500000)⟩, ⟨259, true, (81383/250000)⟩, ⟨123, true, (3509/10000)⟩, ⟨234, true, (340401/1000000)⟩, ⟨58, true, (706637/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 20, 22, 24, 25, 26, 28, 33, 34, 37, 46, 48, 51, 52, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [39, 3, 72, 7, 86, 14, 81], ⟨16, true, (126441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [39, 63, 68, 70, 28, 79, 77], ⟨127, true, (96071/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 57, 60, 20, 30, 29, 81], ⟨237, true, (9713/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 58, 61, 21, 28, 68, 8], ⟨367, true, (2563/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 59, 60, 35, 88, 20, 28], ⟨37, true, (191531/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [37, 14, 61, 26, 34, 13], ⟨78, true, (33969/250000)⟩⟩, ⟨.polynomial 45, [32, 51], ⟨359, true, (38601/200000)⟩⟩, ⟨.polynomial 46, [8, 16], ⟨58, true, (353377/500000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (353377/500000)⟩, ⟨359, true, (38601/200000)⟩, ⟨78, true, (33969/250000)⟩, ⟨37, true, (191531/1000000)⟩, ⟨367, true, (2563/20000)⟩, ⟨237, true, (9713/62500)⟩, ⟨127, true, (96071/250000)⟩, ⟨16, true, (126441/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [3, 27, 77], ⟨34, true, (4081/10000)⟩⟩, ⟨.polynomial 48, [31, 8, 74], ⟨13, true, (90529/250000)⟩⟩, ⟨.polynomial 49, [29, 4, 68], ⟨48, true, (70489/200000)⟩⟩, ⟨.polynomial 50, [94, 91, 21], ⟨49, true, (90527/250000)⟩⟩, ⟨.polynomial 51, [11, 20, 29], ⟨18, true, (102093/250000)⟩⟩, ⟨.polynomial 52, [10, 90, 82], ⟨234, true, (10669/31250)⟩⟩, ⟨.polynomial 53, [20, 88, 79], ⟨123, true, (352339/1000000)⟩⟩, ⟨.polynomial 54, [21, 87, 38], ⟨239, true, (371509/1000000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (371509/1000000)⟩, ⟨123, true, (352339/1000000)⟩, ⟨234, true, (10669/31250)⟩, ⟨18, true, (102093/250000)⟩, ⟨49, true, (90527/250000)⟩, ⟨48, true, (70489/200000)⟩, ⟨13, true, (90529/250000)⟩, ⟨34, true, (4081/10000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [36, 88, 26], ⟨249, true, (432563/1000000)⟩⟩, ⟨.polynomial 56, [92, 89, 21], ⟨259, true, (325789/1000000)⟩⟩, ⟨.polynomial 57, [25, 90, 21], ⟨289, true, (444259/1000000)⟩⟩, ⟨.polynomial 58, [88, 15, 19], ⟨346, true, (160359/500000)⟩⟩, ⟨.polynomial 59, [20, 78, 29], ⟨468, true, (145797/500000)⟩⟩, ⟨.polynomial 2, [109, 13, 108, 45, 74], ⟨28, true, (899/8000)⟩⟩, ⟨.polynomial 4, [105, 14, 11, 104, 73], ⟨68, true, (148943/1000000)⟩⟩, ⟨.polynomial 6, [9, 91, 8, 94, 60], ⟨235, true, (318469/1000000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (318469/1000000)⟩, ⟨68, true, (148943/1000000)⟩, ⟨28, true, (899/8000)⟩, ⟨468, true, (145797/500000)⟩, ⟨346, true, (160359/500000)⟩, ⟨289, true, (444259/1000000)⟩, ⟨259, true, (325789/1000000)⟩, ⟨249, true, (432563/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [95, 89, 4, 92, 61], ⟨356, true, (44683/200000)⟩⟩, ⟨.polynomial 61, [17, 85, 37, 86, 76], ⟨589, true, (58041/500000)⟩⟩, ⟨.polynomial 12, [16, 83, 107, 94, 75], ⟨139, true, (62831/500000)⟩⟩, ⟨.polynomial 62, [14, 84, 108, 57, 76], ⟨189, true, (113619/1000000)⟩⟩, ⟨.polynomial 14, [6, 94, 20, 107, 68], ⟨38, true, (29371/250000)⟩⟩, ⟨.polynomial 15, [21, 38, 6, 85, 61], ⟨78, true, (1359/10000)⟩⟩, ⟨.polynomial 63, [109, 4, 11, 96, 70], ⟨389, true, (163063/1000000)⟩⟩, ⟨.polynomial 64, [96, 19, 42, 22, 4, 114, 81], ⟨369, true, (112513/1000000)⟩⟩]
def state36 : List Endpoint := [⟨369, true, (112513/1000000)⟩, ⟨389, true, (163063/1000000)⟩, ⟨78, true, (1359/10000)⟩, ⟨38, true, (29371/250000)⟩, ⟨189, true, (113619/1000000)⟩, ⟨139, true, (62831/500000)⟩, ⟨589, true, (58041/500000)⟩, ⟨356, true, (44683/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨369, true, (112513/1000000)⟩, ⟨389, true, (163063/1000000)⟩, ⟨78, true, (1359/10000)⟩, ⟨38, true, (29371/250000)⟩, ⟨189, true, (113619/1000000)⟩, ⟨139, true, (62831/500000)⟩, ⟨356, true, (44683/200000)⟩, ⟨235, true, (318469/1000000)⟩, ⟨68, true, (148943/1000000)⟩, ⟨28, true, (899/8000)⟩, ⟨468, true, (145797/500000)⟩, ⟨346, true, (160359/500000)⟩, ⟨289, true, (444259/1000000)⟩, ⟨259, true, (325789/1000000)⟩, ⟨249, true, (432563/1000000)⟩, ⟨239, true, (371509/1000000)⟩, ⟨123, true, (352339/1000000)⟩, ⟨234, true, (10669/31250)⟩, ⟨49, true, (90527/250000)⟩, ⟨58, true, (353377/500000)⟩, ⟨359, true, (38601/200000)⟩, ⟨237, true, (9713/62500)⟩, ⟨127, true, (96071/250000)⟩, ⟨16, true, (126441/1000000)⟩, ⟨67, true, (50439/500000)⟩, ⟨57, true, (361347/1000000)⟩, ⟨258, true, (52957/125000)⟩, ⟨45, true, (195271/500000)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25, 29, 30, 31, 33, 34, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [17, 23, 68, 83, 16, 81, 41], ⟨36, true, (143039/1000000)⟩⟩, ⟨.polynomial 17, [70, 23, 62, 22, 67, 76, 36], ⟨257, true, (200421/1000000)⟩⟩, ⟨.polynomial 66, [70, 72, 65, 16, 13, 73, 45], ⟨146, true, (158691/1000000)⟩⟩, ⟨.polynomial 18, [69, 73, 66, 16, 9, 74, 46], ⟨156, true, (133249/1000000)⟩⟩, ⟨.polynomial 21, [31, 67, 84, 72, 85, 70, 54], ⟨456, true, (8183/40000)⟩⟩, ⟨.polynomial 67, [85, 37, 29, 71, 30, 68, 55], ⟨567, true, (80723/500000)⟩⟩, ⟨.polynomial 24, [64, 27, 19, 73, 20, 71, 48], ⟨379, true, (32123/250000)⟩⟩, ⟨.polynomial 25, [92, 17, 33, 88, 16, 2, 53], ⟨246, true, (81999/500000)⟩⟩]
def state37 : List Endpoint := [⟨246, true, (81999/500000)⟩, ⟨379, true, (32123/250000)⟩, ⟨567, true, (80723/500000)⟩, ⟨456, true, (8183/40000)⟩, ⟨156, true, (133249/1000000)⟩, ⟨146, true, (158691/1000000)⟩, ⟨257, true, (200421/1000000)⟩, ⟨36, true, (143039/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [93, 64, 27, 83, 17, 68, 46], ⟨47, true, (123589/1000000)⟩⟩, ⟨.polynomial 71, [75, 84, 83, 76, 25, 69, 54], ⟨147, true, (7577/50000)⟩⟩, ⟨.polynomial 68, [30, 85, 23, 77, 25, 70, 55], ⟨479, true, (109959/1000000)⟩⟩, ⟨.polynomial 27, [75, 34, 30, 74, 14, 7, 62], ⟨168, true, (66549/500000)⟩⟩, ⟨.polynomial 72, [19, 65, 86, 74, 28, 66, 43], ⟨278, true, (6551/50000)⟩⟩, ⟨.polynomial 31, [12, 36, 76], ⟨13, true, (4531/12500)⟩⟩, ⟨.polynomial 32, [95, 94, 9], ⟨45, true, (15623/40000)⟩⟩, ⟨.polynomial 33, [6, 17, 71], ⟨48, true, (352489/1000000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (352489/1000000)⟩, ⟨45, true, (15623/40000)⟩, ⟨13, true, (4531/12500)⟩, ⟨278, true, (6551/50000)⟩, ⟨168, true, (66549/500000)⟩, ⟨479, true, (109959/1000000)⟩, ⟨147, true, (7577/50000)⟩, ⟨47, true, (123589/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [62, 18, 70], ⟨57, false, (129519/200000)⟩⟩, ⟨.polynomial 34, [40, 25, 5], ⟨18, true, (204241/500000)⟩⟩, ⟨.polynomial 38, [93, 5, 74], ⟨248, true, (15851/50000)⟩⟩, ⟨.polynomial 40, [17, 6, 73], ⟨258, true, (424441/1000000)⟩⟩, ⟨.polynomial 41, [87, 13, 9], ⟨349, true, (331451/1000000)⟩⟩, ⟨.polynomial 42, [34, 73], ⟨59, true, (118849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 28, 102, 21, 101, 27, 77], ⟨169, true, (19293/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [73, 86, 46, 22, 41, 2, 80], ⟨469, true, (88301/500000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (88301/500000)⟩, ⟨169, true, (19293/200000)⟩, ⟨59, true, (118849/1000000)⟩, ⟨349, true, (331451/1000000)⟩, ⟨258, true, (424441/1000000)⟩, ⟨248, true, (15851/50000)⟩, ⟨18, true, (204241/500000)⟩, ⟨57, false, (129519/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 87, 47, 23, 26, 86, 77], ⟨678, true, (19809/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [74, 20, 105, 106, 9, 44], ⟨68, true, (148949/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [75, 21, 106, 107, 35, 7, 6], ⟨268, true, (92517/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [75, 24, 50, 108, 113, 44, 43], ⟨236, true, (83371/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 22, 52, 108, 31, 92, 90], ⟨368, true, (128077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 92, 101, 1, 42, 49, 84], ⟨569, true, (69947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [74, 93, 102, 2, 42, 31, 34], ⟨689, true, (167177/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [71, 87, 18, 106, 116, 16, 50], ⟨57, true, (14457/40000)⟩⟩]
def state40 : List Endpoint := [⟨57, true, (14457/40000)⟩, ⟨689, true, (167177/1000000)⟩, ⟨569, true, (69947/500000)⟩, ⟨368, true, (128077/1000000)⟩, ⟨236, true, (83371/500000)⟩, ⟨268, true, (92517/500000)⟩, ⟨68, true, (148949/1000000)⟩, ⟨678, true, (19809/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [72, 88, 19, 107, 115, 113, 6], ⟨67, true, (100883/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [72, 29, 105, 106, 108, 93, 23], ⟨467, true, (24897/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [71, 3, 104, 7, 118, 16, 113], ⟨16, true, (63237/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [71, 95, 100, 102, 51, 111, 109], ⟨127, true, (384569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [70, 89, 92, 26, 53, 52, 113], ⟨237, true, (15571/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [71, 90, 93, 27, 48, 100, 8], ⟨367, true, (16023/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [71, 91, 92, 67, 120, 24, 41], ⟨37, true, (191619/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [69, 14, 93, 33, 58, 13], ⟨78, true, (135923/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (135923/1000000)⟩, ⟨37, true, (191619/1000000)⟩, ⟨367, true, (16023/125000)⟩, ⟨237, true, (15571/100000)⟩, ⟨127, true, (384569/1000000)⟩, ⟨16, true, (63237/500000)⟩, ⟨467, true, (24897/250000)⟩, ⟨67, true, (100883/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (135923/1000000)⟩, ⟨37, true, (191619/1000000)⟩, ⟨367, true, (16023/125000)⟩, ⟨237, true, (15571/100000)⟩, ⟨127, true, (384569/1000000)⟩, ⟨16, true, (63237/500000)⟩, ⟨467, true, (24897/250000)⟩, ⟨67, true, (100883/1000000)⟩, ⟨57, true, (14457/40000)⟩, ⟨689, true, (167177/1000000)⟩, ⟨569, true, (69947/500000)⟩, ⟨236, true, (83371/500000)⟩, ⟨268, true, (92517/500000)⟩, ⟨68, true, (148949/1000000)⟩, ⟨678, true, (19809/200000)⟩, ⟨469, true, (88301/500000)⟩, ⟨169, true, (19293/200000)⟩, ⟨59, true, (118849/1000000)⟩, ⟨258, true, (424441/1000000)⟩, ⟨45, true, (15623/40000)⟩, ⟨168, true, (66549/500000)⟩, ⟨47, true, (123589/1000000)⟩, ⟨246, true, (81999/500000)⟩, ⟨36, true, (143039/1000000)⟩, ⟨369, true, (112513/1000000)⟩, ⟨38, true, (29371/250000)⟩, ⟨259, true, (325789/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 25, 28, 31, 32, 39, 40, 43, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [26, 42], ⟨359, true, (193157/1000000)⟩⟩, ⟨.polynomial 46, [8, 15], ⟨58, true, (353389/500000)⟩⟩, ⟨.polynomial 47, [3, 23, 68], ⟨34, true, (25513/62500)⟩⟩, ⟨.polynomial 48, [26, 8, 65], ⟨13, true, (362513/1000000)⟩⟩, ⟨.polynomial 49, [25, 4, 59], ⟨48, true, (5508/15625)⟩⟩, ⟨.polynomial 50, [85, 82, 20], ⟨49, true, (181301/500000)⟩⟩, ⟨.polynomial 51, [11, 19, 26], ⟨18, true, (408521/1000000)⟩⟩, ⟨.polynomial 52, [10, 81, 73], ⟨234, true, (34171/100000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (34171/100000)⟩, ⟨18, true, (408521/1000000)⟩, ⟨49, true, (181301/500000)⟩, ⟨48, true, (5508/15625)⟩, ⟨13, true, (362513/1000000)⟩, ⟨34, true, (25513/62500)⟩, ⟨58, true, (353389/500000)⟩, ⟨359, true, (193157/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [19, 79, 70], ⟨123, true, (176371/500000)⟩⟩, ⟨.polynomial 54, [20, 78, 33], ⟨239, true, (74451/200000)⟩⟩, ⟨.polynomial 55, [32, 79, 25], ⟨249, true, (271/625)⟩⟩, ⟨.polynomial 56, [83, 80, 21], ⟨259, true, (162947/500000)⟩⟩, ⟨.polynomial 57, [24, 81, 21], ⟨289, true, (445211/1000000)⟩⟩, ⟨.polynomial 58, [79, 15, 19], ⟨346, true, (80193/250000)⟩⟩, ⟨.polynomial 59, [20, 69, 28], ⟨468, true, (291633/1000000)⟩⟩, ⟨.polynomial 2, [100, 13, 99, 40, 65], ⟨28, true, (112389/1000000)⟩⟩]
def state43 : List Endpoint := [⟨28, true, (112389/1000000)⟩, ⟨468, true, (291633/1000000)⟩, ⟨346, true, (80193/250000)⟩, ⟨289, true, (445211/1000000)⟩, ⟨259, true, (162947/500000)⟩, ⟨249, true, (271/625)⟩, ⟨239, true, (74451/200000)⟩, ⟨123, true, (176371/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 4, [96, 14, 11, 95, 64], ⟨68, true, (37239/250000)⟩⟩, ⟨.polynomial 6, [9, 82, 8, 85, 51], ⟨235, true, (15939/50000)⟩⟩, ⟨.polynomial 60, [86, 80, 4, 83, 52], ⟨356, true, (223447/1000000)⟩⟩, ⟨.polynomial 61, [17, 76, 36, 77, 67], ⟨589, true, (116099/1000000)⟩⟩, ⟨.polynomial 12, [16, 74, 98, 85, 66], ⟨139, true, (62859/500000)⟩⟩, ⟨.polynomial 62, [14, 75, 99, 48, 67], ⟨189, true, (2841/25000)⟩⟩, ⟨.polynomial 14, [6, 85, 20, 98, 59], ⟨38, true, (117491/1000000)⟩⟩, ⟨.polynomial 15, [21, 37, 6, 76, 52], ⟨78, true, (135927/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (135927/1000000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨189, true, (2841/25000)⟩, ⟨139, true, (62859/500000)⟩, ⟨589, true, (116099/1000000)⟩, ⟨356, true, (223447/1000000)⟩, ⟨235, true, (15939/50000)⟩, ⟨68, true, (37239/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [100, 4, 11, 87, 61], ⟨389, true, (81693/500000)⟩⟩, ⟨.polynomial 64, [87, 19, 41, 22, 4, 105, 72], ⟨369, true, (56303/500000)⟩⟩, ⟨.polynomial 65, [18, 31, 93, 108, 17, 106, 66], ⟨36, true, (71569/500000)⟩⟩, ⟨.polynomial 17, [95, 31, 87, 30, 92, 101, 61], ⟨257, true, (40111/200000)⟩⟩, ⟨.polynomial 66, [95, 97, 90, 17, 14, 98, 70], ⟨146, true, (79413/500000)⟩⟩, ⟨.polynomial 18, [94, 98, 91, 17, 10, 99, 71], ⟨156, true, (66633/500000)⟩⟩, ⟨.polynomial 21, [49, 92, 109, 97, 110, 95, 79], ⟨456, true, (10229/50000)⟩⟩, ⟨.polynomial 67, [110, 62, 38, 96, 39, 93, 80], ⟨567, true, (161461/1000000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (161461/1000000)⟩, ⟨456, true, (10229/50000)⟩, ⟨156, true, (66633/500000)⟩, ⟨146, true, (79413/500000)⟩, ⟨257, true, (40111/200000)⟩, ⟨36, true, (71569/500000)⟩, ⟨369, true, (56303/500000)⟩, ⟨389, true, (81693/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 24, [89, 35, 20, 98, 21, 96, 73], ⟨379, true, (25739/200000)⟩⟩, ⟨.polynomial 25, [117, 18, 51, 113, 17, 2, 78], ⟨246, true, (82049/500000)⟩⟩, ⟨.polynomial 26, [118, 89, 32, 108, 18, 93, 71], ⟨47, true, (61797/500000)⟩⟩, ⟨.polynomial 71, [100, 109, 108, 101, 26, 94, 79], ⟨147, true, (151589/1000000)⟩⟩, ⟨.polynomial 68, [35, 110, 24, 102, 26, 95, 80], ⟨479, true, (110083/1000000)⟩⟩, ⟨.polynomial 27, [100, 42, 35, 99, 14, 7, 87], ⟨168, true, (66557/500000)⟩⟩, ⟨.polynomial 72, [20, 90, 111, 99, 29, 91, 68], ⟨278, true, (131113/1000000)⟩⟩, ⟨.polynomial 31, [12, 44, 101], ⟨13, true, (90653/250000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (90653/250000)⟩, ⟨278, true, (131113/1000000)⟩, ⟨168, true, (66557/500000)⟩, ⟨479, true, (110083/1000000)⟩, ⟨147, true, (151589/1000000)⟩, ⟨47, true, (61797/500000)⟩, ⟨246, true, (82049/500000)⟩, ⟨379, true, (25739/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨13, true, (90653/250000)⟩, ⟨278, true, (131113/1000000)⟩, ⟨168, true, (66557/500000)⟩, ⟨479, true, (110083/1000000)⟩, ⟨147, true, (151589/1000000)⟩, ⟨47, true, (61797/500000)⟩, ⟨246, true, (82049/500000)⟩, ⟨379, true, (25739/200000)⟩, ⟨567, true, (161461/1000000)⟩, ⟨456, true, (10229/50000)⟩, ⟨156, true, (66633/500000)⟩, ⟨146, true, (79413/500000)⟩, ⟨257, true, (40111/200000)⟩, ⟨36, true, (71569/500000)⟩, ⟨369, true, (56303/500000)⟩, ⟨389, true, (81693/500000)⟩, ⟨78, true, (135927/1000000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨189, true, (2841/25000)⟩, ⟨139, true, (62859/500000)⟩, ⟨356, true, (223447/1000000)⟩, ⟨68, true, (37239/250000)⟩, ⟨28, true, (112389/1000000)⟩, ⟨346, true, (80193/250000)⟩, ⟨289, true, (445211/1000000)⟩, ⟨259, true, (162947/500000)⟩, ⟨123, true, (176371/500000)⟩, ⟨234, true, (34171/100000)⟩, ⟨49, true, (181301/500000)⟩, ⟨58, true, (353389/500000)⟩, ⟨359, true, (193157/1000000)⟩, ⟨16, true, (63237/500000)⟩, ⟨67, true, (100883/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨157, true, (26493/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨158, false, (51938619837/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 31, 32, 34, 38, 39, 45, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [86, 85, 9], ⟨45, true, (19529/50000)⟩⟩, ⟨.polynomial 33, [6, 17, 62], ⟨48, true, (352521/1000000)⟩⟩, ⟨.polynomial 69, [53, 18, 61], ⟨57, false, (40473/62500)⟩⟩, ⟨.polynomial 34, [34, 24, 5], ⟨18, true, (12767/31250)⟩⟩, ⟨.polynomial 38, [84, 5, 65], ⟨248, true, (317113/1000000)⟩⟩, ⟨.polynomial 40, [17, 6, 64], ⟨258, true, (106167/250000)⟩⟩, ⟨.polynomial 41, [78, 13, 9], ⟨349, true, (165889/500000)⟩⟩, ⟨.polynomial 42, [32, 64], ⟨59, true, (118887/1000000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (118887/1000000)⟩, ⟨349, true, (165889/500000)⟩, ⟨258, true, (106167/250000)⟩, ⟨248, true, (317113/1000000)⟩, ⟨18, true, (12767/31250)⟩, ⟨57, false, (40473/62500)⟩, ⟨48, true, (352521/1000000)⟩, ⟨45, true, (19529/50000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 28, 93, 21, 92, 27, 68], ⟨169, true, (96471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 77, 40, 22, 37, 2, 71], ⟨469, true, (176747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 78, 41, 23, 26, 77, 68], ⟨678, true, (12381/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 20, 96, 97, 9, 40], ⟨68, true, (148957/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [66, 21, 97, 98, 34, 7, 6], ⟨268, true, (185089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [66, 24, 44, 99, 104, 40, 39], ⟨236, true, (83427/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 22, 46, 99, 31, 83, 81], ⟨368, true, (64041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 92, 1, 40, 45, 75], ⟨569, true, (13993/100000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (13993/100000)⟩, ⟨368, true, (64041/500000)⟩, ⟨236, true, (83427/500000)⟩, ⟨268, true, (185089/1000000)⟩, ⟨68, true, (148957/1000000)⟩, ⟨678, true, (12381/125000)⟩, ⟨469, true, (176747/1000000)⟩, ⟨169, true, (96471/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 84, 93, 2, 40, 31, 34], ⟨689, true, (167371/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [62, 78, 18, 97, 107, 16, 46], ⟨57, true, (72289/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [63, 79, 19, 98, 106, 104, 6], ⟨67, true, (25221/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [63, 29, 96, 97, 99, 84, 23], ⟨467, true, (99593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 3, 95, 7, 109, 16, 104], ⟨16, true, (1581/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [62, 86, 91, 93, 47, 102, 100], ⟨127, true, (384649/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [61, 80, 83, 26, 49, 48, 104], ⟨237, true, (155797/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [62, 81, 84, 27, 46, 91, 8], ⟨367, true, (64097/500000)⟩⟩]
def state49 : List Endpoint := [⟨367, true, (64097/500000)⟩, ⟨237, true, (155797/1000000)⟩, ⟨127, true, (384649/1000000)⟩, ⟨16, true, (1581/12500)⟩, ⟨467, true, (99593/1000000)⟩, ⟨67, true, (25221/250000)⟩, ⟨57, true, (72289/200000)⟩, ⟨689, true, (167371/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [62, 82, 83, 58, 111, 24, 41], ⟨37, true, (191639/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [60, 14, 84, 33, 54, 13], ⟨78, true, (135931/1000000)⟩⟩, ⟨.polynomial 45, [51, 74], ⟨359, true, (193219/1000000)⟩⟩, ⟨.polynomial 46, [8, 16], ⟨58, true, (353391/500000)⟩⟩, ⟨.polynomial 47, [3, 33, 100], ⟨34, true, (408233/1000000)⟩⟩, ⟨.polynomial 48, [42, 8, 97], ⟨13, true, (181309/500000)⟩⟩, ⟨.polynomial 49, [35, 4, 91], ⟨48, true, (14101/40000)⟩⟩, ⟨.polynomial 50, [117, 114, 21], ⟨49, true, (362747/1000000)⟩⟩]
def state50 : List Endpoint := [⟨49, true, (362747/1000000)⟩, ⟨48, true, (14101/40000)⟩, ⟨13, true, (181309/500000)⟩, ⟨34, true, (408233/1000000)⟩, ⟨58, true, (353391/500000)⟩, ⟨359, true, (193219/1000000)⟩, ⟨78, true, (135931/1000000)⟩, ⟨37, true, (191639/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨49, true, (362747/1000000)⟩, ⟨48, true, (14101/40000)⟩, ⟨13, true, (181309/500000)⟩, ⟨34, true, (408233/1000000)⟩, ⟨58, true, (353391/500000)⟩, ⟨359, true, (193219/1000000)⟩, ⟨367, true, (64097/500000)⟩, ⟨237, true, (155797/1000000)⟩, ⟨127, true, (384649/1000000)⟩, ⟨16, true, (1581/12500)⟩, ⟨467, true, (99593/1000000)⟩, ⟨67, true, (25221/250000)⟩, ⟨57, true, (72289/200000)⟩, ⟨689, true, (167371/1000000)⟩, ⟨569, true, (13993/100000)⟩, ⟨236, true, (83427/500000)⟩, ⟨268, true, (185089/1000000)⟩, ⟨68, true, (148957/1000000)⟩, ⟨678, true, (12381/125000)⟩, ⟨469, true, (176747/1000000)⟩, ⟨169, true, (96471/1000000)⟩, ⟨59, true, (118887/1000000)⟩, ⟨258, true, (106167/250000)⟩, ⟨45, true, (19529/50000)⟩, ⟨168, true, (66557/500000)⟩, ⟨47, true, (61797/500000)⟩, ⟨246, true, (82049/500000)⟩, ⟨369, true, (56303/500000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨158, true, (49743/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (81550450748319/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 31, 34, 37, 38, 46, 49, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [9, 17, 24], ⟨18, true, (408551/1000000)⟩⟩, ⟨.polynomial 52, [8, 75, 67], ⟨234, true, (341797/1000000)⟩⟩, ⟨.polynomial 53, [17, 73, 64], ⟨123, true, (176427/500000)⟩⟩, ⟨.polynomial 54, [18, 72, 30], ⟨239, true, (18623/50000)⟩⟩, ⟨.polynomial 55, [30, 73, 23], ⟨249, true, (86769/200000)⟩⟩, ⟨.polynomial 56, [77, 74, 19], ⟨259, true, (32593/100000)⟩⟩, ⟨.polynomial 57, [22, 75, 19], ⟨289, true, (22273/50000)⟩⟩, ⟨.polynomial 58, [73, 13, 17], ⟨346, true, (320787/1000000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (320787/1000000)⟩, ⟨289, true, (22273/50000)⟩, ⟨259, true, (32593/100000)⟩, ⟨249, true, (86769/200000)⟩, ⟨239, true, (18623/50000)⟩, ⟨123, true, (176427/500000)⟩, ⟨234, true, (341797/1000000)⟩, ⟨18, true, (408551/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [18, 63, 26], ⟨468, true, (291641/1000000)⟩⟩, ⟨.polynomial 2, [93, 13, 92, 37, 59], ⟨28, true, (112391/1000000)⟩⟩, ⟨.polynomial 4, [90, 14, 11, 89, 58], ⟨68, true, (74479/500000)⟩⟩, ⟨.polynomial 6, [9, 76, 8, 79, 45], ⟨235, true, (79717/250000)⟩⟩, ⟨.polynomial 60, [80, 74, 4, 77, 46], ⟨356, true, (6983/31250)⟩⟩, ⟨.polynomial 61, [17, 70, 34, 71, 61], ⟨589, true, (14513/125000)⟩⟩, ⟨.polynomial 12, [16, 68, 92, 79, 60], ⟨139, true, (125733/1000000)⟩⟩, ⟨.polynomial 62, [14, 69, 93, 44, 61], ⟨189, true, (28411/250000)⟩⟩]
def state52 : List Endpoint := [⟨189, true, (28411/250000)⟩, ⟨139, true, (125733/1000000)⟩, ⟨589, true, (14513/125000)⟩, ⟨356, true, (6983/31250)⟩, ⟨235, true, (79717/250000)⟩, ⟨68, true, (74479/500000)⟩, ⟨28, true, (112391/1000000)⟩, ⟨468, true, (291641/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 14, [6, 79, 20, 92, 53], ⟨38, true, (29373/250000)⟩⟩, ⟨.polynomial 15, [21, 35, 6, 70, 47], ⟨78, true, (33983/250000)⟩⟩, ⟨.polynomial 63, [94, 4, 11, 81, 55], ⟨389, true, (16347/100000)⟩⟩, ⟨.polynomial 64, [81, 19, 39, 22, 4, 99, 66], ⟨369, true, (14079/125000)⟩⟩, ⟨.polynomial 65, [18, 29, 87, 101, 17, 100, 60], ⟨36, true, (28633/200000)⟩⟩, ⟨.polynomial 17, [89, 29, 81, 28, 86, 95, 55], ⟨257, true, (12537/62500)⟩⟩, ⟨.polynomial 66, [89, 91, 84, 17, 14, 92, 64], ⟨146, true, (79429/500000)⟩⟩, ⟨.polynomial 18, [88, 92, 85, 17, 10, 93, 65], ⟨156, true, (16659/125000)⟩⟩]
def state53 : List Endpoint := [⟨156, true, (16659/125000)⟩, ⟨146, true, (79429/500000)⟩, ⟨257, true, (12537/62500)⟩, ⟨36, true, (28633/200000)⟩, ⟨369, true, (14079/125000)⟩, ⟨389, true, (16347/100000)⟩, ⟨78, true, (33983/250000)⟩, ⟨38, true, (29373/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 21, [47, 86, 103, 91, 104, 89, 73], ⟨456, true, (204581/1000000)⟩⟩, ⟨.polynomial 67, [104, 57, 36, 90, 37, 87, 74], ⟨567, true, (32293/200000)⟩⟩, ⟨.polynomial 24, [83, 33, 20, 92, 21, 90, 67], ⟨379, true, (128747/1000000)⟩⟩, ⟨.polynomial 25, [110, 18, 49, 107, 17, 2, 72], ⟨246, true, (1313/8000)⟩⟩, ⟨.polynomial 71, [93, 102, 101, 94, 25, 87, 72], ⟨147, true, (151603/1000000)⟩⟩, ⟨.polynomial 68, [34, 103, 23, 95, 25, 88, 73], ⟨479, true, (2753/25000)⟩⟩, ⟨.polynomial 27, [93, 39, 34, 92, 13, 6, 80], ⟨168, true, (133117/1000000)⟩⟩, ⟨.polynomial 72, [19, 83, 104, 92, 28, 84, 62], ⟨278, true, (65569/500000)⟩⟩]
def state54 : List Endpoint := [⟨278, true, (65569/500000)⟩, ⟨168, true, (133117/1000000)⟩, ⟨479, true, (2753/25000)⟩, ⟨147, true, (151603/1000000)⟩, ⟨246, true, (1313/8000)⟩, ⟨379, true, (128747/1000000)⟩, ⟨567, true, (32293/200000)⟩, ⟨456, true, (204581/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 32, [112, 111, 7], ⟨45, true, (390581/1000000)⟩⟩, ⟨.polynomial 33, [58, 15, 88], ⟨48, true, (176263/500000)⟩⟩, ⟨.polynomial 69, [79, 16, 87], ⟨57, false, (647563/1000000)⟩⟩, ⟨.polynomial 34, [44, 24, 4], ⟨18, true, (81711/200000)⟩⟩, ⟨.polynomial 38, [110, 4, 91], ⟨248, true, (158569/500000)⟩⟩, ⟨.polynomial 40, [15, 5, 90], ⟨258, true, (42473/100000)⟩⟩, ⟨.polynomial 41, [104, 11, 8], ⟨349, true, (331867/1000000)⟩⟩, ⟨.polynomial 42, [33, 90], ⟨59, true, (1189/10000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (1189/10000)⟩, ⟨349, true, (331867/1000000)⟩, ⟨258, true, (42473/100000)⟩, ⟨248, true, (158569/500000)⟩, ⟨18, true, (81711/200000)⟩, ⟨57, false, (647563/1000000)⟩, ⟨48, true, (176263/500000)⟩, ⟨45, true, (390581/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨59, true, (1189/10000)⟩, ⟨349, true, (331867/1000000)⟩, ⟨258, true, (42473/100000)⟩, ⟨248, true, (158569/500000)⟩, ⟨18, true, (81711/200000)⟩, ⟨57, false, (647563/1000000)⟩, ⟨48, true, (176263/500000)⟩, ⟨45, true, (390581/1000000)⟩, ⟨278, true, (65569/500000)⟩, ⟨168, true, (133117/1000000)⟩, ⟨147, true, (151603/1000000)⟩, ⟨246, true, (1313/8000)⟩, ⟨567, true, (32293/200000)⟩, ⟨456, true, (204581/1000000)⟩, ⟨156, true, (16659/125000)⟩, ⟨146, true, (79429/500000)⟩, ⟨36, true, (28633/200000)⟩, ⟨369, true, (14079/125000)⟩, ⟨389, true, (16347/100000)⟩, ⟨78, true, (33983/250000)⟩, ⟨38, true, (29373/250000)⟩, ⟨189, true, (28411/250000)⟩, ⟨28, true, (112391/1000000)⟩, ⟨346, true, (320787/1000000)⟩, ⟨289, true, (22273/50000)⟩, ⟨259, true, (32593/100000)⟩, ⟨123, true, (176427/500000)⟩, ⟨234, true, (341797/1000000)⟩, ⟨49, true, (362747/1000000)⟩, ⟨58, true, (353391/500000)⟩, ⟨359, true, (193219/1000000)⟩, ⟨16, true, (1581/12500)⟩, ⟨67, true, (25221/250000)⟩, ⟨158, true, (49743/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2101204857/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 30, 32, 33, 34, 37, 38, 40, 44, 45, 49, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 65, 31, 16, 28, 1, 59], ⟨469, true, (88393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 66, 32, 17, 20, 65, 56], ⟨678, true, (99049/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 15, 84, 85, 8, 31], ⟨68, true, (148959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [55, 16, 85, 86, 25, 6, 5], ⟨268, true, (185103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [55, 19, 35, 87, 91, 31, 30], ⟨236, true, (41721/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [10, 17, 37, 87, 25, 71, 69], ⟨368, true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [53, 71, 80, 1, 31, 36, 63], ⟨569, true, (17493/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 72, 81, 2, 31, 25, 28], ⟨689, true, (167421/1000000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (167421/1000000)⟩, ⟨569, true, (17493/125000)⟩, ⟨368, true, (128083/1000000)⟩, ⟨236, true, (41721/250000)⟩, ⟨268, true, (185103/1000000)⟩, ⟨68, true, (148959/1000000)⟩, ⟨678, true, (99049/1000000)⟩, ⟨469, true, (88393/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [51, 66, 16, 85, 94, 15, 37], ⟨57, true, (7229/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [52, 67, 17, 86, 93, 92, 6], ⟨67, true, (20177/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [52, 24, 84, 85, 87, 72, 20], ⟨467, true, (19919/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 3, 83, 7, 96, 15, 92], ⟨16, true, (126481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 74, 79, 81, 38, 90, 88], ⟨127, true, (384671/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 68, 71, 23, 40, 39, 92], ⟨237, true, (77911/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [51, 69, 72, 24, 37, 79, 8], ⟨367, true, (32049/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [49, 13, 71, 27, 44, 12], ⟨78, true, (135933/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (135933/1000000)⟩, ⟨367, true, (32049/250000)⟩, ⟨237, true, (77911/500000)⟩, ⟨127, true, (384671/1000000)⟩, ⟨16, true, (126481/1000000)⟩, ⟨467, true, (19919/200000)⟩, ⟨67, true, (20177/200000)⟩, ⟨57, true, (7229/20000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [41, 62], ⟨359, true, (193241/1000000)⟩⟩, ⟨.polynomial 46, [7, 15], ⟨58, true, (22087/31250)⟩⟩, ⟨.polynomial 50, [101, 98, 17], ⟨49, true, (181393/500000)⟩⟩, ⟨.polynomial 73, [68, 3, 75], ⟨57, false, (323781/500000)⟩⟩, ⟨.polynomial 51, [8, 17, 29], ⟨18, true, (408557/1000000)⟩⟩, ⟨.polynomial 52, [7, 98, 90], ⟨234, true, (170911/500000)⟩⟩, ⟨.polynomial 53, [17, 96, 87], ⟨123, true, (88221/250000)⟩⟩, ⟨.polynomial 54, [18, 95, 40], ⟨239, true, (93129/250000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (93129/250000)⟩, ⟨123, true, (88221/250000)⟩, ⟨234, true, (170911/500000)⟩, ⟨18, true, (408557/1000000)⟩, ⟨57, false, (323781/500000)⟩, ⟨49, true, (181393/500000)⟩, ⟨58, true, (22087/31250)⟩, ⟨359, true, (193241/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨239, true, (93129/250000)⟩, ⟨123, true, (88221/250000)⟩, ⟨234, true, (170911/500000)⟩, ⟨18, true, (408557/1000000)⟩, ⟨57, false, (323781/500000)⟩, ⟨49, true, (181393/500000)⟩, ⟨58, true, (22087/31250)⟩, ⟨359, true, (193241/1000000)⟩, ⟨78, true, (135933/1000000)⟩, ⟨367, true, (32049/250000)⟩, ⟨237, true, (77911/500000)⟩, ⟨127, true, (384671/1000000)⟩, ⟨16, true, (126481/1000000)⟩, ⟨467, true, (19919/200000)⟩, ⟨67, true, (20177/200000)⟩, ⟨57, true, (7229/20000)⟩, ⟨689, true, (167421/1000000)⟩, ⟨569, true, (17493/125000)⟩, ⟨268, true, (185103/1000000)⟩, ⟨68, true, (148959/1000000)⟩, ⟨678, true, (99049/1000000)⟩, ⟨469, true, (88393/500000)⟩, ⟨59, true, (1189/10000)⟩, ⟨258, true, (42473/100000)⟩, ⟨246, true, (1313/8000)⟩, ⟨456, true, (204581/1000000)⟩, ⟨38, true, (29373/250000)⟩, ⟨158, true, (49743/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (209847/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86584078719883/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 35, 37, 44, 57, 59, 60, 61, 62, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [24, 62, 21], ⟨249, true, (433911/1000000)⟩⟩, ⟨.polynomial 56, [66, 63, 18], ⟨259, true, (40743/125000)⟩⟩, ⟨.polynomial 57, [20, 64, 18], ⟨289, true, (111381/250000)⟩⟩, ⟨.polynomial 58, [62, 12, 16], ⟨346, true, (320791/1000000)⟩⟩, ⟨.polynomial 59, [17, 52, 24], ⟨468, true, (72911/250000)⟩⟩, ⟨.polynomial 2, [80, 11, 79, 31, 49], ⟨28, true, (14049/125000)⟩⟩, ⟨.polynomial 6, [8, 64, 7, 67, 37], ⟨235, true, (318893/1000000)⟩⟩, ⟨.polynomial 60, [68, 62, 3, 65, 38], ⟨356, true, (223459/1000000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (223459/1000000)⟩, ⟨235, true, (318893/1000000)⟩, ⟨28, true, (14049/125000)⟩, ⟨468, true, (72911/250000)⟩, ⟨346, true, (320791/1000000)⟩, ⟨289, true, (111381/250000)⟩, ⟨259, true, (40743/125000)⟩, ⟨249, true, (433911/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [14, 58, 30, 59, 50], ⟨589, true, (116107/1000000)⟩⟩, ⟨.polynomial 62, [12, 56, 78, 36, 49], ⟨189, true, (22729/200000)⟩⟩, ⟨.polynomial 14, [4, 66, 16, 78, 43], ⟨38, true, (117493/1000000)⟩⟩, ⟨.polynomial 63, [79, 2, 8, 67, 44], ⟨389, true, (40873/250000)⟩⟩, ⟨.polynomial 65, [14, 24, 72, 84, 13, 83, 46], ⟨36, true, (35793/250000)⟩⟩, ⟨.polynomial 17, [74, 24, 66, 23, 71, 80, 44], ⟨257, true, (200603/1000000)⟩⟩, ⟨.polynomial 66, [74, 76, 69, 13, 10, 77, 50], ⟨146, true, (158867/1000000)⟩⟩, ⟨.polynomial 18, [73, 77, 70, 13, 7, 78, 51], ⟨156, true, (66637/500000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (66637/500000)⟩, ⟨146, true, (158867/1000000)⟩, ⟨257, true, (200603/1000000)⟩, ⟨36, true, (35793/250000)⟩, ⟨389, true, (40873/250000)⟩, ⟨38, true, (117493/1000000)⟩, ⟨189, true, (22729/200000)⟩, ⟨589, true, (116107/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 67, [86, 45, 30, 74, 31, 71, 59], ⟨567, true, (80733/500000)⟩⟩, ⟨.polynomial 24, [67, 27, 15, 76, 16, 74, 52], ⟨379, true, (128761/1000000)⟩⟩, ⟨.polynomial 25, [92, 13, 41, 89, 12, 43, 57], ⟨246, true, (164133/1000000)⟩⟩, ⟨.polynomial 71, [77, 86, 85, 78, 20, 71, 57], ⟨147, true, (151607/1000000)⟩⟩, ⟨.polynomial 68, [27, 87, 18, 79, 20, 72, 58], ⟨479, true, (27533/250000)⟩⟩, ⟨.polynomial 27, [77, 33, 27, 76, 10, 5, 65], ⟨168, true, (66559/500000)⟩⟩, ⟨.polynomial 72, [15, 67, 88, 76, 23, 68, 50], ⟨278, true, (26229/200000)⟩⟩, ⟨.polynomial 34, [35, 42, 1], ⟨18, true, (204279/500000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (204279/500000)⟩, ⟨278, true, (26229/200000)⟩, ⟨168, true, (66559/500000)⟩, ⟨479, true, (27533/250000)⟩, ⟨147, true, (151607/1000000)⟩, ⟨246, true, (164133/1000000)⟩, ⟨379, true, (128761/1000000)⟩, ⟨567, true, (80733/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨18, true, (204279/500000)⟩, ⟨278, true, (26229/200000)⟩, ⟨479, true, (27533/250000)⟩, ⟨147, true, (151607/1000000)⟩, ⟨246, true, (164133/1000000)⟩, ⟨379, true, (128761/1000000)⟩, ⟨567, true, (80733/500000)⟩, ⟨146, true, (158867/1000000)⟩, ⟨257, true, (200603/1000000)⟩, ⟨36, true, (35793/250000)⟩, ⟨389, true, (40873/250000)⟩, ⟨38, true, (117493/1000000)⟩, ⟨189, true, (22729/200000)⟩, ⟨28, true, (14049/125000)⟩, ⟨346, true, (320791/1000000)⟩, ⟨289, true, (111381/250000)⟩, ⟨259, true, (40743/125000)⟩, ⟨123, true, (88221/250000)⟩, ⟨234, true, (170911/500000)⟩, ⟨57, false, (323781/500000)⟩, ⟨49, true, (181393/500000)⟩, ⟨58, true, (22087/31250)⟩, ⟨359, true, (193241/1000000)⟩, ⟨78, true, (135933/1000000)⟩, ⟨16, true, (126481/1000000)⟩, ⟨467, true, (19919/200000)⟩, ⟨67, true, (20177/200000)⟩, ⟨456, true, (204581/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 20, 21, 22, 25, 26, 28, 29, 30, 31, 32, 36, 37, 38, 49, 54, 56, 60, 61, 65, 66, 67, 69, 70, 71, 72, 73, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 99] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 38, [50, 1, 38], ⟨248, true, (63429/200000)⟩⟩, ⟨.polynomial 40, [9, 2, 37], ⟨258, true, (106187/250000)⟩⟩, ⟨.polynomial 41, [46, 7, 4], ⟨349, true, (331893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [37, 44, 27, 12, 23, 0, 42], ⟨469, true, (176797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [37, 31, 57, 58, 17, 3, 2], ⟨268, true, (185107/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [37, 12, 29, 59, 61, 23, 22], ⟨236, true, (41723/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [25, 12, 32, 59, 17, 48, 46], ⟨368, true, (32021/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [38, 48, 55, 1, 23, 29, 44], ⟨569, true, (139949/1000000)⟩⟩]
def state62 : List Endpoint := [⟨569, true, (139949/1000000)⟩, ⟨368, true, (32021/250000)⟩, ⟨236, true, (41723/250000)⟩, ⟨268, true, (185107/1000000)⟩, ⟨469, true, (176797/1000000)⟩, ⟨349, true, (331893/1000000)⟩, ⟨258, true, (106187/250000)⟩, ⟨248, true, (63429/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [39, 49, 56, 2, 23, 18, 20], ⟨689, true, (83717/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [38, 0, 55, 4, 64, 9, 61], ⟨16, true, (63241/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 45, 48, 13, 28, 27, 61], ⟨237, true, (155829/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 46, 49, 14, 25, 52, 4], ⟨367, true, (128197/1000000)⟩⟩, ⟨.polynomial 45, [28, 42], ⟨359, true, (193249/1000000)⟩⟩, ⟨.polynomial 52, [2, 63, 57], ⟨234, true, (341829/1000000)⟩⟩, ⟨.polynomial 53, [8, 62, 55], ⟨123, true, (88223/250000)⟩⟩, ⟨.polynomial 55, [19, 61, 11], ⟨249, true, (43393/100000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (43393/100000)⟩, ⟨123, true, (88223/250000)⟩, ⟨234, true, (341829/1000000)⟩, ⟨359, true, (193249/1000000)⟩, ⟨367, true, (128197/1000000)⟩, ⟨237, true, (155829/1000000)⟩, ⟨16, true, (63241/500000)⟩, ⟨689, true, (83717/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨249, true, (43393/100000)⟩, ⟨123, true, (88223/250000)⟩, ⟨234, true, (341829/1000000)⟩, ⟨359, true, (193249/1000000)⟩, ⟨367, true, (128197/1000000)⟩, ⟨16, true, (63241/500000)⟩, ⟨569, true, (139949/1000000)⟩, ⟨58, true, (22087/31250)⟩, ⟨78, true, (135933/1000000)⟩, ⟨467, true, (19919/200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133429533/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 6, 8, 37, 39, 41, 46, 47, 48, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 72] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 56, [23, 20, 6], ⟨259, true, (325949/1000000)⟩⟩, ⟨.polynomial 58, [19, 5, 10], ⟨346, true, (40099/125000)⟩⟩, ⟨.polynomial 66, [21, 22, 17, 2, 0, 23, 12], ⟨146, true, (158869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [15, 0, 8, 29, 30, 5, 4], ⟨236, true, (33379/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [15, 19, 26, 0, 3, 7, 17], ⟨569, true, (139951/1000000)⟩⟩, ⟨.polynomial 56, [28, 25, 0], ⟨259, true, (325951/1000000)⟩⟩]
def state64 : List Endpoint := [⟨259, true, (325951/1000000)⟩, ⟨569, true, (139951/1000000)⟩, ⟨236, true, (33379/200000)⟩, ⟨146, true, (158869/1000000)⟩, ⟨346, true, (40099/125000)⟩, ⟨259, true, (325949/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-22087/31250),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-135933/1000000),[])]
def factor4 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]),(-1,[4])]
def factor6 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor15 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-325951/1000000),[])]
def factor18 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (22087/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((22087/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (135933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((135933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (325951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((325951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((7759/62500),(439257/1000000)), ((123717/1000000),(467479/1000000)), ((265139/500000),(87281/100000)), ((53041/100000),(87281/100000)), ((265139/500000),(87281/100000)), ((3421/6250),(54741/62500)), ((5417/25000),(231403/500000)), ((152523/500000),(551977/1000000)), ((623217/1000000),(218977/250000)), ((259963/1000000),(643657/1000000)), ((809217/1000000),1), ((7759/62500),(443119/1000000)), ((123717/1000000),(1711/3125)), ((8963/12500),1)]

def box0 : Box := [((31/251),(440577/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(174747/200000)), ((529671/1000000),(220/251)), ((529671/1000000),(174747/200000)), ((273117/500000),(220/251)), ((43301/200000),(464147/1000000)), ((152221/500000),(276433/500000)), ((622671/1000000),(220/251)), ((129719/500000),(161721/250000)), ((808671/1000000),1), ((31/251),(443913/1000000)), ((31/251),(34409/62500)), ((715409/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(443913/1000000)⟩, ⟨1,2,false,(174747/200000)⟩, ⟨2,5,true,(273117/500000)⟩, ⟨2,6,false,(464147/1000000)⟩, ⟨2,7,false,(276433/500000)⟩, ⟨3,9,true,(129719/500000)⟩, ⟨4,0,false,(440577/1000000)⟩, ⟨5,4,false,(174747/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61981/500000),(440577/1000000)), ((123657/1000000),(470329/1000000)), ((33127/62500),(174747/200000)), ((529671/1000000),(174747/200000)), ((529671/1000000),(174747/200000)), ((273117/500000),(438019/500000)), ((43301/200000),(464147/1000000)), ((152221/500000),(276433/500000)), ((622671/1000000),(220/251)), ((129719/500000),(161721/250000)), ((808671/1000000),1), ((61981/500000),(443913/1000000)), ((123657/1000000),(34409/62500)), ((715409/1000000),1)]
def cutGroup1 : List Cut := [⟨6,0,true,(61981/500000)⟩, ⟨7,11,true,(61981/500000)⟩, ⟨8,3,false,(438019/500000)⟩, ⟨9,5,false,(438019/500000)⟩, ⟨10,12,true,(123657/1000000)⟩, ⟨11,1,true,(123657/1000000)⟩, ⟨12,3,false,(174747/200000)⟩, ⟨13,2,true,(33127/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123987/1000000),(440577/1000000)), ((123657/1000000),(468201/1000000)), ((33127/62500),(873471/1000000)), ((530217/1000000),(174747/200000)), ((529671/1000000),(174747/200000)), ((273117/500000),(438019/500000)), ((43301/200000),(464147/1000000)), ((152221/500000),(276433/500000)), ((622671/1000000),(220/251)), ((129719/500000),(161721/250000)), ((808871/1000000),1), ((123987/1000000),(221743/500000)), ((123657/1000000),(68473/125000)), ((715409/1000000),1)]
def cutGroup2 : List Cut := [⟨14,1,false,(468201/1000000)⟩, ⟨14,3,true,(530217/1000000)⟩, ⟨15,0,true,(123987/1000000)⟩, ⟨0,11,false,(221743/500000)⟩, ⟨16,11,true,(123987/1000000)⟩, ⟨17,12,false,(68473/125000)⟩, ⟨1,2,false,(873471/1000000)⟩, ⟨1,10,true,(808871/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123987/1000000),(2749/6250)), ((123657/1000000),(468201/1000000)), ((33127/62500),(873471/1000000)), ((530217/1000000),(174747/200000)), ((529671/1000000),(174747/200000)), ((546331/1000000),(876013/1000000)), ((43301/200000),(371/800)), ((152221/500000),(552407/1000000)), ((622671/1000000),(875959/1000000)), ((3249/12500),(161721/250000)), ((808871/1000000),1), ((123987/1000000),(221743/500000)), ((123657/1000000),(68473/125000)), ((716893/1000000),1)]
def cutGroup3 : List Cut := [⟨18,5,false,(876013/1000000)⟩, ⟨18,13,true,(716893/1000000)⟩, ⟨2,5,true,(546331/1000000)⟩, ⟨2,6,false,(371/800)⟩, ⟨2,7,false,(552407/1000000)⟩, ⟨19,8,false,(875959/1000000)⟩, ⟨3,9,true,(3249/12500)⟩, ⟨4,0,false,(2749/6250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12403/100000),(2749/6250)), ((123657/1000000),(468201/1000000)), ((33127/62500),(873471/1000000)), ((530217/1000000),(174747/200000)), ((529671/1000000),(873471/1000000)), ((546331/1000000),(87597/100000)), ((216657/1000000),(371/800)), ((304937/1000000),(552407/1000000)), ((622799/1000000),(875959/1000000)), ((3249/12500),(643941/1000000)), ((808871/1000000),1), ((12403/100000),(221743/500000)), ((123657/1000000),(68473/125000)), ((716893/1000000),1)]
def cutGroup4 : List Cut := [⟨4,7,true,(304937/1000000)⟩, ⟨20,9,false,(643941/1000000)⟩, ⟨21,6,true,(216657/1000000)⟩, ⟨22,8,true,(622799/1000000)⟩, ⟨5,4,false,(873471/1000000)⟩, ⟨6,0,true,(12403/100000)⟩, ⟨7,11,true,(12403/100000)⟩, ⟨9,5,false,(87597/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12403/100000),(2749/6250)), ((773/6250),(467993/1000000)), ((530217/1000000),(873471/1000000)), ((265139/500000),(873471/1000000)), ((530217/1000000),(873471/1000000)), ((546331/1000000),(87597/100000)), ((216657/1000000),(371/800)), ((304937/1000000),(552407/1000000)), ((622799/1000000),(875959/1000000)), ((3249/12500),(643941/1000000)), ((808871/1000000),1), ((12403/100000),(221743/500000)), ((773/6250),(68473/125000)), ((716893/1000000),1)]
def cutGroup5 : List Cut := [⟨10,12,true,(773/6250)⟩, ⟨11,1,true,(773/6250)⟩, ⟨12,3,false,(873471/1000000)⟩, ⟨12,4,true,(530217/1000000)⟩, ⟨13,2,true,(265043/500000)⟩, ⟨14,1,false,(467993/1000000)⟩, ⟨14,3,true,(265139/500000)⟩, ⟨23,2,true,(530217/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12403/100000),(2749/6250)), ((773/6250),(467993/1000000)), ((530217/1000000),(87281/100000)), ((265139/500000),(873471/1000000)), ((530217/1000000),(873471/1000000)), ((3421/6250),(87597/100000)), ((216657/1000000),(231403/500000)), ((304937/1000000),(551977/1000000)), ((622799/1000000),(875959/1000000)), ((3249/12500),(643941/1000000)), ((809217/1000000),1), ((12403/100000),(443119/1000000)), ((773/6250),(1711/3125)), ((8963/12500),1)]
def cutGroup6 : List Cut := [⟨0,11,false,(443119/1000000)⟩, ⟨17,12,false,(1711/3125)⟩, ⟨1,2,false,(87281/100000)⟩, ⟨1,10,true,(809217/1000000)⟩, ⟨18,13,true,(8963/12500)⟩, ⟨2,5,true,(3421/6250)⟩, ⟨2,6,false,(231403/500000)⟩, ⟨2,7,false,(551977/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12403/100000),(439257/1000000)), ((773/6250),(467993/1000000)), ((530217/1000000),(87281/100000)), ((265139/500000),(873471/1000000)), ((530217/1000000),(87281/100000)), ((3421/6250),(87597/100000)), ((5417/25000),(231403/500000)), ((152523/500000),(551977/1000000)), ((623217/1000000),(218977/250000)), ((259963/1000000),(643657/1000000)), ((809217/1000000),1), ((12403/100000),(443119/1000000)), ((773/6250),(1711/3125)), ((8963/12500),1)]
def cutGroup7 : List Cut := [⟨19,8,false,(218977/250000)⟩, ⟨3,9,true,(259963/1000000)⟩, ⟨4,0,false,(439257/1000000)⟩, ⟨4,7,true,(152523/500000)⟩, ⟨20,9,false,(643657/1000000)⟩, ⟨21,6,true,(5417/25000)⟩, ⟨22,8,true,(623217/1000000)⟩, ⟨5,4,false,(87281/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7759/62500),(439257/1000000)), ((123717/1000000),(467479/1000000)), ((530217/1000000),(87281/100000)), ((265139/500000),(87281/100000)), ((265139/500000),(87281/100000)), ((3421/6250),(54741/62500)), ((5417/25000),(231403/500000)), ((152523/500000),(551977/1000000)), ((623217/1000000),(218977/250000)), ((259963/1000000),(643657/1000000)), ((809217/1000000),1), ((7759/62500),(443119/1000000)), ((123717/1000000),(1711/3125)), ((8963/12500),1)]
def cutGroup8 : List Cut := [⟨6,0,true,(7759/62500)⟩, ⟨7,11,true,(7759/62500)⟩, ⟨9,5,false,(54741/62500)⟩, ⟨10,12,true,(123717/1000000)⟩, ⟨11,1,true,(123717/1000000)⟩, ⟨12,3,false,(87281/100000)⟩, ⟨12,4,true,(265139/500000)⟩, ⟨14,1,false,(467479/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,3,true,(53041/100000)⟩, ⟨23,2,true,(265139/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-117262833629/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-46206103611/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-61205999911/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((3581705759/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-206771994957/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-58852254409/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-60151425583/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4217/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-289409493/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((76077130941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-162544962429/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((21973456311/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (33153329827/50000000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨145, false, (934868259/2000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨234, false, (65381586133/100000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨48, false, (374333/500000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨34, false, (81766639393/100000000000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (19804395831/100000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (10913245413/100000000000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨34, true, (84894480487/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87203005361/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (33153329827/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((33153329827/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (5137669731/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((5137669731/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (374623562509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((374623562509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (934868259/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((934868259/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218560193303/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218560193303/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234861/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234861/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51613180701/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51613180701/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51405661771/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51405661771/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (328021644239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((328021644239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437739579009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437739579009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (66063897999/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((66063897999/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (749093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((749093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41006099913/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41006099913/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (749093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((749093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65381586133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65381586133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (23491/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((23491/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (54741/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((54741/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2050317971/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2050317971/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (374333/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((374333/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (23491/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((23491/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (165105519513/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((165105519513/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2050317971/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2050317971/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87281/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87281/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81766639393/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81766639393/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (645523479067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((645523479067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (19804395831/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-19804395831/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (10913245413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-10913245413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31439806697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31439806697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265139/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265139/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1065131741/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1065131741/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2164076431/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2164076431/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (10788724619/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-10788724619/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265139/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265139/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84894480487/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84894480487/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (87203005361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-87203005361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 2 3 5 9
def clause : Clause := [[(1,[235, 479]), (-1,[359, 247]), (-1,[259, 347]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 70, 38], ⟨45, true, (73783/250000)⟩⟩, ⟨.polynomial 1, [31, 29, 28], ⟨158, true, (384043/1000000)⟩⟩, ⟨.polynomial 2, [83, 71, 81, 75, 25], ⟨28, true, (4147/40000)⟩⟩, ⟨.polynomial 3, [79, 73, 78, 75, 24], ⟨36, true, (30623/250000)⟩⟩, ⟨.polynomial 4, [76, 73, 75, 74, 25], ⟨68, true, (17127/125000)⟩⟩, ⟨.polynomial 5, [81, 50, 80, 53, 10], ⟨37, true, (86111/500000)⟩⟩, ⟨.polynomial 6, [70, 52, 69, 56, 10], ⟨235, true, (64567/250000)⟩⟩, ⟨.polynomial 7, [71, 52, 0, 55, 12], ⟨237, true, (106373/1000000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (106373/1000000)⟩, ⟨235, true, (64567/250000)⟩, ⟨37, true, (86111/500000)⟩, ⟨68, true, (17127/125000)⟩, ⟨36, true, (30623/250000)⟩, ⟨28, true, (4147/40000)⟩, ⟨158, true, (384043/1000000)⟩, ⟨45, true, (73783/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 51, 69, 52, 22], ⟨389, true, (115459/1000000)⟩⟩, ⟨.polynomial 9, [58, 54, 57, 55, 14], ⟨137, true, (210431/1000000)⟩⟩, ⟨.polynomial 10, [70, 58, 69, 59, 25], ⟨147, true, (152483/1000000)⟩⟩, ⟨.polynomial 11, [61, 40, 57, 46, 14], ⟨359, true, (40253/250000)⟩⟩, ⟨.polynomial 12, [86, 41, 78, 58, 30], ⟨139, true, (14339/125000)⟩⟩, ⟨.polynomial 13, [80, 42, 79, 11, 31], ⟨189, true, (93983/1000000)⟩⟩, ⟨.polynomial 14, [71, 56, 68, 60, 27], ⟨156, true, (24849/200000)⟩⟩, ⟨.polynomial 15, [12, 59, 84, 77, 22], ⟨38, true, (56591/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (56591/500000)⟩, ⟨156, true, (24849/200000)⟩, ⟨189, true, (93983/1000000)⟩, ⟨139, true, (14339/125000)⟩, ⟨359, true, (40253/250000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨389, true, (115459/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 42, 11, 44, 16], ⟨78, true, (29139/250000)⟩⟩, ⟨.polynomial 17, [63, 12, 2, 1, 59, 86, 33], ⟨356, true, (201221/1000000)⟩⟩, ⟨.polynomial 18, [68, 71, 57, 10, 64, 77, 22], ⟨257, true, (643/4000)⟩⟩, ⟨.polynomial 19, [65, 70, 61, 74, 1, 71, 31], ⟨156, true, (125453/1000000)⟩⟩, ⟨.polynomial 20, [99, 67, 89, 84, 17, 70, 44], ⟨258, true, (303911/1000000)⟩⟩, ⟨.polynomial 21, [101, 63, 93, 84, 98, 70, 43], ⟨246, true, (139757/1000000)⟩⟩, ⟨.polynomial 22, [21, 64, 92, 71, 94, 68, 44], ⟨456, true, (24061/125000)⟩⟩, ⟨.polynomial 23, [1, 10, 74, 72, 81, 65, 36], ⟨469, true, (8717/62500)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (8717/62500)⟩, ⟨456, true, (24061/125000)⟩, ⟨246, true, (139757/1000000)⟩, ⟨258, true, (303911/1000000)⟩, ⟨156, true, (125453/1000000)⟩, ⟨257, true, (643/4000)⟩, ⟨356, true, (201221/1000000)⟩, ⟨78, true, (29139/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 11, 75, 70, 79, 66, 37], ⟨569, true, (32743/250000)⟩⟩, ⟨.polynomial 25, [60, 17, 80, 73, 83, 70, 36], ⟨379, true, (3741/40000)⟩⟩, ⟨.polynomial 26, [105, 59, 5, 98, 23, 3, 43], ⟨246, true, (17991/125000)⟩⟩, ⟨.polynomial 27, [106, 59, 96, 86, 24, 64, 34], ⟨47, true, (121251/1000000)⟩⟩, ⟨.polynomial 28, [72, 96, 97, 70, 12, 8, 51], ⟨168, true, (119943/1000000)⟩⟩, ⟨.polynomial 29, [73, 94, 98, 70, 13, 4, 52], ⟨689, true, (120659/1000000)⟩⟩, ⟨.polynomial 30, [94, 57, 90, 70, 93, 62, 34], ⟨278, true, (116743/1000000)⟩⟩, ⟨.polynomial 31, [25, 3, 79], ⟨34, true, (386473/1000000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (386473/1000000)⟩, ⟨278, true, (116743/1000000)⟩, ⟨689, true, (120659/1000000)⟩, ⟨168, true, (119943/1000000)⟩, ⟨47, true, (121251/1000000)⟩, ⟨246, true, (17991/125000)⟩, ⟨379, true, (3741/40000)⟩, ⟨569, true, (32743/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 100, 74], ⟨13, true, (77123/250000)⟩⟩, ⟨.polynomial 33, [105, 103, 10], ⟨45, true, (47311/125000)⟩⟩, ⟨.polynomial 34, [6, 17, 66], ⟨48, true, (330807/1000000)⟩⟩, ⟨.polynomial 35, [103, 30, 6], ⟨18, true, (349959/1000000)⟩⟩, ⟨.polynomial 36, [31, 101, 6], ⟨89, true, (14027/40000)⟩⟩, ⟨.polynomial 37, [29, 96, 85], ⟨234, true, (292373/1000000)⟩⟩, ⟨.polynomial 38, [11, 89, 14], ⟨249, true, (941/2500)⟩⟩, ⟨.polynomial 39, [98, 8, 71], ⟨248, true, (302743/1000000)⟩⟩]
def state4 : List Endpoint := [⟨248, true, (302743/1000000)⟩, ⟨249, true, (941/2500)⟩, ⟨234, true, (292373/1000000)⟩, ⟨89, true, (14027/40000)⟩, ⟨18, true, (349959/1000000)⟩, ⟨48, true, (330807/1000000)⟩, ⟨45, true, (47311/125000)⟩, ⟨13, true, (77123/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [96, 91, 15], ⟨259, true, (79243/250000)⟩⟩, ⟨.polynomial 41, [22, 10, 69], ⟨258, true, (370493/1000000)⟩⟩, ⟨.polynomial 42, [90, 16, 73], ⟨349, true, (11181/40000)⟩⟩, ⟨.polynomial 43, [2, 68], ⟨59, true, (116959/1000000)⟩⟩, ⟨.polynomial 44, [6], ⟨123, true, (292373/1000000)⟩⟩, ⟨.polynomial 45, [95], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 28, 116, 42, 112, 33, 75], ⟨169, true, (95313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 89, 115, 43, 116, 91, 45], ⟨568, true, (71487/200000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (71487/200000)⟩, ⟨169, true, (95313/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (292373/1000000)⟩, ⟨59, true, (116959/1000000)⟩, ⟨349, true, (11181/40000)⟩, ⟨258, true, (370493/1000000)⟩, ⟨259, true, (79243/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨568, true, (71487/200000)⟩, ⟨169, true, (95313/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (292373/1000000)⟩, ⟨59, true, (116959/1000000)⟩, ⟨349, true, (11181/40000)⟩, ⟨258, true, (370493/1000000)⟩, ⟨259, true, (79243/250000)⟩, ⟨248, true, (302743/1000000)⟩, ⟨249, true, (941/2500)⟩, ⟨234, true, (292373/1000000)⟩, ⟨89, true, (14027/40000)⟩, ⟨18, true, (349959/1000000)⟩, ⟨48, true, (330807/1000000)⟩, ⟨45, true, (47311/125000)⟩, ⟨13, true, (77123/250000)⟩, ⟨34, true, (386473/1000000)⟩, ⟨278, true, (116743/1000000)⟩, ⟨168, true, (119943/1000000)⟩, ⟨47, true, (121251/1000000)⟩, ⟨246, true, (17991/125000)⟩, ⟨456, true, (24061/125000)⟩, ⟨156, true, (125453/1000000)⟩, ⟨78, true, (29139/250000)⟩, ⟨38, true, (56591/500000)⟩, ⟨189, true, (93983/1000000)⟩, ⟨359, true, (40253/250000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨389, true, (115459/1000000)⟩, ⟨235, true, (64567/250000)⟩, ⟨36, true, (30623/250000)⟩, ⟨28, true, (4147/40000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨234, false, (65381586133/100000000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨48, false, (374333/500000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 28, 31, 32, 34, 36, 37, 38, 39, 41, 44, 45, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 80, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 108, 110, 113, 114, 116, 117, 118, 120, 123, 125, 126, 127, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [52, 66, 84, 31, 11, 29, 25], ⟨689, true, (33353/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 22, 87, 88, 17, 89], ⟨36, true, (25819/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [53, 23, 88, 89, 15, 87], ⟨68, true, (18039/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [54, 24, 89, 90, 95, 13, 33], ⟨236, true, (36087/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [55, 25, 90, 91, 36, 12, 10], ⟨268, true, (529/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [56, 26, 91, 92, 29, 75, 72], ⟨368, true, (62537/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [57, 27, 92, 93, 53, 67], ⟨568, false, (308043/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [56, 65, 30, 26, 99, 17, 88], ⟨237, true, (124039/1000000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (124039/1000000)⟩, ⟨568, false, (308043/500000)⟩, ⟨368, true, (62537/500000)⟩, ⟨268, true, (529/3125)⟩, ⟨236, true, (36087/250000)⟩, ⟨68, true, (18039/125000)⟩, ⟨36, true, (25819/200000)⟩, ⟨689, true, (33353/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [54, 79, 87, 0, 86, 77, 71], ⟨157, true, (107331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 75, 85, 5, 18, 14, 68], ⟨469, true, (15961/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 76, 86, 6, 17, 36, 67], ⟨569, true, (134387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 77, 87, 7, 28, 75, 66], ⟨678, true, (19273/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [52, 70, 29, 91, 103, 26, 97], ⟨57, true, (355533/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [53, 71, 30, 92, 102, 100, 10], ⟨67, true, (100273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [54, 72, 31, 93, 91, 35, 14], ⟨567, true, (148189/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [54, 37, 91, 92, 25, 88, 87], ⟨346, true, (30971/100000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (30971/100000)⟩, ⟨567, true, (148189/1000000)⟩, ⟨67, true, (100273/1000000)⟩, ⟨57, true, (355533/1000000)⟩, ⟨678, true, (19273/200000)⟩, ⟨569, true, (134387/1000000)⟩, ⟨469, true, (15961/100000)⟩, ⟨157, true, (107331/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 38, 92, 93, 95, 78, 43], ⟨467, true, (3989/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [54, 16, 91, 12, 107, 29, 100], ⟨16, true, (120271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 80, 86, 89, 21, 98, 96], ⟨127, true, (87989/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 74, 77, 46, 29, 22, 100], ⟨237, true, (71247/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [54, 75, 78, 47, 4, 86, 14], ⟨367, true, (63213/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [54, 76, 77, 12, 109, 36, 45], ⟨37, true, (91233/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [15, 10, 78, 7, 107, 19], ⟨78, true, (4073/31250)⟩⟩, ⟨.polynomial 46, [30, 66], ⟨359, true, (188597/1000000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (188597/1000000)⟩, ⟨78, true, (4073/31250)⟩, ⟨37, true, (91233/500000)⟩, ⟨367, true, (63213/500000)⟩, ⟨237, true, (71247/500000)⟩, ⟨127, true, (87989/250000)⟩, ⟨16, true, (120271/1000000)⟩, ⟨467, true, (3989/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [10, 12], ⟨58, true, (10992/15625)⟩⟩, ⟨.polynomial 48, [3, 44, 96], ⟨34, true, (396717/1000000)⟩⟩, ⟨.polynomial 49, [24, 8, 92], ⟨13, true, (171183/500000)⟩⟩, ⟨.polynomial 50, [46, 4, 85], ⟨48, true, (344587/1000000)⟩⟩, ⟨.polynomial 51, [115, 110, 18], ⟨49, true, (34561/100000)⟩⟩, ⟨.polynomial 52, [11, 26, 47], ⟨18, true, (192263/500000)⟩⟩, ⟨.polynomial 53, [10, 109, 101], ⟨234, true, (164247/500000)⟩⟩, ⟨.polynomial 54, [27, 107, 97], ⟨123, true, (82587/250000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (82587/250000)⟩, ⟨234, true, (164247/500000)⟩, ⟨18, true, (192263/500000)⟩, ⟨49, true, (34561/100000)⟩, ⟨48, true, (344587/1000000)⟩, ⟨13, true, (171183/500000)⟩, ⟨34, true, (396717/1000000)⟩, ⟨58, true, (10992/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨123, true, (82587/250000)⟩, ⟨234, true, (164247/500000)⟩, ⟨18, true, (192263/500000)⟩, ⟨49, true, (34561/100000)⟩, ⟨48, true, (344587/1000000)⟩, ⟨13, true, (171183/500000)⟩, ⟨34, true, (396717/1000000)⟩, ⟨58, true, (10992/15625)⟩, ⟨359, true, (188597/1000000)⟩, ⟨367, true, (63213/500000)⟩, ⟨237, true, (71247/500000)⟩, ⟨127, true, (87989/250000)⟩, ⟨16, true, (120271/1000000)⟩, ⟨467, true, (3989/40000)⟩, ⟨67, true, (100273/1000000)⟩, ⟨57, true, (355533/1000000)⟩, ⟨678, true, (19273/200000)⟩, ⟨569, true, (134387/1000000)⟩, ⟨469, true, (15961/100000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨268, true, (529/3125)⟩, ⟨236, true, (36087/250000)⟩, ⟨689, true, (33353/250000)⟩, ⟨169, true, (95313/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨59, true, (116959/1000000)⟩, ⟨258, true, (370493/1000000)⟩, ⟨45, true, (47311/125000)⟩, ⟨246, true, (17991/125000)⟩, ⟨38, true, (56591/500000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 27, 28, 31, 33, 34, 36, 38, 46, 52, 56, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [22, 71, 63], ⟨239, true, (82587/250000)⟩⟩, ⟨.polynomial 56, [30, 72, 19], ⟨249, true, (198269/500000)⟩⟩, ⟨.polynomial 57, [76, 73, 19], ⟨259, true, (320387/1000000)⟩⟩, ⟨.polynomial 58, [24, 74, 26], ⟨289, true, (98923/250000)⟩⟩, ⟨.polynomial 59, [72, 13, 17], ⟨346, true, (319151/1000000)⟩⟩, ⟨.polynomial 60, [18, 61, 21], ⟨468, true, (28909/100000)⟩⟩, ⟨.polynomial 1, [25, 60, 59], ⟨158, true, (200331/500000)⟩⟩, ⟨.polynomial 2, [94, 14, 93, 37, 58], ⟨28, true, (111137/1000000)⟩⟩]
def state10 : List Endpoint := [⟨28, true, (111137/1000000)⟩, ⟨158, true, (200331/500000)⟩, ⟨468, true, (28909/100000)⟩, ⟨346, true, (319151/1000000)⟩, ⟨289, true, (98923/250000)⟩, ⟨259, true, (320387/1000000)⟩, ⟨249, true, (198269/500000)⟩, ⟨239, true, (82587/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [90, 15, 12, 89, 57], ⟨68, true, (36897/250000)⟩⟩, ⟨.polynomial 61, [79, 73, 4, 76, 44], ⟨356, true, (223263/1000000)⟩⟩, ⟨.polynomial 62, [17, 68, 36, 69, 59], ⟨589, true, (57767/500000)⟩⟩, ⟨.polynomial 12, [16, 66, 91, 78, 58], ⟨139, true, (61847/500000)⟩⟩, ⟨.polynomial 13, [14, 67, 92, 5, 59], ⟨189, true, (111297/1000000)⟩⟩, ⟨.polynomial 15, [5, 78, 20, 91, 51], ⟨38, true, (29193/250000)⟩⟩, ⟨.polynomial 16, [21, 30, 5, 68, 34], ⟨78, true, (66157/500000)⟩⟩, ⟨.polynomial 63, [93, 4, 11, 80, 53], ⟨389, true, (29339/200000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (29339/200000)⟩, ⟨78, true, (66157/500000)⟩, ⟨38, true, (29193/250000)⟩, ⟨189, true, (111297/1000000)⟩, ⟨139, true, (61847/500000)⟩, ⟨589, true, (57767/500000)⟩, ⟨356, true, (223263/1000000)⟩, ⟨68, true, (36897/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [80, 19, 40, 22, 4, 98, 64], ⟨369, true, (54181/500000)⟩⟩, ⟨.polynomial 65, [18, 29, 86, 101, 17, 99, 58], ⟨36, true, (17099/125000)⟩⟩, ⟨.polynomial 18, [88, 29, 79, 28, 85, 94, 53], ⟨257, true, (47307/250000)⟩⟩, ⟨.polynomial 66, [88, 90, 83, 17, 14, 91, 62], ⟨146, true, (154971/1000000)⟩⟩, ⟨.polynomial 19, [87, 91, 84, 17, 10, 92, 63], ⟨156, true, (8333/62500)⟩⟩, ⟨.polynomial 22, [49, 85, 102, 90, 103, 88, 71], ⟨456, true, (204303/1000000)⟩⟩, ⟨.polynomial 67, [103, 54, 36, 89, 37, 86, 72], ⟨567, true, (80633/500000)⟩⟩, ⟨.polynomial 24, [97, 11, 94, 90, 20, 87, 67], ⟨569, true, (2158/15625)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (2158/15625)⟩, ⟨567, true, (80633/500000)⟩, ⟨456, true, (204303/1000000)⟩, ⟨156, true, (8333/62500)⟩, ⟨146, true, (154971/1000000)⟩, ⟨257, true, (47307/250000)⟩, ⟨36, true, (17099/125000)⟩, ⟨369, true, (54181/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [82, 34, 21, 92, 22, 90, 66], ⟨379, true, (60491/500000)⟩⟩, ⟨.polynomial 26, [111, 19, 52, 107, 17, 3, 71], ⟨246, true, (157351/1000000)⟩⟩, ⟨.polynomial 27, [112, 82, 33, 102, 18, 86, 64], ⟨47, true, (3079/25000)⟩⟩, ⟨.polynomial 68, [35, 103, 24, 95, 26, 87, 72], ⟨479, true, (104203/1000000)⟩⟩, ⟨.polynomial 28, [93, 40, 35, 92, 14, 7, 79], ⟨168, true, (131241/1000000)⟩⟩, ⟨.polynomial 29, [94, 108, 36, 12, 15, 5, 80], ⟨689, true, (67773/500000)⟩⟩, ⟨.polynomial 30, [31, 83, 107, 92, 30, 86, 65], ⟨278, true, (12747/100000)⟩⟩, ⟨.polynomial 32, [13, 43, 95], ⟨13, true, (350063/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (350063/1000000)⟩, ⟨278, true, (12747/100000)⟩, ⟨689, true, (67773/500000)⟩, ⟨168, true, (131241/1000000)⟩, ⟨479, true, (104203/1000000)⟩, ⟨47, true, (3079/25000)⟩, ⟨246, true, (157351/1000000)⟩, ⟨379, true, (60491/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [114, 113, 10], ⟨45, true, (390303/1000000)⟩⟩, ⟨.polynomial 34, [6, 18, 89], ⟨48, true, (174237/500000)⟩⟩, ⟨.polynomial 69, [80, 19, 88], ⟨57, false, (325271/500000)⟩⟩, ⟨.polynomial 35, [47, 26, 6], ⟨18, true, (3991/10000)⟩⟩, ⟨.polynomial 39, [112, 5, 92], ⟨248, true, (31347/100000)⟩⟩, ⟨.polynomial 40, [111, 108, 13], ⟨259, true, (20257/62500)⟩⟩, ⟨.polynomial 41, [19, 7, 92], ⟨258, true, (204849/500000)⟩⟩, ⟨.polynomial 70, [60, 110, 9], ⟨289, true, (198913/500000)⟩⟩]
def state14 : List Endpoint := [⟨289, true, (198913/500000)⟩, ⟨258, true, (204849/500000)⟩, ⟨259, true, (20257/62500)⟩, ⟨248, true, (31347/100000)⟩, ⟨18, true, (3991/10000)⟩, ⟨57, false, (325271/500000)⟩, ⟨48, true, (174237/500000)⟩, ⟨45, true, (390303/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨289, true, (198913/500000)⟩, ⟨258, true, (204849/500000)⟩, ⟨259, true, (20257/62500)⟩, ⟨248, true, (31347/100000)⟩, ⟨18, true, (3991/10000)⟩, ⟨57, false, (325271/500000)⟩, ⟨48, true, (174237/500000)⟩, ⟨45, true, (390303/1000000)⟩, ⟨13, true, (350063/1000000)⟩, ⟨278, true, (12747/100000)⟩, ⟨168, true, (131241/1000000)⟩, ⟨479, true, (104203/1000000)⟩, ⟨47, true, (3079/25000)⟩, ⟨246, true, (157351/1000000)⟩, ⟨379, true, (60491/500000)⟩, ⟨567, true, (80633/500000)⟩, ⟨456, true, (204303/1000000)⟩, ⟨146, true, (154971/1000000)⟩, ⟨36, true, (17099/125000)⟩, ⟨369, true, (54181/500000)⟩, ⟨389, true, (29339/200000)⟩, ⟨78, true, (66157/500000)⟩, ⟨38, true, (29193/250000)⟩, ⟨189, true, (111297/1000000)⟩, ⟨139, true, (61847/500000)⟩, ⟨356, true, (223263/1000000)⟩, ⟨28, true, (111137/1000000)⟩, ⟨158, true, (200331/500000)⟩, ⟨346, true, (319151/1000000)⟩, ⟨123, true, (82587/250000)⟩, ⟨234, true, (164247/500000)⟩, ⟨49, true, (34561/100000)⟩, ⟨58, true, (10992/15625)⟩, ⟨359, true, (188597/1000000)⟩, ⟨16, true, (120271/1000000)⟩, ⟨467, true, (3989/40000)⟩, ⟨67, true, (100273/1000000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 35, 40, 41, 43, 47, 48, 52, 53, 54, 59, 60, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [76, 14, 11], ⟨349, true, (63637/200000)⟩⟩, ⟨.polynomial 43, [3, 62], ⟨59, true, (59797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 27, 91, 20, 90, 26, 66], ⟨169, true, (9627/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [62, 75, 37, 21, 34, 2, 69], ⟨469, true, (34017/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 76, 38, 22, 25, 75, 66], ⟨678, true, (24643/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 21, 94, 95, 11, 37], ⟨68, true, (18517/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 22, 95, 96, 32, 9, 7], ⟨268, true, (22709/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 24, 41, 97, 102, 37, 36], ⟨236, true, (80021/500000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (80021/500000)⟩, ⟨268, true, (22709/125000)⟩, ⟨68, true, (18517/125000)⟩, ⟨678, true, (24643/250000)⟩, ⟨469, true, (34017/200000)⟩, ⟨169, true, (9627/100000)⟩, ⟨59, true, (59797/500000)⟩, ⟨349, true, (63637/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [13, 23, 44, 97, 30, 81, 79], ⟨368, true, (63781/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 81, 90, 1, 11, 42, 73], ⟨569, true, (13931/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 82, 91, 2, 10, 30, 33], ⟨689, true, (156929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [60, 76, 20, 95, 105, 18, 43], ⟨57, true, (360801/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [61, 77, 21, 96, 104, 102, 6], ⟨67, true, (6301/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [59, 2, 92, 6, 106, 17, 101], ⟨16, true, (62743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [59, 83, 88, 90, 43, 99, 97], ⟨127, true, (187447/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [58, 77, 80, 55, 45, 44, 101], ⟨237, true, (151691/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (151691/1000000)⟩, ⟨127, true, (187447/500000)⟩, ⟨16, true, (62743/500000)⟩, ⟨67, true, (6301/62500)⟩, ⟨57, true, (360801/1000000)⟩, ⟨689, true, (156929/1000000)⟩, ⟨569, true, (13931/100000)⟩, ⟨368, true, (63781/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [59, 78, 81, 56, 44, 88, 7], ⟨367, true, (16013/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 79, 80, 54, 108, 25, 39], ⟨37, true, (189947/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [56, 13, 81, 33, 50, 12], ⟨78, true, (134917/1000000)⟩⟩, ⟨.polynomial 46, [21, 71], ⟨359, true, (38569/200000)⟩⟩, ⟨.polynomial 47, [7, 15], ⟨58, true, (353119/500000)⟩⟩, ⟨.polynomial 48, [3, 33, 97], ⟨34, true, (406107/1000000)⟩⟩, ⟨.polynomial 49, [40, 8, 94], ⟨13, true, (177639/500000)⟩⟩, ⟨.polynomial 50, [35, 4, 88], ⟨48, true, (351077/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (351077/1000000)⟩, ⟨13, true, (177639/500000)⟩, ⟨34, true, (406107/1000000)⟩, ⟨58, true, (353119/500000)⟩, ⟨359, true, (38569/200000)⟩, ⟨78, true, (134917/1000000)⟩, ⟨37, true, (189947/1000000)⟩, ⟨367, true, (16013/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨48, true, (351077/1000000)⟩, ⟨13, true, (177639/500000)⟩, ⟨34, true, (406107/1000000)⟩, ⟨58, true, (353119/500000)⟩, ⟨359, true, (38569/200000)⟩, ⟨367, true, (16013/125000)⟩, ⟨237, true, (151691/1000000)⟩, ⟨127, true, (187447/500000)⟩, ⟨16, true, (62743/500000)⟩, ⟨67, true, (6301/62500)⟩, ⟨57, true, (360801/1000000)⟩, ⟨689, true, (156929/1000000)⟩, ⟨569, true, (13931/100000)⟩, ⟨236, true, (80021/500000)⟩, ⟨268, true, (22709/125000)⟩, ⟨68, true, (18517/125000)⟩, ⟨678, true, (24643/250000)⟩, ⟨469, true, (34017/200000)⟩, ⟨169, true, (9627/100000)⟩, ⟨59, true, (59797/500000)⟩, ⟨258, true, (204849/500000)⟩, ⟨45, true, (390303/1000000)⟩, ⟨168, true, (131241/1000000)⟩, ⟨246, true, (157351/1000000)⟩, ⟨369, true, (54181/500000)⟩, ⟨38, true, (29193/250000)⟩, ⟨158, true, (200331/500000)⟩, ⟨467, true, (3989/40000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 31, 34, 37, 43, 46, 51, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [81, 78, 17], ⟨49, true, (71217/200000)⟩⟩, ⟨.polynomial 52, [9, 16, 23], ⟨18, true, (404863/1000000)⟩⟩, ⟨.polynomial 53, [8, 77, 69], ⟨234, true, (337691/1000000)⟩⟩, ⟨.polynomial 54, [16, 75, 66], ⟨123, true, (173021/500000)⟩⟩, ⟨.polynomial 55, [17, 74, 28], ⟨239, true, (90351/250000)⟩⟩, ⟨.polynomial 56, [28, 75, 22], ⟨249, true, (105109/250000)⟩⟩, ⟨.polynomial 57, [79, 76, 18], ⟨259, true, (32531/100000)⟩⟩, ⟨.polynomial 58, [21, 77, 18], ⟨289, true, (431601/1000000)⟩⟩]
def state18 : List Endpoint := [⟨289, true, (431601/1000000)⟩, ⟨259, true, (32531/100000)⟩, ⟨249, true, (105109/250000)⟩, ⟨239, true, (90351/250000)⟩, ⟨123, true, (173021/500000)⟩, ⟨234, true, (337691/1000000)⟩, ⟨18, true, (404863/1000000)⟩, ⟨49, true, (71217/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [75, 13, 35], ⟨346, true, (320829/1000000)⟩⟩, ⟨.polynomial 60, [36, 65, 25], ⟨468, true, (291297/1000000)⟩⟩, ⟨.polynomial 2, [96, 13, 95, 35, 61], ⟨28, true, (56289/500000)⟩⟩, ⟨.polynomial 4, [92, 14, 11, 91, 60], ⟨68, true, (14889/100000)⟩⟩, ⟨.polynomial 61, [81, 75, 3, 78, 47], ⟨356, true, (5607/25000)⟩⟩, ⟨.polynomial 62, [16, 71, 32, 72, 62], ⟨589, true, (29073/250000)⟩⟩, ⟨.polynomial 12, [15, 69, 93, 80, 61], ⟨139, true, (31381/250000)⟩⟩, ⟨.polynomial 13, [13, 70, 94, 41, 62], ⟨189, true, (5709/50000)⟩⟩]
def state19 : List Endpoint := [⟨189, true, (5709/50000)⟩, ⟨139, true, (31381/250000)⟩, ⟨589, true, (29073/250000)⟩, ⟨356, true, (5607/25000)⟩, ⟨68, true, (14889/100000)⟩, ⟨28, true, (56289/500000)⟩, ⟨468, true, (291297/1000000)⟩, ⟨346, true, (320829/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [5, 80, 19, 93, 54], ⟨38, true, (1837/15625)⟩⟩, ⟨.polynomial 16, [20, 33, 5, 71, 46], ⟨78, true, (135471/1000000)⟩⟩, ⟨.polynomial 63, [95, 4, 10, 82, 56], ⟨389, true, (2483/15625)⟩⟩, ⟨.polynomial 64, [82, 18, 37, 21, 4, 100, 67], ⟨369, true, (13949/125000)⟩⟩, ⟨.polynomial 65, [17, 28, 88, 103, 16, 101, 61], ⟨36, true, (70867/500000)⟩⟩, ⟨.polynomial 18, [90, 28, 82, 27, 87, 96, 56], ⟨257, true, (12367/62500)⟩⟩, ⟨.polynomial 66, [90, 92, 85, 16, 13, 93, 65], ⟨146, true, (79073/500000)⟩⟩, ⟨.polynomial 19, [89, 93, 86, 16, 10, 94, 66], ⟨156, true, (26813/200000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (26813/200000)⟩, ⟨146, true, (79073/500000)⟩, ⟨257, true, (12367/62500)⟩, ⟨36, true, (70867/500000)⟩, ⟨369, true, (13949/125000)⟩, ⟨389, true, (2483/15625)⟩, ⟨78, true, (135471/1000000)⟩, ⟨38, true, (1837/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [45, 87, 104, 92, 105, 90, 74], ⟨456, true, (102989/500000)⟩⟩, ⟨.polynomial 67, [105, 57, 34, 91, 35, 88, 75], ⟨567, true, (40613/250000)⟩⟩, ⟨.polynomial 25, [84, 32, 19, 93, 20, 91, 68], ⟨379, true, (63167/500000)⟩⟩, ⟨.polynomial 26, [112, 17, 47, 108, 16, 2, 73], ⟨246, true, (162769/1000000)⟩⟩, ⟨.polynomial 27, [113, 84, 31, 103, 17, 88, 66], ⟨47, true, (7727/62500)⟩⟩, ⟨.polynomial 68, [33, 104, 22, 96, 24, 89, 74], ⟨479, true, (109197/1000000)⟩⟩, ⟨.polynomial 28, [94, 38, 33, 93, 13, 6, 81], ⟨168, true, (66711/500000)⟩⟩, ⟨.polynomial 30, [28, 84, 107, 93, 27, 87, 66], ⟨278, true, (65059/500000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (65059/500000)⟩, ⟨168, true, (66711/500000)⟩, ⟨479, true, (109197/1000000)⟩, ⟨47, true, (7727/62500)⟩, ⟨246, true, (162769/1000000)⟩, ⟨379, true, (63167/500000)⟩, ⟨567, true, (40613/250000)⟩, ⟨456, true, (102989/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [11, 40, 95], ⟨13, true, (18011/50000)⟩⟩, ⟨.polynomial 33, [114, 113, 8], ⟨45, true, (195989/500000)⟩⟩, ⟨.polynomial 34, [5, 16, 90], ⟨48, true, (352103/1000000)⟩⟩, ⟨.polynomial 69, [81, 17, 89], ⟨57, false, (129477/200000)⟩⟩, ⟨.polynomial 35, [44, 24, 5], ⟨18, true, (203899/500000)⟩⟩, ⟨.polynomial 39, [112, 5, 93], ⟨248, true, (158059/500000)⟩⟩, ⟨.polynomial 41, [16, 6, 92], ⟨258, true, (42099/100000)⟩⟩, ⟨.polynomial 42, [106, 12, 9], ⟨349, true, (328531/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (328531/1000000)⟩, ⟨258, true, (42099/100000)⟩, ⟨248, true, (158059/500000)⟩, ⟨18, true, (203899/500000)⟩, ⟨57, false, (129477/200000)⟩, ⟨48, true, (352103/1000000)⟩, ⟨45, true, (195989/500000)⟩, ⟨13, true, (18011/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨349, true, (328531/1000000)⟩, ⟨258, true, (42099/100000)⟩, ⟨248, true, (158059/500000)⟩, ⟨18, true, (203899/500000)⟩, ⟨57, false, (129477/200000)⟩, ⟨48, true, (352103/1000000)⟩, ⟨45, true, (195989/500000)⟩, ⟨13, true, (18011/50000)⟩, ⟨278, true, (65059/500000)⟩, ⟨168, true, (66711/500000)⟩, ⟨47, true, (7727/62500)⟩, ⟨246, true, (162769/1000000)⟩, ⟨567, true, (40613/250000)⟩, ⟨456, true, (102989/500000)⟩, ⟨146, true, (79073/500000)⟩, ⟨36, true, (70867/500000)⟩, ⟨369, true, (13949/125000)⟩, ⟨389, true, (2483/15625)⟩, ⟨78, true, (135471/1000000)⟩, ⟨38, true, (1837/15625)⟩, ⟨189, true, (5709/50000)⟩, ⟨139, true, (31381/250000)⟩, ⟨356, true, (5607/25000)⟩, ⟨28, true, (56289/500000)⟩, ⟨346, true, (320829/1000000)⟩, ⟨289, true, (431601/1000000)⟩, ⟨259, true, (32531/100000)⟩, ⟨123, true, (173021/500000)⟩, ⟨234, true, (337691/1000000)⟩, ⟨49, true, (71217/200000)⟩, ⟨58, true, (353119/500000)⟩, ⟨359, true, (38569/200000)⟩, ⟨16, true, (62743/500000)⟩, ⟨67, true, (6301/62500)⟩, ⟨158, true, (200331/500000)⟩, ⟨467, true, (3989/40000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 36, 37, 39, 43, 44, 48, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [26, 60], ⟨59, true, (30009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 23, 89, 16, 88, 22, 64], ⟨169, true, (19293/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 73, 34, 17, 31, 2, 67], ⟨469, true, (87669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 74, 35, 18, 21, 73, 64], ⟨678, true, (4951/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 17, 92, 93, 9, 34], ⟨68, true, (74517/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [62, 18, 93, 94, 28, 7, 6], ⟨268, true, (18467/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 20, 38, 95, 100, 34, 33], ⟨236, true, (5161/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 19, 40, 95, 26, 79, 77], ⟨368, true, (12813/100000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (12813/100000)⟩, ⟨236, true, (5161/31250)⟩, ⟨268, true, (18467/100000)⟩, ⟨68, true, (74517/500000)⟩, ⟨678, true, (4951/50000)⟩, ⟨469, true, (87669/500000)⟩, ⟨169, true, (19293/200000)⟩, ⟨59, true, (30009/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 79, 88, 1, 34, 39, 71], ⟨569, true, (70041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 80, 89, 2, 34, 26, 29], ⟨689, true, (82757/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [58, 74, 18, 93, 103, 16, 40], ⟨57, true, (90493/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [59, 75, 19, 94, 102, 100, 6], ⟨67, true, (100943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 2, 90, 6, 104, 15, 99], ⟨16, true, (126409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 81, 86, 88, 40, 97, 95], ⟨127, true, (384373/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 75, 78, 53, 42, 41, 99], ⟨237, true, (7739/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [57, 76, 79, 54, 39, 86, 7], ⟨367, true, (32107/250000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (32107/250000)⟩, ⟨237, true, (7739/50000)⟩, ⟨127, true, (384373/1000000)⟩, ⟨16, true, (126409/1000000)⟩, ⟨67, true, (100943/1000000)⟩, ⟨57, true, (90493/250000)⟩, ⟨689, true, (82757/500000)⟩, ⟨569, true, (70041/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 77, 78, 52, 106, 23, 35], ⟨37, true, (5991/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [54, 13, 79, 29, 47, 12], ⟨78, true, (68003/500000)⟩⟩, ⟨.polynomial 46, [44, 69], ⟨359, true, (96779/500000)⟩⟩, ⟨.polynomial 47, [7, 15], ⟨58, true, (706813/1000000)⟩⟩, ⟨.polynomial 48, [3, 30, 95], ⟨34, true, (51043/125000)⟩⟩, ⟨.polynomial 49, [36, 8, 92], ⟨13, true, (361143/1000000)⟩⟩, ⟨.polynomial 50, [32, 4, 86], ⟨48, true, (176319/500000)⟩⟩, ⟨.polynomial 51, [112, 109, 20], ⟨49, true, (180669/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (180669/500000)⟩, ⟨48, true, (176319/500000)⟩, ⟨13, true, (361143/1000000)⟩, ⟨34, true, (51043/125000)⟩, ⟨58, true, (706813/1000000)⟩, ⟨359, true, (96779/500000)⟩, ⟨78, true, (68003/500000)⟩, ⟨37, true, (5991/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [11, 19, 33], ⟨18, true, (81773/200000)⟩⟩, ⟨.polynomial 53, [10, 108, 100], ⟨234, true, (17039/50000)⟩⟩, ⟨.polynomial 54, [19, 106, 97], ⟨123, true, (21947/62500)⟩⟩, ⟨.polynomial 55, [20, 105, 43], ⟨239, true, (23109/62500)⟩⟩, ⟨.polynomial 56, [39, 106, 25], ⟨249, true, (431107/1000000)⟩⟩, ⟨.polynomial 57, [110, 107, 20], ⟨259, true, (163041/500000)⟩⟩, ⟨.polynomial 58, [24, 108, 20], ⟨289, true, (27699/62500)⟩⟩, ⟨.polynomial 59, [106, 15, 66], ⟨346, true, (321153/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (321153/1000000)⟩, ⟨289, true, (27699/62500)⟩, ⟨259, true, (163041/500000)⟩, ⟨249, true, (431107/1000000)⟩, ⟨239, true, (23109/62500)⟩, ⟨123, true, (21947/62500)⟩, ⟨234, true, (17039/50000)⟩, ⟨18, true, (81773/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨346, true, (321153/1000000)⟩, ⟨289, true, (27699/62500)⟩, ⟨259, true, (163041/500000)⟩, ⟨249, true, (431107/1000000)⟩, ⟨239, true, (23109/62500)⟩, ⟨123, true, (21947/62500)⟩, ⟨234, true, (17039/50000)⟩, ⟨18, true, (81773/200000)⟩, ⟨49, true, (180669/500000)⟩, ⟨48, true, (176319/500000)⟩, ⟨13, true, (361143/1000000)⟩, ⟨34, true, (51043/125000)⟩, ⟨58, true, (706813/1000000)⟩, ⟨359, true, (96779/500000)⟩, ⟨237, true, (7739/50000)⟩, ⟨127, true, (384373/1000000)⟩, ⟨16, true, (126409/1000000)⟩, ⟨67, true, (100943/1000000)⟩, ⟨57, true, (90493/250000)⟩, ⟨678, true, (4951/50000)⟩, ⟨169, true, (19293/200000)⟩, ⟨59, true, (30009/250000)⟩, ⟨258, true, (42099/100000)⟩, ⟨45, true, (195989/500000)⟩, ⟨38, true, (1837/15625)⟩, ⟨158, true, (200331/500000)⟩, ⟨467, true, (3989/40000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 28, 30, 31, 33, 38, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [26, 55, 19], ⟨468, true, (58349/200000)⟩⟩, ⟨.polynomial 2, [86, 13, 85, 25, 51], ⟨28, true, (56447/500000)⟩⟩, ⟨.polynomial 4, [82, 14, 11, 81, 50], ⟨68, true, (14919/100000)⟩⟩, ⟨.polynomial 6, [9, 68, 8, 71, 37], ⟨235, true, (318767/1000000)⟩⟩, ⟨.polynomial 61, [72, 66, 4, 69, 38], ⟨356, true, (224477/1000000)⟩⟩, ⟨.polynomial 62, [17, 62, 26, 63, 53], ⟨589, true, (29109/250000)⟩⟩, ⟨.polynomial 12, [16, 60, 84, 71, 52], ⟨139, true, (25271/200000)⟩⟩, ⟨.polynomial 13, [14, 61, 85, 32, 53], ⟨189, true, (114747/1000000)⟩⟩]
def state27 : List Endpoint := [⟨189, true, (114747/1000000)⟩, ⟨139, true, (25271/200000)⟩, ⟨589, true, (29109/250000)⟩, ⟨356, true, (224477/1000000)⟩, ⟨235, true, (318767/1000000)⟩, ⟨68, true, (14919/100000)⟩, ⟨28, true, (56447/500000)⟩, ⟨468, true, (58349/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [6, 71, 20, 84, 45], ⟨38, true, (5887/50000)⟩⟩, ⟨.polynomial 16, [21, 28, 6, 62, 37], ⟨78, true, (68061/500000)⟩⟩, ⟨.polynomial 63, [86, 4, 11, 73, 47], ⟨389, true, (81421/500000)⟩⟩, ⟨.polynomial 64, [73, 19, 31, 22, 4, 91, 58], ⟨369, true, (112737/1000000)⟩⟩, ⟨.polynomial 65, [18, 28, 79, 94, 17, 92, 52], ⟨36, true, (143079/1000000)⟩⟩, ⟨.polynomial 18, [81, 28, 73, 27, 78, 87, 47], ⟨257, true, (201341/1000000)⟩⟩, ⟨.polynomial 66, [81, 83, 76, 17, 14, 84, 56], ⟨146, true, (159511/1000000)⟩⟩, ⟨.polynomial 19, [80, 84, 77, 17, 10, 85, 57], ⟨156, true, (67093/500000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (67093/500000)⟩, ⟨146, true, (159511/1000000)⟩, ⟨257, true, (201341/1000000)⟩, ⟨36, true, (143079/1000000)⟩, ⟨369, true, (112737/1000000)⟩, ⟨389, true, (81421/500000)⟩, ⟨78, true, (68061/500000)⟩, ⟨38, true, (5887/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [39, 78, 95, 83, 96, 81, 65], ⟨456, true, (41243/200000)⟩⟩, ⟨.polynomial 67, [96, 48, 34, 82, 35, 79, 66], ⟨567, true, (1017/6250)⟩⟩, ⟨.polynomial 25, [75, 32, 20, 84, 21, 82, 59], ⟨379, true, (6419/50000)⟩⟩, ⟨.polynomial 26, [103, 18, 41, 99, 17, 2, 64], ⟨246, true, (32843/200000)⟩⟩, ⟨.polynomial 27, [104, 75, 32, 94, 18, 79, 57], ⟨47, true, (30933/250000)⟩⟩, ⟨.polynomial 68, [34, 95, 23, 87, 25, 80, 65], ⟨479, true, (110417/1000000)⟩⟩, ⟨.polynomial 28, [85, 38, 34, 84, 13, 6, 72], ⟨168, true, (133821/1000000)⟩⟩, ⟨.polynomial 71, [19, 75, 96, 84, 28, 76, 52], ⟨278, true, (131073/1000000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (131073/1000000)⟩, ⟨168, true, (133821/1000000)⟩, ⟨479, true, (110417/1000000)⟩, ⟨47, true, (30933/250000)⟩, ⟨246, true, (32843/200000)⟩, ⟨379, true, (6419/50000)⟩, ⟨567, true, (1017/6250)⟩, ⟨456, true, (41243/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [11, 40, 86], ⟨13, true, (45311/125000)⟩⟩, ⟨.polynomial 33, [105, 104, 8], ⟨45, true, (78443/200000)⟩⟩, ⟨.polynomial 34, [5, 16, 81], ⟨48, true, (176427/500000)⟩⟩, ⟨.polynomial 69, [72, 17, 80], ⟨57, false, (323367/500000)⟩⟩, ⟨.polynomial 35, [44, 25, 5], ⟨18, true, (20471/50000)⟩⟩, ⟨.polynomial 39, [103, 5, 84], ⟨248, true, (317073/1000000)⟩⟩, ⟨.polynomial 41, [16, 6, 83], ⟨258, true, (212707/500000)⟩⟩, ⟨.polynomial 42, [97, 12, 9], ⟨349, true, (331797/1000000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (331797/1000000)⟩, ⟨258, true, (212707/500000)⟩, ⟨248, true, (317073/1000000)⟩, ⟨18, true, (20471/50000)⟩, ⟨57, false, (323367/500000)⟩, ⟨48, true, (176427/500000)⟩, ⟨45, true, (78443/200000)⟩, ⟨13, true, (45311/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [34, 83], ⟨59, true, (376/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 28, 112, 20, 111, 26, 87], ⟨169, true, (48277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [83, 96, 50, 21, 42, 2, 90], ⟨469, true, (44261/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 97, 51, 22, 25, 96, 87], ⟨678, true, (12389/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [84, 19, 115, 116, 9, 48], ⟨68, true, (149221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [85, 20, 116, 117, 35, 7, 6], ⟨268, true, (37131/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [85, 23, 54, 118, 123, 44, 43], ⟨236, true, (41651/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 21, 56, 118, 30, 102, 100], ⟨368, true, (25651/200000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (25651/200000)⟩, ⟨236, true, (41651/250000)⟩, ⟨268, true, (37131/200000)⟩, ⟨68, true, (149221/1000000)⟩, ⟨678, true, (12389/125000)⟩, ⟨469, true, (44261/250000)⟩, ⟨169, true, (48277/500000)⟩, ⟨59, true, (376/3125)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨368, true, (25651/200000)⟩, ⟨236, true, (41651/250000)⟩, ⟨268, true, (37131/200000)⟩, ⟨68, true, (149221/1000000)⟩, ⟨678, true, (12389/125000)⟩, ⟨469, true, (44261/250000)⟩, ⟨169, true, (48277/500000)⟩, ⟨59, true, (376/3125)⟩, ⟨258, true, (212707/500000)⟩, ⟨18, true, (20471/50000)⟩, ⟨45, true, (78443/200000)⟩, ⟨13, true, (45311/125000)⟩, ⟨278, true, (131073/1000000)⟩, ⟨168, true, (133821/1000000)⟩, ⟨47, true, (30933/250000)⟩, ⟨246, true, (32843/200000)⟩, ⟨567, true, (1017/6250)⟩, ⟨36, true, (143079/1000000)⟩, ⟨369, true, (112737/1000000)⟩, ⟨389, true, (81421/500000)⟩, ⟨38, true, (5887/50000)⟩, ⟨189, true, (114747/1000000)⟩, ⟨346, true, (321153/1000000)⟩, ⟨289, true, (27699/62500)⟩, ⟨259, true, (163041/500000)⟩, ⟨123, true, (21947/62500)⟩, ⟨234, true, (17039/50000)⟩, ⟨58, true, (706813/1000000)⟩, ⟨359, true, (96779/500000)⟩, ⟨158, true, (200331/500000)⟩, ⟨467, true, (3989/40000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (152483/1000000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 16, 17, 19, 20, 22, 27, 28, 29, 31, 32, 40, 41, 42, 45, 46, 52, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [47, 66, 75, 1, 24, 28, 58], ⟨569, true, (35073/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [48, 67, 76, 2, 24, 20, 22], ⟨689, true, (168119/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [45, 61, 14, 80, 90, 12, 29], ⟨57, true, (72453/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [46, 62, 15, 81, 89, 87, 6], ⟨67, true, (100969/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [44, 2, 77, 6, 91, 13, 86], ⟨16, true, (126581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [44, 68, 73, 75, 30, 84, 82], ⟨127, true, (38547/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [43, 62, 65, 40, 32, 31, 86], ⟨237, true, (77899/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [44, 63, 66, 41, 29, 73, 7], ⟨367, true, (64247/500000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (64247/500000)⟩, ⟨237, true, (77899/500000)⟩, ⟨127, true, (38547/100000)⟩, ⟨16, true, (126581/1000000)⟩, ⟨67, true, (100969/1000000)⟩, ⟨57, true, (72453/200000)⟩, ⟨689, true, (168119/1000000)⟩, ⟨569, true, (35073/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 64, 65, 39, 93, 19, 28], ⟨37, true, (96051/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [41, 13, 66, 25, 36, 12], ⟨78, true, (17029/125000)⟩⟩, ⟨.polynomial 46, [34, 56], ⟨359, true, (194017/1000000)⟩⟩, ⟨.polynomial 47, [7, 15], ⟨58, true, (706931/1000000)⟩⟩, ⟨.polynomial 48, [3, 26, 82], ⟨34, true, (204417/500000)⟩⟩, ⟨.polynomial 49, [30, 8, 79], ⟨13, true, (18133/50000)⟩⟩, ⟨.polynomial 50, [28, 4, 73], ⟨48, true, (88241/250000)⟩⟩, ⟨.polynomial 51, [99, 96, 20], ⟨49, true, (90761/250000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (90761/250000)⟩, ⟨48, true, (88241/250000)⟩, ⟨13, true, (18133/50000)⟩, ⟨34, true, (204417/500000)⟩, ⟨58, true, (706931/1000000)⟩, ⟨359, true, (194017/1000000)⟩, ⟨78, true, (17029/125000)⟩, ⟨37, true, (96051/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [11, 19, 29], ⟨18, true, (409623/1000000)⟩⟩, ⟨.polynomial 53, [10, 95, 87], ⟨234, true, (170899/500000)⟩⟩, ⟨.polynomial 54, [19, 93, 84], ⟨123, true, (88151/250000)⟩⟩, ⟨.polynomial 55, [20, 92, 37], ⟨239, true, (372341/1000000)⟩⟩, ⟨.polynomial 56, [35, 93, 25], ⟨249, true, (434259/1000000)⟩⟩, ⟨.polynomial 57, [97, 94, 20], ⟨259, true, (81573/250000)⟩⟩, ⟨.polynomial 58, [24, 95, 20], ⟨289, true, (223387/500000)⟩⟩, ⟨.polynomial 59, [93, 15, 53], ⟨346, true, (321219/1000000)⟩⟩]
def state34 : List Endpoint := [⟨346, true, (321219/1000000)⟩, ⟨289, true, (223387/500000)⟩, ⟨259, true, (81573/250000)⟩, ⟨249, true, (434259/1000000)⟩, ⟨239, true, (372341/1000000)⟩, ⟨123, true, (88151/250000)⟩, ⟨234, true, (170899/500000)⟩, ⟨18, true, (409623/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [54, 83, 28], ⟨468, true, (291837/1000000)⟩⟩, ⟨.polynomial 2, [114, 13, 113, 45, 79], ⟨28, true, (112961/1000000)⟩⟩, ⟨.polynomial 4, [110, 14, 11, 109, 78], ⟨68, true, (149253/1000000)⟩⟩, ⟨.polynomial 6, [9, 96, 8, 99, 65], ⟨235, true, (39981/125000)⟩⟩, ⟨.polynomial 61, [100, 94, 4, 97, 66], ⟨356, true, (224517/1000000)⟩⟩, ⟨.polynomial 62, [17, 90, 36, 91, 81], ⟨589, true, (29123/250000)⟩⟩, ⟨.polynomial 12, [16, 88, 112, 99, 80], ⟨139, true, (12657/100000)⟩⟩, ⟨.polynomial 13, [14, 89, 113, 60, 81], ⟨189, true, (57427/500000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (57427/500000)⟩, ⟨139, true, (12657/100000)⟩, ⟨589, true, (29123/250000)⟩, ⟨356, true, (224517/1000000)⟩, ⟨235, true, (39981/125000)⟩, ⟨68, true, (149253/1000000)⟩, ⟨28, true, (112961/1000000)⟩, ⟨468, true, (291837/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨189, true, (57427/500000)⟩, ⟨139, true, (12657/100000)⟩, ⟨589, true, (29123/250000)⟩, ⟨356, true, (224517/1000000)⟩, ⟨235, true, (39981/125000)⟩, ⟨68, true, (149253/1000000)⟩, ⟨28, true, (112961/1000000)⟩, ⟨468, true, (291837/1000000)⟩, ⟨346, true, (321219/1000000)⟩, ⟨289, true, (223387/500000)⟩, ⟨259, true, (81573/250000)⟩, ⟨249, true, (434259/1000000)⟩, ⟨239, true, (372341/1000000)⟩, ⟨123, true, (88151/250000)⟩, ⟨234, true, (170899/500000)⟩, ⟨49, true, (90761/250000)⟩, ⟨34, true, (204417/500000)⟩, ⟨58, true, (706931/1000000)⟩, ⟨359, true, (194017/1000000)⟩, ⟨237, true, (77899/500000)⟩, ⟨127, true, (38547/100000)⟩, ⟨16, true, (126581/1000000)⟩, ⟨67, true, (100969/1000000)⟩, ⟨57, true, (72453/200000)⟩, ⟨678, true, (12389/125000)⟩, ⟨169, true, (48277/500000)⟩, ⟨258, true, (212707/500000)⟩, ⟨45, true, (78443/200000)⟩, ⟨158, true, (200331/500000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 25, 26, 27, 28, 29, 36, 38, 40, 42, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [6, 64, 17, 77, 38], ⟨38, true, (4711/40000)⟩⟩, ⟨.polynomial 16, [18, 25, 6, 55, 31], ⟨78, true, (2129/15625)⟩⟩, ⟨.polynomial 63, [79, 4, 11, 66, 40], ⟨389, true, (164061/1000000)⟩⟩, ⟨.polynomial 64, [66, 18, 28, 19, 4, 84, 51], ⟨369, true, (56543/500000)⟩⟩, ⟨.polynomial 65, [18, 25, 72, 87, 17, 85, 45], ⟨36, true, (17931/125000)⟩⟩, ⟨.polynomial 18, [74, 25, 66, 24, 71, 80, 40], ⟨257, true, (100919/500000)⟩⟩, ⟨.polynomial 66, [74, 76, 69, 17, 14, 77, 49], ⟨146, true, (15991/100000)⟩⟩, ⟨.polynomial 19, [73, 77, 70, 17, 10, 78, 50], ⟨156, true, (134217/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (134217/1000000)⟩, ⟨146, true, (15991/100000)⟩, ⟨257, true, (100919/500000)⟩, ⟨36, true, (17931/125000)⟩, ⟨369, true, (56543/500000)⟩, ⟨389, true, (164061/1000000)⟩, ⟨78, true, (2129/15625)⟩, ⟨38, true, (4711/40000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [35, 71, 88, 76, 89, 74, 58], ⟨456, true, (206249/1000000)⟩⟩, ⟨.polynomial 67, [89, 41, 31, 75, 32, 72, 59], ⟨567, true, (162783/1000000)⟩⟩, ⟨.polynomial 25, [68, 29, 20, 77, 21, 75, 52], ⟨379, true, (128997/1000000)⟩⟩, ⟨.polynomial 26, [96, 18, 37, 92, 17, 2, 57], ⟨246, true, (82367/500000)⟩⟩, ⟨.polynomial 27, [97, 68, 29, 87, 18, 72, 50], ⟨47, true, (123753/1000000)⟩⟩, ⟨.polynomial 72, [79, 88, 87, 80, 26, 73, 58], ⟨147, true, (152597/1000000)⟩⟩, ⟨.polynomial 68, [32, 89, 24, 81, 26, 74, 59], ⟨479, true, (55411/500000)⟩⟩, ⟨.polynomial 28, [79, 36, 32, 78, 14, 7, 66], ⟨168, true, (66949/500000)⟩⟩]
def state37 : List Endpoint := [⟨168, true, (66949/500000)⟩, ⟨479, true, (55411/500000)⟩, ⟨147, true, (152597/1000000)⟩, ⟨47, true, (123753/1000000)⟩, ⟨246, true, (82367/500000)⟩, ⟨379, true, (128997/1000000)⟩, ⟨567, true, (162783/1000000)⟩, ⟨456, true, (206249/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [20, 69, 90, 78, 29, 70, 47], ⟨278, true, (657/5000)⟩⟩, ⟨.polynomial 32, [12, 38, 80], ⟨13, true, (363029/1000000)⟩⟩, ⟨.polynomial 33, [99, 98, 9], ⟨45, true, (392249/1000000)⟩⟩, ⟨.polynomial 34, [6, 17, 75], ⟨48, true, (353009/1000000)⟩⟩, ⟨.polynomial 69, [66, 18, 74], ⟨57, false, (3233/5000)⟩⟩, ⟨.polynomial 35, [42, 26, 5], ⟨18, true, (102433/250000)⟩⟩, ⟨.polynomial 39, [97, 5, 78], ⟨248, true, (1587/5000)⟩⟩, ⟨.polynomial 41, [17, 6, 77], ⟨258, true, (213119/500000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (213119/500000)⟩, ⟨248, true, (1587/5000)⟩, ⟨18, true, (102433/250000)⟩, ⟨57, false, (3233/5000)⟩, ⟨48, true, (353009/1000000)⟩, ⟨45, true, (392249/1000000)⟩, ⟨13, true, (363029/1000000)⟩, ⟨278, true, (657/5000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [91, 13, 9], ⟨349, true, (332819/1000000)⟩⟩, ⟨.polynomial 43, [35, 77], ⟨59, true, (60199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 29, 106, 21, 105, 27, 81], ⟨169, true, (1509/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [77, 90, 48, 22, 42, 2, 84], ⟨469, true, (35509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [78, 91, 49, 23, 26, 90, 81], ⟨678, true, (99131/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 20, 109, 110, 9, 46], ⟨68, true, (149259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [79, 21, 110, 111, 36, 7, 6], ⟨268, true, (37173/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 24, 52, 112, 117, 45, 44], ⟨236, true, (41753/250000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (41753/250000)⟩, ⟨268, true, (37173/200000)⟩, ⟨68, true, (149259/1000000)⟩, ⟨678, true, (99131/1000000)⟩, ⟨469, true, (35509/200000)⟩, ⟨169, true, (1509/15625)⟩, ⟨59, true, (60199/500000)⟩, ⟨349, true, (332819/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 22, 54, 112, 31, 96, 94], ⟨368, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [77, 96, 105, 1, 43, 51, 88], ⟨569, true, (140387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 97, 106, 2, 43, 31, 34], ⟨689, true, (168877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [75, 91, 18, 110, 120, 16, 52], ⟨57, true, (72469/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [76, 92, 19, 111, 119, 117, 6], ⟨67, true, (4039/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [76, 29, 109, 110, 112, 97, 23], ⟨467, true, (49869/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [75, 3, 108, 7, 122, 16, 117], ⟨16, true, (63307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [75, 99, 104, 106, 52, 115, 113], ⟨127, true, (192879/500000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (192879/500000)⟩, ⟨16, true, (63307/500000)⟩, ⟨467, true, (49869/500000)⟩, ⟨67, true, (4039/40000)⟩, ⟨57, true, (72469/200000)⟩, ⟨689, true, (168877/1000000)⟩, ⟨569, true, (140387/1000000)⟩, ⟨368, true, (128281/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (192879/500000)⟩, ⟨16, true, (63307/500000)⟩, ⟨467, true, (49869/500000)⟩, ⟨67, true, (4039/40000)⟩, ⟨57, true, (72469/200000)⟩, ⟨689, true, (168877/1000000)⟩, ⟨569, true, (140387/1000000)⟩, ⟨368, true, (128281/1000000)⟩, ⟨236, true, (41753/250000)⟩, ⟨268, true, (37173/200000)⟩, ⟨68, true, (149259/1000000)⟩, ⟨678, true, (99131/1000000)⟩, ⟨469, true, (35509/200000)⟩, ⟨169, true, (1509/15625)⟩, ⟨59, true, (60199/500000)⟩, ⟨258, true, (213119/500000)⟩, ⟨45, true, (392249/1000000)⟩, ⟨13, true, (363029/1000000)⟩, ⟨168, true, (66949/500000)⟩, ⟨147, true, (152597/1000000)⟩, ⟨47, true, (123753/1000000)⟩, ⟨246, true, (82367/500000)⟩, ⟨567, true, (162783/1000000)⟩, ⟨36, true, (17931/125000)⟩, ⟨369, true, (56543/500000)⟩, ⟨38, true, (4711/40000)⟩, ⟨346, true, (321219/1000000)⟩, ⟨259, true, (81573/250000)⟩, ⟨123, true, (88151/250000)⟩, ⟨234, true, (170899/500000)⟩, ⟨58, true, (706931/1000000)⟩, ⟨158, true, (200331/500000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 24, 26, 27, 28, 30, 35, 36, 39, 48, 50, 53, 54, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [37, 56, 59, 19, 29, 28, 80], ⟨237, true, (31221/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [38, 57, 60, 20, 27, 67, 8], ⟨367, true, (128513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 58, 59, 34, 87, 19, 27], ⟨37, true, (19219/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [36, 14, 60, 25, 33, 13], ⟨78, true, (136279/1000000)⟩⟩, ⟨.polynomial 46, [31, 50], ⟨359, true, (97071/500000)⟩⟩, ⟨.polynomial 47, [8, 16], ⟨58, true, (176739/250000)⟩⟩, ⟨.polynomial 48, [3, 26, 76], ⟨34, true, (408943/1000000)⟩⟩, ⟨.polynomial 49, [30, 8, 73], ⟨13, true, (181531/500000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (181531/500000)⟩, ⟨34, true, (408943/1000000)⟩, ⟨58, true, (176739/250000)⟩, ⟨359, true, (97071/500000)⟩, ⟨78, true, (136279/1000000)⟩, ⟨37, true, (19219/100000)⟩, ⟨367, true, (128513/1000000)⟩, ⟨237, true, (31221/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [28, 4, 67], ⟨48, true, (44129/125000)⟩⟩, ⟨.polynomial 51, [93, 90, 21], ⟨49, true, (72709/200000)⟩⟩, ⟨.polynomial 52, [11, 20, 28], ⟨18, true, (409771/1000000)⟩⟩, ⟨.polynomial 53, [10, 89, 81], ⟨234, true, (68421/200000)⟩⟩, ⟨.polynomial 54, [20, 87, 78], ⟨123, true, (88253/250000)⟩⟩, ⟨.polynomial 55, [21, 86, 37], ⟨239, true, (186549/500000)⟩⟩, ⟨.polynomial 56, [35, 87, 26], ⟨249, true, (435279/1000000)⟩⟩, ⟨.polynomial 57, [91, 88, 21], ⟨259, true, (326387/1000000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (326387/1000000)⟩, ⟨249, true, (435279/1000000)⟩, ⟨239, true, (186549/500000)⟩, ⟨123, true, (88253/250000)⟩, ⟨234, true, (68421/200000)⟩, ⟨18, true, (409771/1000000)⟩, ⟨49, true, (72709/200000)⟩, ⟨48, true, (44129/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [25, 89, 21], ⟨289, true, (223871/500000)⟩⟩, ⟨.polynomial 59, [87, 15, 19], ⟨346, true, (321251/1000000)⟩⟩, ⟨.polynomial 60, [20, 77, 29], ⟨468, true, (291869/1000000)⟩⟩, ⟨.polynomial 2, [108, 13, 107, 44, 73], ⟨28, true, (4519/40000)⟩⟩, ⟨.polynomial 4, [104, 14, 11, 103, 72], ⟨68, true, (74633/500000)⟩⟩, ⟨.polynomial 6, [9, 90, 8, 93, 59], ⟨235, true, (80041/250000)⟩⟩, ⟨.polynomial 61, [94, 88, 4, 91, 60], ⟨356, true, (28067/125000)⟩⟩, ⟨.polynomial 62, [17, 84, 37, 85, 75], ⟨589, true, (116507/1000000)⟩⟩]
def state43 : List Endpoint := [⟨589, true, (116507/1000000)⟩, ⟨356, true, (28067/125000)⟩, ⟨235, true, (80041/250000)⟩, ⟨68, true, (74633/500000)⟩, ⟨28, true, (4519/40000)⟩, ⟨468, true, (291869/1000000)⟩, ⟨346, true, (321251/1000000)⟩, ⟨289, true, (223871/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 12, [16, 82, 106, 93, 74], ⟨139, true, (126627/1000000)⟩⟩, ⟨.polynomial 13, [14, 83, 107, 56, 75], ⟨189, true, (919/8000)⟩⟩, ⟨.polynomial 15, [6, 93, 20, 106, 67], ⟨38, true, (117783/1000000)⟩⟩, ⟨.polynomial 16, [21, 38, 6, 84, 60], ⟨78, true, (34071/250000)⟩⟩, ⟨.polynomial 63, [108, 4, 11, 95, 69], ⟨389, true, (16439/100000)⟩⟩, ⟨.polynomial 64, [95, 19, 42, 22, 4, 113, 80], ⟨369, true, (113181/1000000)⟩⟩, ⟨.polynomial 65, [18, 31, 101, 116, 17, 114, 74], ⟨36, true, (35887/250000)⟩⟩, ⟨.polynomial 18, [103, 31, 95, 30, 100, 109, 69], ⟨257, true, (100987/500000)⟩⟩]
def state44 : List Endpoint := [⟨257, true, (100987/500000)⟩, ⟨36, true, (35887/250000)⟩, ⟨369, true, (113181/1000000)⟩, ⟨389, true, (16439/100000)⟩, ⟨78, true, (34071/250000)⟩, ⟨38, true, (117783/1000000)⟩, ⟨189, true, (919/8000)⟩, ⟨139, true, (126627/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨257, true, (100987/500000)⟩, ⟨36, true, (35887/250000)⟩, ⟨369, true, (113181/1000000)⟩, ⟨389, true, (16439/100000)⟩, ⟨78, true, (34071/250000)⟩, ⟨38, true, (117783/1000000)⟩, ⟨189, true, (919/8000)⟩, ⟨139, true, (126627/1000000)⟩, ⟨356, true, (28067/125000)⟩, ⟨235, true, (80041/250000)⟩, ⟨68, true, (74633/500000)⟩, ⟨28, true, (4519/40000)⟩, ⟨468, true, (291869/1000000)⟩, ⟨346, true, (321251/1000000)⟩, ⟨289, true, (223871/500000)⟩, ⟨259, true, (326387/1000000)⟩, ⟨249, true, (435279/1000000)⟩, ⟨239, true, (186549/500000)⟩, ⟨123, true, (88253/250000)⟩, ⟨234, true, (68421/200000)⟩, ⟨49, true, (72709/200000)⟩, ⟨58, true, (176739/250000)⟩, ⟨359, true, (97071/500000)⟩, ⟨237, true, (31221/200000)⟩, ⟨16, true, (63307/500000)⟩, ⟨67, true, (4039/40000)⟩, ⟨57, true, (72469/200000)⟩, ⟨258, true, (213119/500000)⟩, ⟨45, true, (392249/1000000)⟩, ⟨158, true, (200331/500000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨248, false, (328021644239/500000000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 31, 33, 35, 36, 47, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [69, 71, 64, 16, 13, 72, 44], ⟨146, true, (160041/1000000)⟩⟩, ⟨.polynomial 19, [68, 72, 65, 16, 9, 73, 45], ⟨156, true, (134231/1000000)⟩⟩, ⟨.polynomial 22, [30, 66, 83, 71, 84, 69, 53], ⟨456, true, (103127/500000)⟩⟩, ⟨.polynomial 67, [84, 36, 28, 70, 29, 67, 54], ⟨567, true, (162799/1000000)⟩⟩, ⟨.polynomial 25, [63, 27, 19, 72, 20, 70, 47], ⟨379, true, (129197/1000000)⟩⟩, ⟨.polynomial 26, [91, 17, 32, 87, 16, 2, 52], ⟨246, true, (41209/250000)⟩⟩, ⟨.polynomial 27, [92, 63, 27, 82, 17, 67, 45], ⟨47, true, (123757/1000000)⟩⟩, ⟨.polynomial 72, [74, 83, 82, 75, 25, 68, 53], ⟨147, true, (152647/1000000)⟩⟩]
def state45 : List Endpoint := [⟨147, true, (152647/1000000)⟩, ⟨47, true, (123757/1000000)⟩, ⟨246, true, (41209/250000)⟩, ⟨379, true, (129197/1000000)⟩, ⟨567, true, (162799/1000000)⟩, ⟨456, true, (103127/500000)⟩, ⟨156, true, (134231/1000000)⟩, ⟨146, true, (160041/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 68, [30, 84, 23, 76, 25, 69, 54], ⟨479, true, (110943/1000000)⟩⟩, ⟨.polynomial 28, [74, 33, 30, 73, 14, 7, 61], ⟨168, true, (66957/500000)⟩⟩, ⟨.polynomial 71, [19, 64, 85, 73, 28, 65, 42], ⟨278, true, (131493/1000000)⟩⟩, ⟨.polynomial 32, [12, 35, 75], ⟨13, true, (181581/500000)⟩⟩, ⟨.polynomial 33, [94, 93, 9], ⟨45, true, (196127/500000)⟩⟩, ⟨.polynomial 34, [6, 17, 70], ⟨48, true, (353041/1000000)⟩⟩, ⟨.polynomial 69, [61, 18, 69], ⟨57, false, (161643/250000)⟩⟩, ⟨.polynomial 35, [39, 25, 5], ⟨18, true, (204897/500000)⟩⟩]
def state46 : List Endpoint := [⟨18, true, (204897/500000)⟩, ⟨57, false, (161643/250000)⟩, ⟨48, true, (353041/1000000)⟩, ⟨45, true, (196127/500000)⟩, ⟨13, true, (181581/500000)⟩, ⟨278, true, (131493/1000000)⟩, ⟨168, true, (66957/500000)⟩, ⟨479, true, (110943/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [92, 5, 73], ⟨248, true, (317493/1000000)⟩⟩, ⟨.polynomial 41, [17, 6, 72], ⟨258, true, (426467/1000000)⟩⟩, ⟨.polynomial 42, [86, 13, 9], ⟨349, true, (16657/50000)⟩⟩, ⟨.polynomial 43, [34, 72], ⟨59, true, (120433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 28, 101, 21, 100, 27, 76], ⟨169, true, (96583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [72, 85, 45, 22, 41, 2, 79], ⟨469, true, (17769/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 86, 46, 23, 26, 85, 76], ⟨678, true, (19827/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 20, 104, 105, 9, 44], ⟨68, true, (149267/1000000)⟩⟩]
def state47 : List Endpoint := [⟨68, true, (149267/1000000)⟩, ⟨678, true, (19827/200000)⟩, ⟨469, true, (17769/100000)⟩, ⟨169, true, (96583/1000000)⟩, ⟨59, true, (120433/1000000)⟩, ⟨349, true, (16657/50000)⟩, ⟨258, true, (426467/1000000)⟩, ⟨248, true, (317493/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [74, 21, 105, 106, 35, 7, 6], ⟨268, true, (581/3125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [74, 24, 49, 107, 112, 44, 43], ⟨236, true, (1337/8000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [11, 22, 51, 107, 31, 91, 89], ⟨368, true, (128287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [72, 91, 100, 1, 42, 49, 83], ⟨569, true, (70209/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 92, 101, 2, 42, 31, 34], ⟨689, true, (42269/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [70, 86, 18, 105, 115, 16, 50], ⟨57, true, (181183/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [71, 87, 19, 106, 114, 112, 6], ⟨67, true, (6311/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [71, 29, 104, 105, 107, 92, 23], ⟨467, true, (3117/31250)⟩⟩]
def state48 : List Endpoint := [⟨467, true, (3117/31250)⟩, ⟨67, true, (6311/62500)⟩, ⟨57, true, (181183/500000)⟩, ⟨689, true, (42269/250000)⟩, ⟨569, true, (70209/500000)⟩, ⟨368, true, (128287/1000000)⟩, ⟨236, true, (1337/8000)⟩, ⟨268, true, (581/3125)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨467, true, (3117/31250)⟩, ⟨67, true, (6311/62500)⟩, ⟨57, true, (181183/500000)⟩, ⟨689, true, (42269/250000)⟩, ⟨569, true, (70209/500000)⟩, ⟨368, true, (128287/1000000)⟩, ⟨236, true, (1337/8000)⟩, ⟨268, true, (581/3125)⟩, ⟨68, true, (149267/1000000)⟩, ⟨678, true, (19827/200000)⟩, ⟨469, true, (17769/100000)⟩, ⟨169, true, (96583/1000000)⟩, ⟨59, true, (120433/1000000)⟩, ⟨258, true, (426467/1000000)⟩, ⟨18, true, (204897/500000)⟩, ⟨13, true, (181581/500000)⟩, ⟨168, true, (66957/500000)⟩, ⟨147, true, (152647/1000000)⟩, ⟨47, true, (123757/1000000)⟩, ⟨246, true, (41209/250000)⟩, ⟨567, true, (162799/1000000)⟩, ⟨456, true, (103127/500000)⟩, ⟨36, true, (35887/250000)⟩, ⟨369, true, (113181/1000000)⟩, ⟨38, true, (117783/1000000)⟩, ⟨346, true, (321251/1000000)⟩, ⟨259, true, (326387/1000000)⟩, ⟨123, true, (88253/250000)⟩, ⟨234, true, (68421/200000)⟩, ⟨58, true, (176739/250000)⟩, ⟨158, true, (200331/500000)⟩, ⟨157, true, (107331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨158, false, (5137669731/6250000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265139/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 22, 24, 25, 26, 28, 29, 33, 34, 37, 45, 47, 50, 51, 53, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [39, 3, 71, 7, 85, 14, 80], ⟨16, true, (126621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [39, 62, 67, 69, 28, 78, 76], ⟨127, true, (192919/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 56, 59, 19, 30, 29, 80], ⟨237, true, (156193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 57, 60, 20, 28, 67, 8], ⟨367, true, (3213/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 58, 59, 35, 87, 19, 28], ⟨37, true, (192211/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [37, 14, 60, 25, 34, 13], ⟨78, true, (136289/1000000)⟩⟩, ⟨.polynomial 46, [32, 50], ⟨359, true, (194199/1000000)⟩⟩, ⟨.polynomial 47, [8, 16], ⟨58, true, (706961/1000000)⟩⟩]
def state49 : List Endpoint := [⟨58, true, (706961/1000000)⟩, ⟨359, true, (194199/1000000)⟩, ⟨78, true, (136289/1000000)⟩, ⟨37, true, (192211/1000000)⟩, ⟨367, true, (3213/25000)⟩, ⟨237, true, (156193/1000000)⟩, ⟨127, true, (192919/500000)⟩, ⟨16, true, (126621/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 48, [3, 26, 76], ⟨34, true, (51121/125000)⟩⟩, ⟨.polynomial 49, [31, 8, 73], ⟨13, true, (363169/1000000)⟩⟩, ⟨.polynomial 50, [28, 4, 67], ⟨48, true, (176523/500000)⟩⟩, ⟨.polynomial 51, [93, 90, 21], ⟨49, true, (36369/100000)⟩⟩, ⟨.polynomial 52, [11, 20, 28], ⟨18, true, (204901/500000)⟩⟩, ⟨.polynomial 53, [10, 89, 81], ⟨234, true, (342193/1000000)⟩⟩, ⟨.polynomial 54, [20, 87, 78], ⟨123, true, (113/320)⟩⟩, ⟨.polynomial 55, [21, 86, 38], ⟨239, true, (186653/500000)⟩⟩]
def state50 : List Endpoint := [⟨239, true, (186653/500000)⟩, ⟨123, true, (113/320)⟩, ⟨234, true, (342193/1000000)⟩, ⟨18, true, (204901/500000)⟩, ⟨49, true, (36369/100000)⟩, ⟨48, true, (176523/500000)⟩, ⟨13, true, (363169/1000000)⟩, ⟨34, true, (51121/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 56, [35, 87, 26], ⟨249, true, (217763/500000)⟩⟩, ⟨.polynomial 57, [91, 88, 21], ⟨259, true, (163209/500000)⟩⟩, ⟨.polynomial 58, [25, 89, 21], ⟨289, true, (111999/250000)⟩⟩, ⟨.polynomial 59, [87, 15, 19], ⟨346, true, (20079/62500)⟩⟩, ⟨.polynomial 60, [20, 77, 29], ⟨468, true, (291879/1000000)⟩⟩, ⟨.polynomial 2, [108, 13, 107, 45, 73], ⟨28, true, (56489/500000)⟩⟩, ⟨.polynomial 4, [104, 14, 11, 103, 72], ⟨68, true, (149269/1000000)⟩⟩, ⟨.polynomial 6, [9, 90, 8, 93, 60], ⟨235, true, (160127/500000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (160127/500000)⟩, ⟨68, true, (149269/1000000)⟩, ⟨28, true, (56489/500000)⟩, ⟨468, true, (291879/1000000)⟩, ⟨346, true, (20079/62500)⟩, ⟨289, true, (111999/250000)⟩, ⟨259, true, (163209/500000)⟩, ⟨249, true, (217763/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [94, 88, 4, 91, 61], ⟨356, true, (7017/31250)⟩⟩, ⟨.polynomial 62, [17, 84, 37, 85, 75], ⟨589, true, (3641/31250)⟩⟩, ⟨.polynomial 12, [16, 82, 106, 93, 74], ⟨139, true, (63321/500000)⟩⟩, ⟨.polynomial 13, [14, 83, 107, 57, 75], ⟨189, true, (359/3125)⟩⟩, ⟨.polynomial 15, [6, 93, 20, 106, 68], ⟨38, true, (23557/200000)⟩⟩, ⟨.polynomial 16, [21, 38, 6, 84, 61], ⟨78, true, (13629/100000)⟩⟩, ⟨.polynomial 63, [108, 4, 11, 95, 70], ⟨389, true, (41119/250000)⟩⟩, ⟨.polynomial 64, [95, 19, 42, 22, 4, 113, 80], ⟨369, true, (14151/125000)⟩⟩]
def state52 : List Endpoint := [⟨369, true, (14151/125000)⟩, ⟨389, true, (41119/250000)⟩, ⟨78, true, (13629/100000)⟩, ⟨38, true, (23557/200000)⟩, ⟨189, true, (359/3125)⟩, ⟨139, true, (63321/500000)⟩, ⟨589, true, (3641/31250)⟩, ⟨356, true, (7017/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨369, true, (14151/125000)⟩, ⟨389, true, (41119/250000)⟩, ⟨78, true, (13629/100000)⟩, ⟨38, true, (23557/200000)⟩, ⟨189, true, (359/3125)⟩, ⟨356, true, (7017/31250)⟩, ⟨235, true, (160127/500000)⟩, ⟨68, true, (149269/1000000)⟩, ⟨28, true, (56489/500000)⟩, ⟨468, true, (291879/1000000)⟩, ⟨346, true, (20079/62500)⟩, ⟨289, true, (111999/250000)⟩, ⟨259, true, (163209/500000)⟩, ⟨249, true, (217763/500000)⟩, ⟨239, true, (186653/500000)⟩, ⟨123, true, (113/320)⟩, ⟨234, true, (342193/1000000)⟩, ⟨49, true, (36369/100000)⟩, ⟨58, true, (706961/1000000)⟩, ⟨359, true, (194199/1000000)⟩, ⟨237, true, (156193/1000000)⟩, ⟨127, true, (192919/500000)⟩, ⟨16, true, (126621/1000000)⟩, ⟨67, true, (6311/62500)⟩, ⟨57, true, (181183/500000)⟩, ⟨258, true, (426467/1000000)⟩, ⟨456, true, (103127/500000)⟩, ⟨158, true, (200331/500000)⟩, ⟨568, false, (308043/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (210431/1000000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨345, false, (234861/500000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨25, false, (645523479067/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (10788724619/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25, 29, 30, 31, 33, 34, 45, 53, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [16, 22, 64, 78, 15, 77, 37], ⟨36, true, (17947/125000)⟩⟩, ⟨.polynomial 18, [66, 22, 58, 21, 63, 72, 33], ⟨257, true, (50503/250000)⟩⟩, ⟨.polynomial 66, [66, 68, 61, 15, 12, 69, 41], ⟨146, true, (160073/1000000)⟩⟩, ⟨.polynomial 19, [65, 69, 62, 15, 8, 70, 42], ⟨156, true, (33559/250000)⟩⟩, ⟨.polynomial 67, [80, 34, 27, 66, 28, 63, 50], ⟨567, true, (162803/1000000)⟩⟩, ⟨.polynomial 25, [59, 25, 17, 68, 18, 66, 43], ⟨379, true, (4039/31250)⟩⟩, ⟨.polynomial 26, [86, 15, 31, 83, 14, 32, 48], ⟨246, true, (2576/15625)⟩⟩, ⟨.polynomial 72, [69, 78, 77, 70, 22, 63, 48], ⟨147, true, (152661/1000000)⟩⟩]
def state53 : List Endpoint := [⟨147, true, (152661/1000000)⟩, ⟨246, true, (2576/15625)⟩, ⟨379, true, (4039/31250)⟩, ⟨567, true, (162803/1000000)⟩, ⟨156, true, (33559/250000)⟩, ⟨146, true, (160073/1000000)⟩, ⟨257, true, (50503/250000)⟩, ⟨36, true, (17947/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [27, 79, 20, 71, 22, 64, 49], ⟨479, true, (5549/50000)⟩⟩, ⟨.polynomial 28, [69, 31, 27, 68, 12, 5, 56], ⟨168, true, (66959/500000)⟩⟩, ⟨.polynomial 71, [16, 59, 80, 68, 25, 60, 39], ⟨278, true, (131519/1000000)⟩⟩, ⟨.polynomial 69, [53, 13, 61], ⟨57, false, (323283/500000)⟩⟩, ⟨.polynomial 35, [34, 19, 2], ⟨18, true, (25613/62500)⟩⟩, ⟨.polynomial 39, [84, 2, 65], ⟨248, true, (317519/1000000)⟩⟩, ⟨.polynomial 41, [12, 3, 64], ⟨258, true, (426531/1000000)⟩⟩, ⟨.polynomial 42, [78, 9, 6], ⟨349, true, (83307/250000)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (83307/250000)⟩, ⟨258, true, (426531/1000000)⟩, ⟨248, true, (317519/1000000)⟩, ⟨18, true, (25613/62500)⟩, ⟨57, false, (323283/500000)⟩, ⟨278, true, (131519/1000000)⟩, ⟨168, true, (66959/500000)⟩, ⟨479, true, (5549/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [28, 64], ⟨59, true, (30111/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [63, 76, 39, 16, 34, 1, 70], ⟨469, true, (17773/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 77, 40, 17, 20, 76, 67], ⟨678, true, (1549/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 45, 95, 96, 27, 5, 4], ⟨268, true, (37187/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 17, 42, 97, 101, 36, 35], ⟨236, true, (41789/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [9, 16, 44, 97, 24, 81, 79], ⟨368, true, (4009/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 81, 90, 1, 34, 41, 73], ⟨569, true, (140431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 82, 91, 2, 34, 24, 27], ⟨689, true, (21141/125000)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (21141/125000)⟩, ⟨569, true, (140431/1000000)⟩, ⟨368, true, (4009/31250)⟩, ⟨236, true, (41789/250000)⟩, ⟨268, true, (37187/200000)⟩, ⟨678, true, (1549/15625)⟩, ⟨469, true, (17773/100000)⟩, ⟨59, true, (30111/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 20, 92, 93, 95, 80, 16], ⟨467, true, (19949/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [59, 1, 91, 5, 104, 12, 100], ⟨16, true, (63311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [59, 82, 87, 89, 41, 98, 96], ⟨127, true, (385861/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [58, 76, 79, 19, 43, 42, 100], ⟨237, true, (78109/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [59, 77, 80, 20, 38, 87, 6], ⟨367, true, (128523/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [57, 10, 79, 24, 47, 36], ⟨78, true, (136291/1000000)⟩⟩, ⟨.polynomial 46, [42, 69], ⟨359, true, (194217/1000000)⟩⟩, ⟨.polynomial 47, [54, 12], ⟨58, true, (353481/500000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (353481/500000)⟩, ⟨359, true, (194217/1000000)⟩, ⟨78, true, (136291/1000000)⟩, ⟨367, true, (128523/1000000)⟩, ⟨237, true, (78109/500000)⟩, ⟨127, true, (385861/1000000)⟩, ⟨16, true, (63311/500000)⟩, ⟨467, true, (19949/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨58, true, (353481/500000)⟩, ⟨359, true, (194217/1000000)⟩, ⟨78, true, (136291/1000000)⟩, ⟨367, true, (128523/1000000)⟩, ⟨237, true, (78109/500000)⟩, ⟨127, true, (385861/1000000)⟩, ⟨16, true, (63311/500000)⟩, ⟨467, true, (19949/200000)⟩, ⟨689, true, (21141/125000)⟩, ⟨569, true, (140431/1000000)⟩, ⟨236, true, (41789/250000)⟩, ⟨268, true, (37187/200000)⟩, ⟨678, true, (1549/15625)⟩, ⟨469, true, (17773/100000)⟩, ⟨59, true, (30111/250000)⟩, ⟨258, true, (426531/1000000)⟩, ⟨168, true, (66959/500000)⟩, ⟨246, true, (2576/15625)⟩, ⟨369, true, (14151/125000)⟩, ⟨38, true, (23557/200000)⟩, ⟨68, true, (149269/1000000)⟩, ⟨456, true, (103127/500000)⟩, ⟨158, true, (200331/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨134, false, (218560193303/250000000000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨258, false, (51613180701/62500000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨124, false, (437739579009/500000000000)⟩, ⟨245, false, (66063897999/100000000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨235, false, (749093/1000000)⟩, ⟨58, false, (54741/62500)⟩, ⟨15, false, (2050317971/3125000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31439806697/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265139/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 22, 25, 32, 35, 39, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 51, [67, 64, 13], ⟨49, true, (36373/100000)⟩⟩, ⟨.polynomial 52, [7, 21, 17], ⟨18, true, (409809/1000000)⟩⟩, ⟨.polynomial 53, [6, 64, 56], ⟨234, true, (171109/500000)⟩⟩, ⟨.polynomial 54, [13, 62, 53], ⟨123, true, (88289/250000)⟩⟩, ⟨.polynomial 55, [14, 61, 22], ⟨239, true, (93341/250000)⟩⟩, ⟨.polynomial 56, [22, 62, 18], ⟨249, true, (217797/500000)⟩⟩, ⟨.polynomial 57, [66, 63, 15], ⟨259, true, (326431/1000000)⟩⟩, ⟨.polynomial 58, [18, 64, 15], ⟨289, true, (448063/1000000)⟩⟩]
def state57 : List Endpoint := [⟨289, true, (448063/1000000)⟩, ⟨259, true, (326431/1000000)⟩, ⟨249, true, (217797/500000)⟩, ⟨239, true, (93341/250000)⟩, ⟨123, true, (88289/250000)⟩, ⟨234, true, (171109/500000)⟩, ⟨18, true, (409809/1000000)⟩, ⟨49, true, (36373/100000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [62, 11, 15], ⟨346, true, (80317/250000)⟩⟩, ⟨.polynomial 60, [16, 52, 21], ⟨468, true, (291881/1000000)⟩⟩, ⟨.polynomial 2, [81, 10, 80, 29, 49], ⟨28, true, (112979/1000000)⟩⟩, ⟨.polynomial 6, [8, 64, 7, 67, 36], ⟨235, true, (320279/1000000)⟩⟩, ⟨.polynomial 61, [68, 62, 3, 65, 37], ⟨356, true, (224547/1000000)⟩⟩, ⟨.polynomial 62, [13, 58, 27, 59, 50], ⟨589, true, (58257/500000)⟩⟩, ⟨.polynomial 13, [12, 56, 79, 36, 49], ⟨189, true, (114881/1000000)⟩⟩, ⟨.polynomial 63, [78, 1, 7, 66, 42], ⟨389, true, (164499/1000000)⟩⟩]
def state58 : List Endpoint := [⟨389, true, (164499/1000000)⟩, ⟨189, true, (114881/1000000)⟩, ⟨589, true, (58257/500000)⟩, ⟨356, true, (224547/1000000)⟩, ⟨235, true, (320279/1000000)⟩, ⟨28, true, (112979/1000000)⟩, ⟨468, true, (291881/1000000)⟩, ⟨346, true, (80317/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 65, [13, 22, 71, 84, 12, 83, 45], ⟨36, true, (143583/1000000)⟩⟩, ⟨.polynomial 18, [73, 22, 65, 21, 70, 79, 42], ⟨257, true, (202023/1000000)⟩⟩, ⟨.polynomial 66, [73, 75, 68, 12, 9, 76, 49], ⟨146, true, (80041/500000)⟩⟩, ⟨.polynomial 19, [72, 76, 69, 12, 6, 77, 50], ⟨156, true, (67119/500000)⟩⟩, ⟨.polynomial 25, [65, 24, 13, 74, 14, 72, 50], ⟨379, true, (129263/1000000)⟩⟩, ⟨.polynomial 26, [91, 11, 36, 88, 10, 42, 55], ⟨246, true, (20609/125000)⟩⟩, ⟨.polynomial 72, [75, 84, 83, 76, 18, 69, 55], ⟨147, true, (30533/200000)⟩⟩, ⟨.polynomial 68, [24, 85, 16, 77, 18, 70, 56], ⟨479, true, (110991/1000000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (110991/1000000)⟩, ⟨147, true, (30533/200000)⟩, ⟨246, true, (20609/125000)⟩, ⟨379, true, (129263/1000000)⟩, ⟨156, true, (67119/500000)⟩, ⟨146, true, (80041/500000)⟩, ⟨257, true, (202023/1000000)⟩, ⟨36, true, (143583/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨479, true, (110991/1000000)⟩, ⟨147, true, (30533/200000)⟩, ⟨246, true, (20609/125000)⟩, ⟨379, true, (129263/1000000)⟩, ⟨156, true, (67119/500000)⟩, ⟨146, true, (80041/500000)⟩, ⟨257, true, (202023/1000000)⟩, ⟨36, true, (143583/1000000)⟩, ⟨389, true, (164499/1000000)⟩, ⟨189, true, (114881/1000000)⟩, ⟨235, true, (320279/1000000)⟩, ⟨28, true, (112979/1000000)⟩, ⟨289, true, (448063/1000000)⟩, ⟨259, true, (326431/1000000)⟩, ⟨123, true, (88289/250000)⟩, ⟨234, true, (171109/500000)⟩, ⟨49, true, (36373/100000)⟩, ⟨58, true, (353481/500000)⟩, ⟨359, true, (194217/1000000)⟩, ⟨78, true, (136291/1000000)⟩, ⟨367, true, (128523/1000000)⟩, ⟨16, true, (63311/500000)⟩, ⟨38, true, (23557/200000)⟩, ⟨68, true, (149269/1000000)⟩, ⟨456, true, (103127/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨148, false, (374623562509/500000000000)⟩, ⟨289, false, (876283/1000000)⟩, ⟨125, false, (51405661771/62500000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (165105519513/250000000000)⟩, ⟨13, false, (2050317971/3125000000)⟩, ⟨35, false, (87281/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2164076431/6250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 23, 24, 25, 26, 27, 30, 43, 44, 45, 47, 48, 50, 52, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 95] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 28, [43, 21, 17, 42, 22, 4, 34], ⟨168, true, (133919/1000000)⟩⟩, ⟨.polynomial 71, [11, 36, 52, 42, 15, 37, 26], ⟨278, true, (65763/500000)⟩⟩, ⟨.polynomial 35, [23, 25, 1], ⟨18, true, (40981/100000)⟩⟩, ⟨.polynomial 39, [55, 1, 41], ⟨248, true, (158763/500000)⟩⟩, ⟨.polynomial 41, [10, 2, 40], ⟨258, true, (426549/1000000)⟩⟩, ⟨.polynomial 42, [50, 8, 5], ⟨349, true, (166627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [39, 48, 27, 13, 22, 0, 45], ⟨469, true, (177741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [39, 31, 62, 63, 18, 3, 2], ⟨268, true, (185939/1000000)⟩⟩]
def state60 : List Endpoint := [⟨268, true, (185939/1000000)⟩, ⟨469, true, (177741/1000000)⟩, ⟨349, true, (166627/500000)⟩, ⟨258, true, (426549/1000000)⟩, ⟨248, true, (158763/500000)⟩, ⟨18, true, (40981/100000)⟩, ⟨278, true, (65763/500000)⟩, ⟨168, true, (133919/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [39, 13, 29, 64, 66, 23, 22], ⟨236, true, (33433/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [39, 51, 58, 0, 22, 27, 46], ⟨569, true, (28087/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [40, 52, 59, 1, 22, 18, 19], ⟨689, true, (169141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [39, 15, 60, 61, 63, 51, 12], ⟨467, true, (49873/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [39, 1, 59, 4, 69, 9, 66], ⟨16, true, (126623/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 48, 51, 14, 28, 27, 66], ⟨237, true, (6249/40000)⟩⟩, ⟨.polynomial 46, [27, 43], ⟨359, true, (7769/40000)⟩⟩, ⟨.polynomial 53, [1, 67, 60], ⟨234, true, (13689/40000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (13689/40000)⟩, ⟨359, true, (7769/40000)⟩, ⟨237, true, (6249/40000)⟩, ⟨16, true, (126623/1000000)⟩, ⟨467, true, (49873/500000)⟩, ⟨689, true, (169141/1000000)⟩, ⟨569, true, (28087/200000)⟩, ⟨236, true, (33433/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨234, true, (13689/40000)⟩, ⟨359, true, (7769/40000)⟩, ⟨16, true, (126623/1000000)⟩, ⟨467, true, (49873/500000)⟩, ⟨569, true, (28087/200000)⟩, ⟨236, true, (33433/200000)⟩, ⟨469, true, (177741/1000000)⟩, ⟨246, true, (20609/125000)⟩, ⟨58, true, (353481/500000)⟩, ⟨78, true, (136291/1000000)⟩, ⟨367, true, (128523/1000000)⟩, ⟨239, false, (749093/1000000)⟩, ⟨123, false, (41006099913/62500000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1065131741/2000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 3, 4, 6, 7, 9, 18, 33, 35, 36, 45, 46, 47, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 72, 74] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 54, [5, 23, 16], ⟨123, true, (70633/200000)⟩⟩, ⟨.polynomial 56, [8, 22, 7], ⟨249, true, (435613/1000000)⟩⟩, ⟨.polynomial 57, [26, 23, 6], ⟨259, true, (65287/200000)⟩⟩, ⟨.polynomial 59, [22, 13, 6], ⟨346, true, (321269/1000000)⟩⟩, ⟨.polynomial 66, [24, 25, 20, 2, 0, 26, 15], ⟨146, true, (32017/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [18, 0, 7, 31, 32, 5, 4], ⟨236, true, (167167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [18, 22, 29, 0, 3, 7, 20], ⟨569, true, (140437/1000000)⟩⟩, ⟨.polynomial 57, [31, 28, 0], ⟨259, true, (326437/1000000)⟩⟩]
def state62 : List Endpoint := [⟨259, true, (326437/1000000)⟩, ⟨569, true, (140437/1000000)⟩, ⟨236, true, (167167/1000000)⟩, ⟨146, true, (32017/200000)⟩, ⟨346, true, (321269/1000000)⟩, ⟨259, true, (65287/200000)⟩, ⟨249, true, (435613/1000000)⟩, ⟨123, true, (70633/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-353481/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-326437/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-136291/1000000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (353481/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((353481/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (326437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((326437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (136291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((136291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation19.terms (by simpa [CoordinateRelation19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124259/1000000),(27411/62500)), ((123749/1000000),(46699/100000)), ((265259/500000),(436091/500000)), ((106107/200000),(436091/500000)), ((265259/500000),(436091/500000)), ((548079/1000000),(875741/1000000)), ((216749/1000000),(14437/31250)), ((19081/62500),(551503/1000000)), ((15587/25000),(218919/250000)), ((65133/250000),(642389/1000000)), ((20237/25000),1), ((124259/1000000),(221219/500000)), ((123749/1000000),(272923/500000)), ((718671/1000000),1)]

def box0 : Box := [((7759/62500),(439257/1000000)), ((123717/1000000),(467479/1000000)), ((265139/500000),(87247/100000)), ((53041/100000),(87281/100000)), ((265139/500000),(87281/100000)), ((10953/20000),(54741/62500)), ((5417/25000),(231211/500000)), ((152523/500000),(275871/500000)), ((623217/1000000),(218977/250000)), ((259963/1000000),(643657/1000000)), ((404639/500000),1), ((7759/62500),(88529/200000)), ((123717/1000000),(546373/1000000)), ((89759/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(88529/200000)⟩, ⟨1,12,false,(546373/1000000)⟩, ⟨2,2,false,(87247/100000)⟩, ⟨2,10,true,(404639/500000)⟩, ⟨3,13,true,(89759/125000)⟩, ⟨4,5,true,(10953/20000)⟩, ⟨4,6,false,(231211/500000)⟩, ⟨4,7,false,(275871/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((7759/62500),(219459/500000)), ((123717/1000000),(467479/1000000)), ((265139/500000),(87247/100000)), ((53041/100000),(87281/100000)), ((265139/500000),(87247/100000)), ((10953/20000),(54741/62500)), ((216717/1000000),(231211/500000)), ((305173/1000000),(275871/500000)), ((311639/500000),(43789/50000)), ((52087/200000),(642953/1000000)), ((404639/500000),1), ((7759/62500),(88529/200000)), ((123717/1000000),(546373/1000000)), ((89759/125000),1)]
def cutGroup1 : List Cut := [⟨5,8,false,(43789/50000)⟩, ⟨6,9,true,(52087/200000)⟩, ⟨7,0,false,(219459/500000)⟩, ⟨7,7,true,(305173/1000000)⟩, ⟨8,9,false,(642953/1000000)⟩, ⟨9,6,true,(216717/1000000)⟩, ⟨10,8,true,(311639/500000)⟩, ⟨11,4,false,(87247/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62103/500000),(219459/500000)), ((61869/500000),(233607/500000)), ((265139/500000),(87247/100000)), ((53041/100000),(87247/100000)), ((53041/100000),(87247/100000)), ((10953/20000),(437897/500000)), ((216717/1000000),(231211/500000)), ((305173/1000000),(275871/500000)), ((311639/500000),(43789/50000)), ((52087/200000),(642953/1000000)), ((404639/500000),1), ((62103/500000),(88529/200000)), ((61869/500000),(546373/1000000)), ((89759/125000),1)]
def cutGroup2 : List Cut := [⟨12,0,true,(62103/500000)⟩, ⟨13,11,true,(62103/500000)⟩, ⟨14,5,false,(437897/500000)⟩, ⟨15,12,true,(61869/500000)⟩, ⟨16,1,true,(61869/500000)⟩, ⟨17,3,false,(87247/100000)⟩, ⟨17,4,true,(53041/100000)⟩, ⟨18,1,false,(233607/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62103/500000),(219459/500000)), ((61869/500000),(233607/500000)), ((53041/100000),(872283/1000000)), ((6631/12500),(87247/100000)), ((53041/100000),(87247/100000)), ((547919/1000000),(437897/500000)), ((216717/1000000),(231211/500000)), ((305173/1000000),(275871/500000)), ((311639/500000),(43789/50000)), ((52087/200000),(642953/1000000)), ((80941/100000),1), ((62103/500000),(442511/1000000)), ((61869/500000),(546033/1000000)), ((359199/500000),1)]
def cutGroup3 : List Cut := [⟨18,3,true,(6631/12500)⟩, ⟨19,2,true,(53041/100000)⟩, ⟨0,11,false,(442511/1000000)⟩, ⟨1,12,false,(546033/1000000)⟩, ⟨2,2,false,(872283/1000000)⟩, ⟨2,10,true,(80941/100000)⟩, ⟨3,13,true,(359199/500000)⟩, ⟨4,5,true,(547919/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62103/500000),(219349/500000)), ((61869/500000),(233607/500000)), ((53041/100000),(872283/1000000)), ((6631/12500),(87247/100000)), ((53041/100000),(87247/100000)), ((547919/1000000),(437897/500000)), ((108369/500000),(92429/200000)), ((76313/250000),(137897/250000)), ((311639/500000),(875713/1000000)), ((260497/1000000),(642589/1000000)), ((80941/100000),1), ((62103/500000),(442511/1000000)), ((61869/500000),(546033/1000000)), ((359199/500000),1)]
def cutGroup4 : List Cut := [⟨4,6,false,(92429/200000)⟩, ⟨4,7,false,(137897/250000)⟩, ⟨5,8,false,(875713/1000000)⟩, ⟨6,9,true,(260497/1000000)⟩, ⟨7,0,false,(219349/500000)⟩, ⟨7,7,true,(76313/250000)⟩, ⟨8,9,false,(642589/1000000)⟩, ⟨9,6,true,(108369/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124241/1000000),(219349/500000)), ((123749/1000000),(233607/500000)), ((53041/100000),(872283/1000000)), ((6631/12500),(872283/1000000)), ((53041/100000),(872283/1000000)), ((547919/1000000),(875759/1000000)), ((108369/500000),(92429/200000)), ((76313/250000),(137897/250000)), ((62341/100000),(875713/1000000)), ((260497/1000000),(642589/1000000)), ((80941/100000),1), ((124241/1000000),(442511/1000000)), ((123749/1000000),(546033/1000000)), ((359199/500000),1)]
def cutGroup5 : List Cut := [⟨10,8,true,(62341/100000)⟩, ⟨11,4,false,(872283/1000000)⟩, ⟨12,0,true,(124241/1000000)⟩, ⟨13,11,true,(124241/1000000)⟩, ⟨14,5,false,(875759/1000000)⟩, ⟨15,12,true,(123749/1000000)⟩, ⟨16,1,true,(123749/1000000)⟩, ⟨17,3,false,(872283/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124241/1000000),(219349/500000)), ((123749/1000000),(116767/250000)), ((6631/12500),(436091/500000)), ((265259/500000),(872283/1000000)), ((6631/12500),(872283/1000000)), ((547919/1000000),(875759/1000000)), ((108369/500000),(92429/200000)), ((76313/250000),(137897/250000)), ((62341/100000),(875713/1000000)), ((260497/1000000),(642589/1000000)), ((20237/25000),1), ((124241/1000000),(221219/500000)), ((123749/1000000),(272923/500000)), ((359199/500000),1)]
def cutGroup6 : List Cut := [⟨17,4,true,(6631/12500)⟩, ⟨18,1,false,(116767/250000)⟩, ⟨18,3,true,(265259/500000)⟩, ⟨19,2,true,(6631/12500)⟩, ⟨0,11,false,(221219/500000)⟩, ⟨1,12,false,(272923/500000)⟩, ⟨2,2,false,(436091/500000)⟩, ⟨2,10,true,(20237/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124241/1000000),(27411/62500)), ((123749/1000000),(116767/250000)), ((6631/12500),(436091/500000)), ((265259/500000),(872283/1000000)), ((6631/12500),(872283/1000000)), ((548079/1000000),(875759/1000000)), ((108369/500000),(14437/31250)), ((19081/62500),(551503/1000000)), ((62341/100000),(218919/250000)), ((65133/250000),(642589/1000000)), ((20237/25000),1), ((124241/1000000),(221219/500000)), ((123749/1000000),(272923/500000)), ((718671/1000000),1)]
def cutGroup7 : List Cut := [⟨3,13,true,(718671/1000000)⟩, ⟨4,5,true,(548079/1000000)⟩, ⟨4,6,false,(14437/31250)⟩, ⟨4,7,false,(551503/1000000)⟩, ⟨5,8,false,(218919/250000)⟩, ⟨6,9,true,(65133/250000)⟩, ⟨7,0,false,(27411/62500)⟩, ⟨7,7,true,(19081/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124259/1000000),(27411/62500)), ((123749/1000000),(116767/250000)), ((6631/12500),(436091/500000)), ((265259/500000),(436091/500000)), ((6631/12500),(436091/500000)), ((548079/1000000),(875741/1000000)), ((216749/1000000),(14437/31250)), ((19081/62500),(551503/1000000)), ((15587/25000),(218919/250000)), ((65133/250000),(642389/1000000)), ((20237/25000),1), ((124259/1000000),(221219/500000)), ((123749/1000000),(272923/500000)), ((718671/1000000),1)]
def cutGroup8 : List Cut := [⟨8,9,false,(642389/1000000)⟩, ⟨9,6,true,(216749/1000000)⟩, ⟨10,8,true,(15587/25000)⟩, ⟨11,4,false,(436091/500000)⟩, ⟨12,0,true,(124259/1000000)⟩, ⟨13,11,true,(124259/1000000)⟩, ⟨14,5,false,(875741/1000000)⟩, ⟨17,3,false,(436091/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,4,true,(265259/500000)⟩, ⟨18,1,false,(46699/100000)⟩, ⟨18,3,true,(106107/200000)⟩, ⟨19,2,true,(265259/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpmpmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmpm
