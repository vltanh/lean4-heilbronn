module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRmppmm

/-! The scalar contradiction of the AB/EF route Rmppmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmmm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31247994453/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((82468911329/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((17828926474987/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53706393759/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3262774917/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1234359605287/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1532953303/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-194042427/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32964821109/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-152084993307/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((42236568437/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht11 (by rfl)
  let tb22 := (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb19
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩]) ht19 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨149, false, (13762993467/27500000000)⟩, ⟨148, false, (22231030227/31250000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨134, false, (26732963609/31250000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨48, false, (351467/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85654657699/250000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (2745599993711/11000000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (13762993467/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13762993467/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (22231030227/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((22231030227/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (420730674039/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((420730674039/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (131373936519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((131373936519/250000000000))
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
    cap_seed hs (3,5,8) false (100436271/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((100436271/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (26732963609/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((26732963609/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (838905717/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((838905717/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (46036989363/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((46036989363/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (572148036833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((572148036833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (4477531292457/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((4477531292457/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (34106866491/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((34106866491/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (6768643233/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((6768643233/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (170033556087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((170033556087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (73169676921/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((73169676921/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (861709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((861709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (351467/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((351467/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (4550155286051/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4550155286051/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3148327225927/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3148327225927/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (200730297391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((200730297391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6198538955297/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6198538955297/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6212862220097/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6212862220097/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18922940851/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18922940851/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (118626063481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-118626063481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85654657699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85654657699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250917742991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250917742991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2745599993711/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2745599993711/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (19992320569/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-19992320569/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(-1,[147, 489]), (-1,[148, 479]), (1,[149, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,4,7,8⟩
def clause : Clause := [[(-1,[245, 578]), (1,[257, 458]), (-1,[258, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,4,1,7,8⟩
def clause : Clause := [[(-1,[145, 578]), (-1,[457, 158]), (1,[458, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,1,7,8,9⟩
def clause : Clause := [[(1,[157, 589]), (-1,[158, 579]), (-1,[159, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(-1,[578, 149]), (1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [[(1,[24, 169]), (-1,[246, 19]), (-1,[46, 129]), (-1,[26, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,3,4,6,8⟩
def clause : Clause := [[(1,[345, 568]), (-1,[356, 458]), (-1,[358, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(1,[357, 589]), (-1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,4,6,7,8⟩
def clause : Clause := [[(-1,[456, 578]), (-1,[457, 568]), (1,[458, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 3 1 8 9
def clause : Clause := [[(-1,[138, 479]), (1,[189, 347]), (-1,[389, 147]), (-1,[139, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 9 3 5 7 8
def clause : Clause := [[(1,[357, 489]), (-1,[578, 349]), (-1,[378, 459]), (-1,[358, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 7 3 4 6 8
def clause : Clause := [[(-1,[346, 578]), (1,[468, 357]), (-1,[368, 457]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (-1,[479, 58]), (1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (-1,[479, 258]), (1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 5 8 3 4 7 9
def clause : Clause := [[(-1,[347, 589]), (-1,[479, 358]), (1,[379, 458]), (-1,[349, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 8 4 1 7 9
def clause : Clause := [[(-1,[147, 589]), (1,[179, 458]), (-1,[479, 158]), (-1,[149, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,4,8)
def clause : Clause := [[(1,[34]), (-1,[48]), (-1,[38]), (1,[348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (1,[378]), (-1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(1,[247, 179]), (-1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨9,3,5,1,7⟩
def clause : Clause := [[(1,[359, 179]), (-1,[139, 579]), (-1,[379, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [[(-1,[128, 479]), (1,[189, 247]), (-1,[289, 147]), (-1,[129, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 8 2 4 1 9
def clause : Clause := [[(-1,[124, 589]), (-1,[149, 258]), (-1,[129, 458]), (1,[249, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 37, 34], ⟨157, false, (42437/125000)⟩⟩, ⟨.polynomial 1, [1, 35, 32], ⟨179, false, (314473/1000000)⟩⟩, ⟨.polynomial 2, [75, 65, 74, 66, 28], ⟨89, true, (150417/1000000)⟩⟩, ⟨.polynomial 3, [74, 61, 72, 65, 24], ⟨56, true, (60877/500000)⟩⟩, ⟨.polynomial 4, [61, 51, 60, 55, 18], ⟨239, true, (59897/500000)⟩⟩, ⟨.polynomial 5, [76, 47, 73, 49, 28], ⟨358, true, (77419/500000)⟩⟩, ⟨.polynomial 6, [76, 0, 74, 46, 28], ⟨138, true, (100949/500000)⟩⟩, ⟨.polynomial 7, [64, 47, 63, 51, 15], ⟨235, true, (142423/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (142423/1000000)⟩, ⟨138, true, (100949/500000)⟩, ⟨358, true, (77419/500000)⟩, ⟨239, true, (59897/500000)⟩, ⟨56, true, (60877/500000)⟩, ⟨89, true, (150417/1000000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨157, false, (42437/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 50, 62, 51, 13], ⟨234, true, (101559/1000000)⟩⟩, ⟨.polynomial 9, [0, 45, 62, 51, 18], ⟨248, true, (103529/1000000)⟩⟩, ⟨.polynomial 10, [62, 41, 61, 44, 10], ⟨247, true, (72549/500000)⟩⟩, ⟨.polynomial 11, [54, 47, 53, 49, 20], ⟨148, true, (301981/1000000)⟩⟩, ⟨.polynomial 12, [55, 43, 53, 46, 12], ⟨347, true, (140019/1000000)⟩⟩, ⟨.polynomial 13, [47, 43, 1, 44, 13], ⟨478, true, (2699/25000)⟩⟩, ⟨.polynomial 14, [85, 50, 80, 8, 23], ⟨58, true, (348351/1000000)⟩⟩, ⟨.polynomial 15, [81, 43, 0, 52, 17], ⟨57, true, (8667/62500)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (8667/62500)⟩, ⟨58, true, (348351/1000000)⟩, ⟨478, true, (2699/25000)⟩, ⟨347, true, (140019/1000000)⟩, ⟨148, true, (301981/1000000)⟩, ⟨247, true, (72549/500000)⟩, ⟨248, true, (103529/1000000)⟩, ⟨234, true, (101559/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 52, 69, 10, 25], ⟨258, true, (158179/1000000)⟩⟩, ⟨.polynomial 17, [70, 45, 0, 54, 19], ⟨257, true, (19327/200000)⟩⟩, ⟨.polynomial 18, [68, 45, 0, 47, 17], ⟨259, true, (120327/1000000)⟩⟩, ⟨.polynomial 19, [59, 55, 13, 57, 28], ⟨158, true, (2673/8000)⟩⟩, ⟨.polynomial 20, [64, 48, 14, 57, 22], ⟨357, true, (95897/1000000)⟩⟩, ⟨.polynomial 21, [61, 48, 0, 50, 20], ⟨359, true, (155861/1000000)⟩⟩, ⟨.polynomial 22, [60, 50, 59, 2, 24], ⟨157, true, (135527/1000000)⟩⟩, ⟨.polynomial 23, [3, 50, 52, 51, 22], ⟨589, true, (29251/250000)⟩⟩]
def state2 : List Endpoint := [⟨589, true, (29251/250000)⟩, ⟨157, true, (135527/1000000)⟩, ⟨359, true, (155861/1000000)⟩, ⟨357, true, (95897/1000000)⟩, ⟨158, true, (2673/8000)⟩, ⟨259, true, (120327/1000000)⟩, ⟨257, true, (19327/200000)⟩, ⟨258, true, (158179/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 57, 83, 67, 28], ⟨14, true, (176767/1000000)⟩⟩, ⟨.polynomial 25, [95, 54, 84, 65, 29], ⟨15, true, (50683/500000)⟩⟩, ⟨.polynomial 26, [82, 59, 73, 69, 40], ⟨139, true, (30331/125000)⟩⟩, ⟨.polynomial 27, [75, 60, 74, 15, 41], ⟨189, true, (187091/1000000)⟩⟩, ⟨.polynomial 28, [96, 64, 13, 70, 46], ⟨358, true, (6273/40000)⟩⟩, ⟨.polynomial 29, [97, 59, 26, 71, 47], ⟨389, true, (130637/1000000)⟩⟩, ⟨.polynomial 30, [20, 97, 60, 106, 81, 98, 53], ⟨289, true, (165237/1000000)⟩⟩, ⟨.polynomial 31, [75, 89, 67, 100, 73, 27, 37], ⟨46, true, (25177/200000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (25177/200000)⟩, ⟨289, true, (165237/1000000)⟩, ⟨389, true, (130637/1000000)⟩, ⟨358, true, (6273/40000)⟩, ⟨189, true, (187091/1000000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩, ⟨14, true, (176767/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [0, 79, 64, 107, 95, 81, 46], ⟨69, true, (20087/200000)⟩⟩, ⟨.polynomial 33, [76, 78, 66, 88, 74, 82, 37], ⟨246, true, (139163/1000000)⟩⟩, ⟨.polynomial 34, [74, 79, 63, 89, 12, 83, 38], ⟨256, true, (12163/125000)⟩⟩, ⟨.polynomial 35, [104, 4, 93, 30, 103, 80, 59], ⟨368, true, (93087/1000000)⟩⟩, ⟨.polynomial 36, [101, 14, 67, 107, 99, 15, 45], ⟨79, true, (167327/1000000)⟩⟩, ⟨.polynomial 37, [71, 15, 68, 77, 70, 16, 46], ⟨179, true, (32517/200000)⟩⟩, ⟨.polynomial 38, [20, 71, 65, 90, 19, 72, 41], ⟨279, true, (161413/1000000)⟩⟩, ⟨.polynomial 39, [18, 72, 66, 82, 17, 73, 42], ⟨379, true, (162473/1000000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (162473/1000000)⟩, ⟨279, true, (161413/1000000)⟩, ⟨179, true, (32517/200000)⟩, ⟨79, true, (167327/1000000)⟩, ⟨368, true, (93087/1000000)⟩, ⟨256, true, (12163/125000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨69, true, (20087/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [68, 73, 16, 74, 67, 28, 43], ⟨789, true, (61763/500000)⟩⟩, ⟨.polynomial 41, [112, 75, 15, 28, 111, 78, 48], ⟨47, true, (9983/100000)⟩⟩, ⟨.polynomial 42, [94, 70, 90, 79, 32, 19, 43], ⟨257, true, (121801/1000000)⟩⟩, ⟨.polynomial 43, [86, 71, 36, 80, 85, 20, 44], ⟨357, true, (106143/1000000)⟩⟩, ⟨.polynomial 44, [35, 24, 96, 15, 100, 80, 52], ⟨258, true, (222659/1000000)⟩⟩, ⟨.polynomial 45, [11, 104, 13, 92, 119, 78, 71], ⟨169, true, (53631/500000)⟩⟩, ⟨.polynomial 46, [37, 0, 89, 91, 102, 78, 60], ⟨369, true, (153353/1000000)⟩⟩, ⟨.polynomial 47, [38, 19, 99, 17, 103, 77, 55], ⟨289, true, (2373/12500)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (2373/12500)⟩, ⟨369, true, (153353/1000000)⟩, ⟨169, true, (53631/500000)⟩, ⟨258, true, (222659/1000000)⟩, ⟨357, true, (106143/1000000)⟩, ⟨257, true, (121801/1000000)⟩, ⟨47, true, (9983/100000)⟩, ⟨789, true, (61763/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨289, true, (2373/12500)⟩, ⟨369, true, (153353/1000000)⟩, ⟨169, true, (53631/500000)⟩, ⟨258, true, (222659/1000000)⟩, ⟨357, true, (106143/1000000)⟩, ⟨257, true, (121801/1000000)⟩, ⟨47, true, (9983/100000)⟩, ⟨789, true, (61763/500000)⟩, ⟨379, true, (162473/1000000)⟩, ⟨279, true, (161413/1000000)⟩, ⟨179, true, (32517/200000)⟩, ⟨79, true, (167327/1000000)⟩, ⟨368, true, (93087/1000000)⟩, ⟨256, true, (12163/125000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨69, true, (20087/200000)⟩, ⟨46, true, (25177/200000)⟩, ⟨389, true, (130637/1000000)⟩, ⟨358, true, (6273/40000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩, ⟨14, true, (176767/1000000)⟩, ⟨157, true, (135527/1000000)⟩, ⟨359, true, (155861/1000000)⟩, ⟨158, true, (2673/8000)⟩, ⟨259, true, (120327/1000000)⟩, ⟨57, true, (8667/62500)⟩, ⟨478, true, (2699/25000)⟩, ⟨347, true, (140019/1000000)⟩, ⟨148, true, (301981/1000000)⟩, ⟨247, true, (72549/500000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨235, true, (142423/1000000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 28, 29, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50, 51, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 82, 83, 85, 87, 88, 90, 91, 93, 94, 97, 100, 102, 103, 104, 106, 107, 108, 109, 117, 118, 119, 122, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [81, 15, 67], ⟨29, true, (57287/200000)⟩⟩, ⟨.polynomial 49, [79, 75, 13], ⟨38, true, (279087/1000000)⟩⟩, ⟨.polynomial 50, [80, 17, 3], ⟨39, true, (86697/250000)⟩⟩, ⟨.polynomial 51, [9, 29, 65], ⟨45, true, (165751/500000)⟩⟩, ⟨.polynomial 52, [10, 15, 63], ⟨49, true, (360157/1000000)⟩⟩, ⟨.polynomial 53, [35, 10, 67], ⟨245, true, (359899/1000000)⟩⟩, ⟨.polynomial 54, [36, 15, 65], ⟨249, true, (399511/1000000)⟩⟩, ⟨.polynomial 55, [76, 74, 9], ⟨129, true, (146631/500000)⟩⟩]
def state6 : List Endpoint := [⟨129, true, (146631/500000)⟩, ⟨249, true, (399511/1000000)⟩, ⟨245, true, (359899/1000000)⟩, ⟨49, true, (360157/1000000)⟩, ⟨45, true, (165751/500000)⟩, ⟨39, true, (86697/250000)⟩, ⟨38, true, (279087/1000000)⟩, ⟨29, true, (57287/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [36, 12, 70], ⟨345, true, (169581/500000)⟩⟩, ⟨.polynomial 57, [37, 17, 68], ⟨349, true, (98873/250000)⟩⟩, ⟨.polynomial 58, [72, 70, 32], ⟨145, true, (321527/1000000)⟩⟩, ⟨.polynomial 59, [71, 70, 21], ⟨149, true, (69717/200000)⟩⟩, ⟨.polynomial 60, [39, 71, 19], ⟨489, true, (162243/500000)⟩⟩, ⟨.polynomial 61, [2], ⟨134, false, (678473/1000000)⟩⟩, ⟨.polynomial 62, [5], ⟨135, false, (330419/500000)⟩⟩, ⟨.polynomial 63, [], ⟨348, false, (249/1000)⟩⟩]
def state7 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨135, false, (330419/500000)⟩, ⟨134, false, (678473/1000000)⟩, ⟨489, true, (162243/500000)⟩, ⟨149, true, (69717/200000)⟩, ⟨145, true, (321527/1000000)⟩, ⟨349, true, (98873/250000)⟩, ⟨345, true, (169581/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [71, 30, 32, 97, 15, 11], ⟨69, true, (63/625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 31, 33, 98, 15, 88, 82], ⟨368, true, (130531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [73, 32, 34, 99, 93, 10, 6], ⟨169, true, (10249/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 87, 93, 100, 40, 89, 48], ⟨146, true, (250909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 87, 3, 101, 100, 52, 43], ⟨356, true, (203623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [71, 3, 95, 99, 41, 85, 45], ⟨156, true, (49893/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [70, 84, 48, 28, 20, 87, 40], ⟨378, true, (25463/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [69, 86, 92, 95, 17, 14, 12], ⟨456, true, (13217/40000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (13217/40000)⟩, ⟨378, true, (25463/200000)⟩, ⟨156, true, (49893/250000)⟩, ⟨356, true, (203623/1000000)⟩, ⟨146, true, (250909/1000000)⟩, ⟨169, true, (10249/62500)⟩, ⟨368, true, (130531/1000000)⟩, ⟨69, true, (63/625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [65, 5, 91, 93, 79, 45, 19], ⟨46, false, (378413/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 6, 92, 94, 56, 91, 15], ⟨346, true, (52489/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [65, 88, 30, 54, 106, 22], ⟨57, true, (77881/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [66, 89, 31, 55, 24, 22, 104], ⟨79, true, (96049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [67, 90, 32, 56, 92, 17], ⟨157, true, (149001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [68, 91, 33, 57, 48, 17, 87], ⟨179, true, (42821/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [65, 87, 57, 92, 24, 33], ⟨257, true, (12877/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [66, 88, 58, 93, 24, 56, 31], ⟨279, true, (49351/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (49351/250000)⟩, ⟨257, true, (12877/100000)⟩, ⟨179, true, (42821/250000)⟩, ⟨157, true, (149001/1000000)⟩, ⟨79, true, (96049/500000)⟩, ⟨57, true, (77881/500000)⟩, ⟨346, true, (52489/250000)⟩, ⟨46, false, (378413/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, true, (49351/250000)⟩, ⟨257, true, (12877/100000)⟩, ⟨179, true, (42821/250000)⟩, ⟨157, true, (149001/1000000)⟩, ⟨79, true, (96049/500000)⟩, ⟨57, true, (77881/500000)⟩, ⟨346, true, (52489/250000)⟩, ⟨46, false, (378413/1000000)⟩, ⟨456, true, (13217/40000)⟩, ⟨378, true, (25463/200000)⟩, ⟨156, true, (49893/250000)⟩, ⟨356, true, (203623/1000000)⟩, ⟨146, true, (250909/1000000)⟩, ⟨169, true, (10249/62500)⟩, ⟨368, true, (130531/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (330419/500000)⟩, ⟨134, false, (678473/1000000)⟩, ⟨489, true, (162243/500000)⟩, ⟨349, true, (98873/250000)⟩, ⟨345, true, (169581/500000)⟩, ⟨249, true, (399511/1000000)⟩, ⟨47, true, (9983/100000)⟩, ⟨789, true, (61763/500000)⟩, ⟨256, true, (12163/125000)⟩, ⟨46, true, (25177/200000)⟩, ⟨389, true, (130637/1000000)⟩, ⟨358, true, (6273/40000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩, ⟨359, true, (155861/1000000)⟩, ⟨478, true, (2699/25000)⟩, ⟨148, true, (301981/1000000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 38, 39, 45, 48, 49, 50, 51, 52, 55, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [36, 57, 31, 62, 40, 65], ⟨347, false, (135983/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [37, 58, 32, 63, 21, 28], ⟨357, true, (54817/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [38, 59, 33, 64, 17, 41], ⟨378, false, (335213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [39, 60, 34, 65, 22, 33, 29], ⟨379, true, (97827/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [39, 6, 63, 64, 73, 25], ⟨247, true, (41873/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [40, 7, 64, 65, 71, 24], ⟨347, true, (80833/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [41, 8, 65, 66, 46, 70, 36], ⟨357, false, (26573/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [42, 9, 66, 67, 39, 25], ⟨478, true, (29103/250000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (29103/250000)⟩, ⟨357, false, (26573/125000)⟩, ⟨347, true, (80833/500000)⟩, ⟨247, true, (41873/250000)⟩, ⟨379, true, (97827/500000)⟩, ⟨378, false, (335213/1000000)⟩, ⟨357, true, (54817/500000)⟩, ⟨347, false, (135983/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [43, 10, 67, 68, 45, 66], ⟨157, false, (62583/200000)⟩⟩, ⟨.polynomial 64, [85, 34, 15], ⟨34, true, (428841/1000000)⟩⟩, ⟨.polynomial 65, [86, 83, 24], ⟨38, true, (316531/1000000)⟩⟩, ⟨.polynomial 66, [33, 16, 73], ⟨45, true, (21787/62500)⟩⟩, ⟨.polynomial 67, [34, 16, 71], ⟨49, true, (12029/31250)⟩⟩, ⟨.polynomial 68, [8, 14, 75], ⟨245, true, (194631/500000)⟩⟩, ⟨.polynomial 69, [9, 14, 73], ⟨249, true, (57237/125000)⟩⟩, ⟨.polynomial 70, [39, 83, 25], ⟨125, true, (97469/250000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (97469/250000)⟩, ⟨249, true, (57237/125000)⟩, ⟨245, true, (194631/500000)⟩, ⟨49, true, (12029/31250)⟩, ⟨45, true, (21787/62500)⟩, ⟨38, true, (316531/1000000)⟩, ⟨34, true, (428841/1000000)⟩, ⟨157, false, (62583/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 71, [84, 83, 29], ⟨129, true, (10937/31250)⟩⟩, ⟨.polynomial 72, [11, 15, 79], ⟨345, true, (3643/10000)⟩⟩, ⟨.polynomial 73, [12, 14, 77], ⟨349, true, (5629/12500)⟩⟩, ⟨.polynomial 0, [81, 79, 22], ⟨145, true, (335001/1000000)⟩⟩, ⟨.polynomial 74, [82, 12, 77], ⟨458, true, (75603/250000)⟩⟩, ⟨.polynomial 1, [81, 80, 23], ⟨149, true, (89321/250000)⟩⟩, ⟨.polynomial 75, [14, 81, 45], ⟨489, true, (166469/500000)⟩⟩, ⟨.polynomial 5, [101, 88, 12, 5, 75], ⟨358, true, (201507/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (201507/1000000)⟩, ⟨489, true, (166469/500000)⟩, ⟨149, true, (89321/250000)⟩, ⟨458, true, (75603/250000)⟩, ⟨145, true, (335001/1000000)⟩, ⟨349, true, (5629/12500)⟩, ⟨345, true, (3643/10000)⟩, ⟨129, true, (10937/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [101, 0, 13, 88, 75], ⟨138, true, (237367/1000000)⟩⟩, ⟨.polynomial 7, [58, 89, 97, 7, 42], ⟨235, true, (220619/1000000)⟩⟩, ⟨.polynomial 76, [0, 91, 96, 8, 65], ⟨234, true, (54161/500000)⟩⟩, ⟨.polynomial 77, [0, 55, 99, 8, 44], ⟨239, true, (223919/1000000)⟩⟩, ⟨.polynomial 78, [18, 7, 16, 93, 68], ⟨48, true, (12367/40000)⟩⟩, ⟨.polynomial 9, [2, 8, 15, 94, 69], ⟨248, true, (65761/500000)⟩⟩, ⟨.polynomial 10, [99, 89, 15, 90, 65], ⟨247, true, (178341/1000000)⟩⟩, ⟨.polynomial 11, [97, 10, 96, 11, 71], ⟨148, true, (166551/500000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (166551/500000)⟩, ⟨247, true, (178341/1000000)⟩, ⟨248, true, (65761/500000)⟩, ⟨48, true, (12367/40000)⟩, ⟨239, true, (223919/1000000)⟩, ⟨234, true, (54161/500000)⟩, ⟨235, true, (220619/1000000)⟩, ⟨138, true, (237367/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [98, 91, 13, 92, 67], ⟨347, true, (85927/500000)⟩⟩, ⟨.polynomial 19, [97, 12, 9, 13, 73], ⟨158, true, (80321/200000)⟩⟩, ⟨.polynomial 79, [45, 13, 10, 42, 74], ⟨568, true, (122217/500000)⟩⟩, ⟨.polynomial 20, [17, 92, 11, 97, 71], ⟨357, true, (31267/250000)⟩⟩, ⟨.polynomial 21, [100, 92, 0, 94, 27], ⟨359, true, (17777/100000)⟩⟩, ⟨.polynomial 80, [13, 93, 0, 94, 30], ⟨589, true, (165923/1000000)⟩⟩, ⟨.polynomial 22, [18, 95, 100, 4, 74], ⟨157, true, (81411/500000)⟩⟩, ⟨.polynomial 81, [47, 96, 101, 4, 75], ⟨567, true, (127069/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (127069/1000000)⟩, ⟨157, true, (81411/500000)⟩, ⟨589, true, (165923/1000000)⟩, ⟨359, true, (17777/100000)⟩, ⟨357, true, (31267/250000)⟩, ⟨568, true, (122217/500000)⟩, ⟨158, true, (80321/200000)⟩, ⟨347, true, (85927/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [117, 20, 69, 106, 56], ⟨14, true, (107109/500000)⟩⟩, ⟨.polynomial 83, [118, 9, 0, 16, 58], ⟨18, true, (105961/500000)⟩⟩, ⟨.polynomial 84, [1, 100, 116, 22, 77], ⟨15, true, (51029/500000)⟩⟩, ⟨.polynomial 26, [115, 21, 26, 109, 88], ⟨139, true, (61347/200000)⟩⟩, ⟨.polynomial 85, [11, 101, 53, 106, 37], ⟨478, true, (65439/500000)⟩⟩, ⟨.polynomial 86, [28, 101, 45, 103, 79], ⟨259, true, (4047/25000)⟩⟩, ⟨.polynomial 87, [28, 121, 26, 122, 110, 71, 63], ⟨56, true, (183629/1000000)⟩⟩, ⟨.polynomial 31, [29, 120, 26, 123, 112, 0, 54], ⟨358, true, (104491/500000)⟩⟩]
def state15 : List Endpoint := [⟨358, true, (104491/500000)⟩, ⟨56, true, (183629/1000000)⟩, ⟨259, true, (4047/25000)⟩, ⟨478, true, (65439/500000)⟩, ⟨139, true, (61347/200000)⟩, ⟨15, true, (51029/500000)⟩, ⟨18, true, (105961/500000)⟩, ⟨14, true, (107109/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨358, true, (104491/500000)⟩, ⟨56, true, (183629/1000000)⟩, ⟨259, true, (4047/25000)⟩, ⟨478, true, (65439/500000)⟩, ⟨139, true, (61347/200000)⟩, ⟨15, true, (51029/500000)⟩, ⟨18, true, (105961/500000)⟩, ⟨14, true, (107109/500000)⟩, ⟨567, true, (127069/1000000)⟩, ⟨157, true, (81411/500000)⟩, ⟨589, true, (165923/1000000)⟩, ⟨359, true, (17777/100000)⟩, ⟨357, true, (31267/250000)⟩, ⟨158, true, (80321/200000)⟩, ⟨347, true, (85927/500000)⟩, ⟨148, true, (166551/500000)⟩, ⟨247, true, (178341/1000000)⟩, ⟨248, true, (65761/500000)⟩, ⟨48, true, (12367/40000)⟩, ⟨239, true, (223919/1000000)⟩, ⟨234, true, (54161/500000)⟩, ⟨235, true, (220619/1000000)⟩, ⟨138, true, (237367/1000000)⟩, ⟨489, true, (166469/500000)⟩, ⟨149, true, (89321/250000)⟩, ⟨458, true, (75603/250000)⟩, ⟨145, true, (335001/1000000)⟩, ⟨349, true, (5629/12500)⟩, ⟨345, true, (3643/10000)⟩, ⟨129, true, (10937/31250)⟩, ⟨125, true, (97469/250000)⟩, ⟨249, true, (57237/125000)⟩, ⟨245, true, (194631/500000)⟩, ⟨49, true, (12029/31250)⟩, ⟨38, true, (316531/1000000)⟩, ⟨34, true, (428841/1000000)⟩, ⟨157, false, (62583/200000)⟩, ⟨357, false, (26573/125000)⟩, ⟨378, false, (335213/1000000)⟩, ⟨347, false, (135983/500000)⟩, ⟨346, true, (52489/250000)⟩, ⟨46, false, (378413/1000000)⟩, ⟨378, true, (25463/200000)⟩, ⟨146, true, (250909/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (330419/500000)⟩, ⟨134, false, (678473/1000000)⟩, ⟨256, true, (12163/125000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 45, 47, 54, 55, 57, 60, 63, 64, 65, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [28, 86, 25, 89, 78, 1, 53], ⟨46, true, (39369/250000)⟩⟩, ⟨.polynomial 88, [25, 90, 5, 0, 28, 89, 47], ⟨69, true, (90947/500000)⟩⟩, ⟨.polynomial 89, [80, 0, 25, 91, 29, 88, 43], ⟨389, true, (118599/500000)⟩⟩, ⟨.polynomial 90, [31, 9, 29, 37, 80, 21, 49], ⟨58, true, (97131/200000)⟩⟩, ⟨.polynomial 91, [4, 97, 0, 89, 38, 34, 68], ⟨128, true, (16039/50000)⟩⟩, ⟨.polynomial 33, [84, 85, 29, 89, 32, 86, 57], ⟨246, true, (34561/200000)⟩⟩, ⟨.polynomial 92, [19, 90, 28, 53, 6, 87, 51], ⟨268, true, (60439/500000)⟩⟩, ⟨.polynomial 93, [33, 87, 78, 1, 81, 88, 56], ⟨256, true, (27911/250000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (27911/250000)⟩, ⟨268, true, (60439/500000)⟩, ⟨246, true, (34561/200000)⟩, ⟨128, true, (16039/50000)⟩, ⟨58, true, (97131/200000)⟩, ⟨389, true, (118599/500000)⟩, ⟨69, true, (90947/500000)⟩, ⟨46, true, (39369/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 94, [32, 91, 12, 25, 35, 3, 54], ⟨289, true, (5021/15625)⟩⟩, ⟨.polynomial 35, [98, 0, 95, 28, 43, 89, 75], ⟨368, true, (142229/1000000)⟩⟩, ⟨.polynomial 95, [42, 32, 35, 95, 27, 87, 56], ⟨258, true, (352247/1000000)⟩⟩, ⟨.polynomial 40, [81, 35, 21, 84, 80, 26, 62], ⟨789, true, (30309/200000)⟩⟩, ⟨.polynomial 41, [103, 85, 17, 26, 102, 87, 57], ⟨47, true, (68071/500000)⟩⟩, ⟨.polynomial 96, [35, 85, 10, 86, 17, 16, 52], ⟨189, true, (309889/1000000)⟩⟩, ⟨.polynomial 97, [84, 41, 56, 88, 14, 86, 51], ⟨489, true, (86031/250000)⟩⟩, ⟨.polynomial 98, [50, 24, 22, 27, 105, 90, 61], ⟨57, true, (90323/500000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (90323/500000)⟩, ⟨489, true, (86031/250000)⟩, ⟨189, true, (309889/1000000)⟩, ⟨47, true, (68071/500000)⟩, ⟨789, true, (30309/200000)⟩, ⟨258, true, (352247/1000000)⟩, ⟨368, true, (142229/1000000)⟩, ⟨289, true, (5021/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [51, 86, 94, 0, 50, 91, 53], ⟨48, true, (101277/250000)⟩⟩, ⟨.polynomial 100, [37, 26, 99, 29, 102, 92, 63], ⟨257, true, (31349/200000)⟩⟩, ⟨.polynomial 101, [38, 88, 96, 0, 101, 93, 55], ⟨248, true, (31329/200000)⟩⟩, ⟨.polynomial 43, [98, 89, 41, 94, 97, 28, 56], ⟨148, true, (76531/200000)⟩⟩, ⟨.polynomial 102, [60, 90, 10, 95, 98, 28, 57], ⟨468, true, (209661/1000000)⟩⟩, ⟨.polynomial 103, [8, 31, 93, 17, 54, 91, 71], ⟨79, true, (246127/1000000)⟩⟩, ⟨.polynomial 104, [38, 32, 94, 11, 53, 92, 72], ⟨279, true, (249409/1000000)⟩⟩, ⟨.polynomial 105, [37, 33, 95, 23, 50, 93, 73], ⟨379, true, (53377/250000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (53377/250000)⟩, ⟨279, true, (249409/1000000)⟩, ⟨79, true, (246127/1000000)⟩, ⟨468, true, (209661/1000000)⟩, ⟨148, true, (76531/200000)⟩, ⟨248, true, (31329/200000)⟩, ⟨257, true, (31349/200000)⟩, ⟨48, true, (101277/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 106, [97, 34, 96, 37, 48, 94, 74], ⟨179, true, (25553/125000)⟩⟩, ⟨.polynomial 107, [104, 111, 32, 15, 115, 4, 90], ⟨168, true, (518/3125)⟩⟩, ⟨.polynomial 47, [46, 12, 108, 23, 111, 11, 72], ⟨289, true, (366429/1000000)⟩⟩, ⟨.polynomial 108, [61, 10, 71], ⟨34, true, (472639/1000000)⟩⟩, ⟨.polynomial 49, [117, 114, 18], ⟨38, true, (328229/1000000)⟩⟩, ⟨.polynomial 52, [16, 7, 101], ⟨49, true, (475269/1000000)⟩⟩, ⟨.polynomial 53, [46, 12, 105], ⟨245, true, (214043/500000)⟩⟩, ⟨.polynomial 109, [25, 112, 74], ⟨124, true, (258357/500000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (258357/500000)⟩, ⟨245, true, (214043/500000)⟩, ⟨49, true, (475269/1000000)⟩, ⟨38, true, (328229/1000000)⟩, ⟨34, true, (472639/1000000)⟩, ⟨289, true, (366429/1000000)⟩, ⟨168, true, (518/3125)⟩, ⟨179, true, (25553/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨124, true, (258357/500000)⟩, ⟨245, true, (214043/500000)⟩, ⟨49, true, (475269/1000000)⟩, ⟨38, true, (328229/1000000)⟩, ⟨34, true, (472639/1000000)⟩, ⟨289, true, (366429/1000000)⟩, ⟨168, true, (518/3125)⟩, ⟨179, true, (25553/125000)⟩, ⟨379, true, (53377/250000)⟩, ⟨279, true, (249409/1000000)⟩, ⟨148, true, (76531/200000)⟩, ⟨248, true, (31329/200000)⟩, ⟨48, true, (101277/250000)⟩, ⟨57, true, (90323/500000)⟩, ⟨189, true, (309889/1000000)⟩, ⟨47, true, (68071/500000)⟩, ⟨789, true, (30309/200000)⟩, ⟨258, true, (352247/1000000)⟩, ⟨256, true, (27911/250000)⟩, ⟨268, true, (60439/500000)⟩, ⟨246, true, (34561/200000)⟩, ⟨389, true, (118599/500000)⟩, ⟨69, true, (90947/500000)⟩, ⟨46, true, (39369/250000)⟩, ⟨358, true, (104491/500000)⟩, ⟨56, true, (183629/1000000)⟩, ⟨259, true, (4047/25000)⟩, ⟨478, true, (65439/500000)⟩, ⟨139, true, (61347/200000)⟩, ⟨15, true, (51029/500000)⟩, ⟨14, true, (107109/500000)⟩, ⟨157, true, (81411/500000)⟩, ⟨359, true, (17777/100000)⟩, ⟨357, true, (31267/250000)⟩, ⟨158, true, (80321/200000)⟩, ⟨347, true, (85927/500000)⟩, ⟨247, true, (178341/1000000)⟩, ⟨234, true, (54161/500000)⟩, ⟨235, true, (220619/1000000)⟩, ⟨129, true, (10937/31250)⟩, ⟨157, false, (62583/200000)⟩, ⟨357, false, (26573/125000)⟩, ⟨378, false, (335213/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 20, 21, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 46, 48, 52, 53, 61, 68, 69, 70, 76, 80, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [36, 9, 65], ⟨249, true, (2083/4000)⟩⟩, ⟨.polynomial 110, [75, 20, 7], ⟨128, true, (189819/500000)⟩⟩, ⟨.polynomial 56, [37, 35, 70], ⟨345, true, (194961/500000)⟩⟩, ⟨.polynomial 57, [38, 11, 68], ⟨349, true, (239181/500000)⟩⟩, ⟨.polynomial 111, [45, 46, 67], ⟨358, false, (454797/1000000)⟩⟩, ⟨.polynomial 58, [73, 71, 36], ⟨145, true, (174411/500000)⟩⟩, ⟨.polynomial 59, [72, 71, 13], ⟨149, true, (48803/125000)⟩⟩, ⟨.polynomial 60, [34, 72, 23], ⟨489, true, (375423/1000000)⟩⟩]
def state20 : List Endpoint := [⟨489, true, (375423/1000000)⟩, ⟨149, true, (48803/125000)⟩, ⟨145, true, (174411/500000)⟩, ⟨358, false, (454797/1000000)⟩, ⟨349, true, (239181/500000)⟩, ⟨345, true, (194961/500000)⟩, ⟨128, true, (189819/500000)⟩, ⟨249, true, (2083/4000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [2], ⟨134, false, (325589/500000)⟩⟩, ⟨.polynomial 62, [6], ⟨135, false, (305039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [71, 30, 33, 94, 89, 49, 3], ⟨169, true, (95869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 30, 89, 95, 41, 11, 21], ⟨146, true, (291761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [71, 85, 34, 96, 16, 49, 8], ⟨346, true, (229519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 86, 35, 97, 96, 51, 45], ⟨356, true, (979/4000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [73, 87, 36, 98, 17, 89, 35], ⟨368, true, (7781/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [71, 0, 93, 96, 44, 85, 49], ⟨156, true, (105501/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (105501/500000)⟩, ⟨368, true, (7781/50000)⟩, ⟨356, true, (979/4000)⟩, ⟨346, true, (229519/1000000)⟩, ⟨146, true, (291761/1000000)⟩, ⟨169, true, (95869/500000)⟩, ⟨135, false, (305039/500000)⟩, ⟨134, false, (325589/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [70, 84, 29, 31, 19, 87, 40], ⟨378, true, (36897/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [66, 6, 90, 91, 78, 47, 19], ⟨46, false, (70723/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [67, 7, 91, 92, 16, 23], ⟨268, true, (121269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [66, 87, 52, 54, 89, 13], ⟨157, true, (167117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,4, true⟩, [66, 83, 47, 88, 72, 31], ⟨247, false, (34483/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [67, 84, 48, 89, 22, 38], ⟨257, true, (172487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [68, 85, 49, 90, 42, 40, 3], ⟨267, true, (12729/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [69, 86, 50, 91, 22, 49, 28], ⟨279, true, (14321/50000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (14321/50000)⟩, ⟨267, true, (12729/100000)⟩, ⟨257, true, (172487/1000000)⟩, ⟨247, false, (34483/100000)⟩, ⟨157, true, (167117/1000000)⟩, ⟨268, true, (121269/1000000)⟩, ⟨46, false, (70723/200000)⟩, ⟨378, true, (36897/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (14321/50000)⟩, ⟨267, true, (12729/100000)⟩, ⟨257, true, (172487/1000000)⟩, ⟨247, false, (34483/100000)⟩, ⟨157, true, (167117/1000000)⟩, ⟨46, false, (70723/200000)⟩, ⟨378, true, (36897/250000)⟩, ⟨156, true, (105501/500000)⟩, ⟨368, true, (7781/50000)⟩, ⟨356, true, (979/4000)⟩, ⟨346, true, (229519/1000000)⟩, ⟨146, true, (291761/1000000)⟩, ⟨169, true, (95869/500000)⟩, ⟨135, false, (305039/500000)⟩, ⟨134, false, (325589/500000)⟩, ⟨489, true, (375423/1000000)⟩, ⟨149, true, (48803/125000)⟩, ⟨358, false, (454797/1000000)⟩, ⟨349, true, (239181/500000)⟩, ⟨345, true, (194961/500000)⟩, ⟨249, true, (2083/4000)⟩, ⟨124, true, (258357/500000)⟩, ⟨168, true, (518/3125)⟩, ⟨148, true, (76531/200000)⟩, ⟨248, true, (31329/200000)⟩, ⟨48, true, (101277/250000)⟩, ⟨189, true, (309889/1000000)⟩, ⟨789, true, (30309/200000)⟩, ⟨256, true, (27911/250000)⟩, ⟨246, true, (34561/200000)⟩, ⟨389, true, (118599/500000)⟩, ⟨46, true, (39369/250000)⟩, ⟨358, true, (104491/500000)⟩, ⟨56, true, (183629/1000000)⟩, ⟨478, true, (65439/500000)⟩, ⟨139, true, (61347/200000)⟩, ⟨15, true, (51029/500000)⟩, ⟨359, true, (17777/100000)⟩, ⟨157, false, (62583/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨128, false, (4477531292457/5500000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 30, 34, 35, 36, 38, 40, 42, 44, 45, 47, 48, 49, 51, 52, 53, 56, 64, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [42, 56, 34, 61, 19, 32], ⟨357, true, (4137/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [43, 57, 35, 62, 40, 18], ⟨378, false, (308777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [44, 58, 36, 63, 20, 39, 32], ⟨379, true, (5147/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [45, 59, 37, 64, 14, 10, 25], ⟨167, true, (41537/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,9, true⟩, [46, 60, 38, 65, 20, 61, 30], ⟨179, true, (41337/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [46, 0, 63, 64, 26, 25], ⟨247, true, (96393/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [47, 1, 64, 65, 71, 24], ⟨347, true, (35413/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [48, 2, 65, 66, 50, 70, 44], ⟨357, false, (208513/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, false, (208513/1000000)⟩, ⟨347, true, (35413/200000)⟩, ⟨247, true, (96393/500000)⟩, ⟨179, true, (41337/200000)⟩, ⟨167, true, (41537/200000)⟩, ⟨379, true, (5147/20000)⟩, ⟨378, false, (308777/1000000)⟩, ⟨357, true, (4137/31250)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [49, 3, 66, 67, 31, 23], ⟨478, true, (140869/1000000)⟩⟩, ⟨.polynomial 64, [83, 40, 19], ⟨34, true, (95999/200000)⟩⟩, ⟨.polynomial 112, [84, 43, 19], ⟨35, true, (521379/1000000)⟩⟩, ⟨.polynomial 65, [85, 82, 19], ⟨38, true, (17081/50000)⟩⟩, ⟨.polynomial 68, [6, 14, 73], ⟨245, true, (458273/1000000)⟩⟩, ⟨.polynomial 113, [42, 80, 24], ⟨124, true, (278783/500000)⟩⟩, ⟨.polynomial 69, [8, 14, 72], ⟨249, true, (286103/500000)⟩⟩, ⟨.polynomial 114, [82, 16, 11], ⟨127, true, (17119/40000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (17119/40000)⟩, ⟨249, true, (286103/500000)⟩, ⟨124, true, (278783/500000)⟩, ⟨245, true, (458273/1000000)⟩, ⟨38, true, (17081/50000)⟩, ⟨35, true, (521379/1000000)⟩, ⟨34, true, (95999/200000)⟩, ⟨478, true, (140869/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [83, 82, 28], ⟨129, true, (188869/500000)⟩⟩, ⟨.polynomial 72, [10, 16, 78], ⟨345, true, (402449/1000000)⟩⟩, ⟨.polynomial 73, [11, 15, 76], ⟨349, true, (105483/200000)⟩⟩, ⟨.polynomial 0, [80, 78, 23], ⟨145, true, (353117/1000000)⟩⟩, ⟨.polynomial 74, [81, 11, 76], ⟨458, true, (326869/1000000)⟩⟩, ⟨.polynomial 1, [80, 79, 16], ⟨149, true, (78537/200000)⟩⟩, ⟨.polynomial 75, [13, 80, 49], ⟨489, true, (192707/500000)⟩⟩, ⟨.polynomial 115, [93, 47, 91, 9, 68], ⟨234, true, (58689/500000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (58689/500000)⟩, ⟨489, true, (192707/500000)⟩, ⟨149, true, (78537/200000)⟩, ⟨458, true, (326869/1000000)⟩, ⟨145, true, (353117/1000000)⟩, ⟨349, true, (105483/200000)⟩, ⟨345, true, (402449/1000000)⟩, ⟨129, true, (188869/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨234, true, (58689/500000)⟩, ⟨489, true, (192707/500000)⟩, ⟨149, true, (78537/200000)⟩, ⟨458, true, (326869/1000000)⟩, ⟨145, true, (353117/1000000)⟩, ⟨349, true, (105483/200000)⟩, ⟨345, true, (402449/1000000)⟩, ⟨129, true, (188869/500000)⟩, ⟨127, true, (17119/40000)⟩, ⟨249, true, (286103/500000)⟩, ⟨124, true, (278783/500000)⟩, ⟨245, true, (458273/1000000)⟩, ⟨38, true, (17081/50000)⟩, ⟨35, true, (521379/1000000)⟩, ⟨34, true, (95999/200000)⟩, ⟨357, false, (208513/1000000)⟩, ⟨379, true, (5147/20000)⟩, ⟨378, false, (308777/1000000)⟩, ⟨279, true, (14321/50000)⟩, ⟨247, false, (34483/100000)⟩, ⟨46, false, (70723/200000)⟩, ⟨378, true, (36897/250000)⟩, ⟨146, true, (291761/1000000)⟩, ⟨135, false, (305039/500000)⟩, ⟨134, false, (325589/500000)⟩, ⟨358, false, (454797/1000000)⟩, ⟨148, true, (76531/200000)⟩, ⟨48, true, (101277/250000)⟩, ⟨256, true, (27911/250000)⟩, ⟨46, true, (39369/250000)⟩, ⟨139, true, (61347/200000)⟩, ⟨15, true, (51029/500000)⟩, ⟨157, false, (62583/200000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 24, 27, 29, 30, 35, 37, 38, 41, 47, 49, 52, 55, 59, 60, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [13, 56, 12, 6, 43], ⟨358, true, (11581/50000)⟩⟩, ⟨.polynomial 6, [68, 0, 13, 56, 43], ⟨138, true, (32591/125000)⟩⟩, ⟨.polynomial 7, [2, 57, 64, 8, 26], ⟨235, true, (32213/125000)⟩⟩, ⟨.polynomial 76, [0, 59, 63, 9, 28], ⟨234, true, (8437/62500)⟩⟩, ⟨.polynomial 77, [0, 34, 66, 9, 28], ⟨239, true, (7239/25000)⟩⟩, ⟨.polynomial 9, [1, 8, 16, 61, 41], ⟨248, true, (82721/500000)⟩⟩, ⟨.polynomial 12, [63, 56, 11, 57, 40], ⟨347, true, (186181/1000000)⟩⟩, ⟨.polynomial 19, [62, 10, 6, 11, 43], ⟨158, true, (90183/200000)⟩⟩]
def state26 : List Endpoint := [⟨158, true, (90183/200000)⟩, ⟨347, true, (186181/1000000)⟩, ⟨248, true, (82721/500000)⟩, ⟨239, true, (7239/25000)⟩, ⟨234, true, (8437/62500)⟩, ⟨235, true, (32213/125000)⟩, ⟨138, true, (32591/125000)⟩, ⟨358, true, (11581/50000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [14, 56, 7, 61, 43], ⟨357, true, (140157/1000000)⟩⟩, ⟨.polynomial 21, [64, 56, 0, 58, 41], ⟨359, true, (36451/200000)⟩⟩, ⟨.polynomial 80, [9, 57, 0, 58, 25], ⟨589, true, (92297/500000)⟩⟩, ⟨.polynomial 22, [15, 59, 64, 3, 46], ⟨157, true, (88863/500000)⟩⟩, ⟨.polynomial 82, [79, 16, 43, 69, 35], ⟨14, true, (48173/200000)⟩⟩, ⟨.polynomial 83, [80, 39, 0, 11, 37], ⟨18, true, (260391/1000000)⟩⟩, ⟨.polynomial 84, [1, 63, 78, 18, 48], ⟨15, true, (13797/125000)⟩⟩, ⟨.polynomial 116, [23, 65, 33, 66, 48], ⟨247, true, (21127/100000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (21127/100000)⟩, ⟨15, true, (13797/125000)⟩, ⟨18, true, (260391/1000000)⟩, ⟨14, true, (48173/200000)⟩, ⟨157, true, (88863/500000)⟩, ⟨589, true, (92297/500000)⟩, ⟨359, true, (36451/200000)⟩, ⟨357, true, (140157/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [9, 64, 37, 69, 31], ⟨478, true, (74433/500000)⟩⟩, ⟨.polynomial 117, [38, 64, 33, 65, 32], ⟨789, true, (2822/15625)⟩⟩, ⟨.polynomial 118, [13, 20, 25, 23, 56], ⟨139, true, (367/1000)⟩⟩, ⟨.polynomial 86, [26, 66, 37, 68, 52], ⟨259, true, (196413/1000000)⟩⟩, ⟨.polynomial 119, [1, 67, 36, 69, 53], ⟨359, true, (577/3125)⟩⟩, ⟨.polynomial 87, [27, 86, 25, 87, 76, 50, 45], ⟨56, true, (222313/1000000)⟩⟩, ⟨.polynomial 31, [28, 85, 25, 88, 78, 0, 42], ⟨358, true, (62569/250000)⟩⟩, ⟨.polynomial 31, [29, 86, 26, 89, 79, 1, 48], ⟨46, true, (48649/250000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (48649/250000)⟩, ⟨358, true, (62569/250000)⟩, ⟨56, true, (222313/1000000)⟩, ⟨359, true, (577/3125)⟩, ⟨259, true, (196413/1000000)⟩, ⟨139, true, (367/1000)⟩, ⟨789, true, (2822/15625)⟩, ⟨478, true, (74433/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [26, 90, 5, 0, 29, 89, 48], ⟨69, true, (6027/25000)⟩⟩, ⟨.polynomial 89, [81, 0, 26, 91, 30, 88, 45], ⟨389, true, (12139/40000)⟩⟩, ⟨.polynomial 120, [28, 38, 7, 53, 31, 12, 66], ⟨134, true, (243793/500000)⟩⟩, ⟨.polynomial 120, [29, 39, 8, 54, 32, 13, 51], ⟨89, true, (645227/1000000)⟩⟩, ⟨.polynomial 121, [40, 35, 2, 97, 0, 90, 69], ⟨128, true, (101923/250000)⟩⟩, ⟨.polynomial 122, [35, 88, 33, 90, 2, 57, 52], ⟨246, true, (102203/500000)⟩⟩, ⟨.polynomial 92, [22, 91, 28, 58, 7, 89, 53], ⟨268, true, (77301/500000)⟩⟩, ⟨.polynomial 94, [33, 91, 12, 25, 36, 2, 55], ⟨289, true, (47953/100000)⟩⟩]
def state29 : List Endpoint := [⟨289, true, (47953/100000)⟩, ⟨268, true, (77301/500000)⟩, ⟨246, true, (102203/500000)⟩, ⟨128, true, (101923/250000)⟩, ⟨89, true, (645227/1000000)⟩, ⟨134, true, (243793/500000)⟩, ⟨389, true, (12139/40000)⟩, ⟨69, true, (6027/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 123, [46, 90, 8, 27, 98, 41, 76], ⟨346, true, (17103/62500)⟩⟩, ⟨.polynomial 35, [99, 1, 96, 28, 45, 91, 77], ⟨368, true, (18331/100000)⟩⟩, ⟨.polynomial 124, [44, 13, 36, 31, 41, 40, 57], ⟨249, true, (583803/1000000)⟩⟩, ⟨.polynomial 125, [29, 16, 36, 97, 0, 33, 59], ⟨289, true, (3937/8000)⟩⟩, ⟨.polynomial 126, [7, 86, 0, 87, 43, 19, 55], ⟨189, true, (405751/1000000)⟩⟩, ⟨.polynomial 97, [85, 42, 58, 89, 14, 87, 52], ⟨489, true, (25793/62500)⟩⟩, ⟨.polynomial 98, [52, 26, 25, 29, 105, 91, 62], ⟨57, true, (111347/500000)⟩⟩, ⟨.polynomial 99, [53, 87, 95, 0, 51, 92, 54], ⟨48, true, (465777/1000000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (465777/1000000)⟩, ⟨57, true, (111347/500000)⟩, ⟨489, true, (25793/62500)⟩, ⟨189, true, (405751/1000000)⟩, ⟨289, true, (3937/8000)⟩, ⟨249, true, (583803/1000000)⟩, ⟨368, true, (18331/100000)⟩, ⟨346, true, (17103/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨48, true, (465777/1000000)⟩, ⟨489, true, (25793/62500)⟩, ⟨189, true, (405751/1000000)⟩, ⟨249, true, (583803/1000000)⟩, ⟨368, true, (18331/100000)⟩, ⟨346, true, (17103/62500)⟩, ⟨268, true, (77301/500000)⟩, ⟨246, true, (102203/500000)⟩, ⟨134, true, (243793/500000)⟩, ⟨389, true, (12139/40000)⟩, ⟨46, true, (48649/250000)⟩, ⟨358, true, (62569/250000)⟩, ⟨359, true, (577/3125)⟩, ⟨259, true, (196413/1000000)⟩, ⟨139, true, (367/1000)⟩, ⟨789, true, (2822/15625)⟩, ⟨478, true, (74433/500000)⟩, ⟨247, true, (21127/100000)⟩, ⟨15, true, (13797/125000)⟩, ⟨14, true, (48173/200000)⟩, ⟨157, true, (88863/500000)⟩, ⟨589, true, (92297/500000)⟩, ⟨357, true, (140157/1000000)⟩, ⟨158, true, (90183/200000)⟩, ⟨347, true, (186181/1000000)⟩, ⟨239, true, (7239/25000)⟩, ⟨234, true, (8437/62500)⟩, ⟨138, true, (32591/125000)⟩, ⟨149, true, (78537/200000)⟩, ⟨458, true, (326869/1000000)⟩, ⟨129, true, (188869/500000)⟩, ⟨124, true, (278783/500000)⟩, ⟨357, false, (208513/1000000)⟩, ⟨379, true, (5147/20000)⟩, ⟨378, false, (308777/1000000)⟩, ⟨146, true, (291761/1000000)⟩, ⟨134, false, (325589/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 2, 3, 5, 6, 7, 9, 10, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 35, 36, 38, 42, 43, 47, 50, 55, 56, 57, 62, 64, 74, 75, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 100, [26, 20, 31, 22, 59, 52, 36], ⟨257, true, (196697/1000000)⟩⟩, ⟨.polynomial 101, [27, 49, 56, 0, 59, 53, 33], ⟨248, true, (189417/1000000)⟩⟩, ⟨.polynomial 127, [33, 49, 30, 1, 32, 54, 42], ⟨157, true, (96299/500000)⟩⟩, ⟨.polynomial 43, [11, 51, 30, 55, 58, 0, 35], ⟨148, true, (419661/1000000)⟩⟩, ⟨.polynomial 44, [30, 27, 35, 15, 63, 33, 40], ⟨258, true, (447821/1000000)⟩⟩, ⟨.polynomial 128, [36, 26, 33, 0, 35, 34, 45], ⟨158, true, (117937/250000)⟩⟩, ⟨.polynomial 104, [23, 27, 56, 1, 9, 54, 44], ⟨279, true, (40091/125000)⟩⟩, ⟨.polynomial 106, [58, 28, 57, 1, 35, 55, 45], ⟨179, true, (231881/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (231881/1000000)⟩, ⟨279, true, (40091/125000)⟩, ⟨158, true, (117937/250000)⟩, ⟨258, true, (447821/1000000)⟩, ⟨148, true, (419661/1000000)⟩, ⟨157, true, (96299/500000)⟩, ⟨248, true, (189417/1000000)⟩, ⟨257, true, (196697/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [34, 10, 39, 17, 67, 9, 44], ⟨289, true, (520779/1000000)⟩⟩, ⟨.polynomial 129, [71, 19, 14], ⟨34, true, (140311/250000)⟩⟩, ⟨.polynomial 49, [72, 70, 14], ⟨38, true, (36931/100000)⟩⟩, ⟨.polynomial 109, [18, 68, 46], ⟨124, true, (589167/1000000)⟩⟩, ⟨.polynomial 54, [29, 5, 62], ⟨249, true, (312499/500000)⟩⟩, ⟨.polynomial 56, [37, 35, 65], ⟨345, true, (209669/500000)⟩⟩, ⟨.polynomial 57, [38, 47, 64], ⟨349, true, (536531/1000000)⟩⟩, ⟨.polynomial 111, [47, 49, 63], ⟨358, false, (42429/100000)⟩⟩]
def state32 : List Endpoint := [⟨358, false, (42429/100000)⟩, ⟨349, true, (536531/1000000)⟩, ⟨345, true, (209669/500000)⟩, ⟨249, true, (312499/500000)⟩, ⟨124, true, (589167/1000000)⟩, ⟨38, true, (36931/100000)⟩, ⟨34, true, (140311/250000)⟩, ⟨289, true, (520779/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [68, 67, 13], ⟨145, true, (189299/500000)⟩⟩, ⟨.polynomial 59, [68, 67, 9], ⟨149, true, (417881/1000000)⟩⟩, ⟨.polynomial 60, [34, 68, 33], ⟨489, true, (211237/500000)⟩⟩, ⟨.polynomial 61, [2], ⟨134, false, (310701/500000)⟩⟩, ⟨.polynomial 62, [6], ⟨135, false, (290331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [67, 28, 31, 85, 82, 51, 3], ⟨169, true, (217091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 28, 82, 86, 41, 10, 18], ⟨146, true, (40957/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [67, 28, 33, 85, 86, 42], ⟨16, true, (95517/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (95517/1000000)⟩, ⟨146, true, (40957/125000)⟩, ⟨169, true, (217091/1000000)⟩, ⟨135, false, (290331/500000)⟩, ⟨134, false, (310701/500000)⟩, ⟨489, true, (211237/500000)⟩, ⟨149, true, (417881/1000000)⟩, ⟨145, true, (189299/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨16, true, (95517/1000000)⟩, ⟨146, true, (40957/125000)⟩, ⟨169, true, (217091/1000000)⟩, ⟨135, false, (290331/500000)⟩, ⟨134, false, (310701/500000)⟩, ⟨489, true, (211237/500000)⟩, ⟨149, true, (417881/1000000)⟩, ⟨145, true, (189299/500000)⟩, ⟨358, false, (42429/100000)⟩, ⟨349, true, (536531/1000000)⟩, ⟨345, true, (209669/500000)⟩, ⟨249, true, (312499/500000)⟩, ⟨124, true, (589167/1000000)⟩, ⟨38, true, (36931/100000)⟩, ⟨34, true, (140311/250000)⟩, ⟨289, true, (520779/1000000)⟩, ⟨148, true, (419661/1000000)⟩, ⟨248, true, (189417/1000000)⟩, ⟨48, true, (465777/1000000)⟩, ⟨189, true, (405751/1000000)⟩, ⟨246, true, (102203/500000)⟩, ⟨134, true, (243793/500000)⟩, ⟨389, true, (12139/40000)⟩, ⟨358, true, (62569/250000)⟩, ⟨359, true, (577/3125)⟩, ⟨259, true, (196413/1000000)⟩, ⟨139, true, (367/1000)⟩, ⟨478, true, (74433/500000)⟩, ⟨15, true, (13797/125000)⟩, ⟨239, true, (7239/25000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨458, false, (420730674039/1000000000000)⟩, ⟨289, false, (46036989363/55000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 24, 26, 31, 32, 33, 35, 36, 37, 38, 40, 42, 49, 61, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [31, 38, 27, 42, 11, 25, 15], ⟨279, true, (11339/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [32, 39, 28, 43, 11, 24], ⟨357, true, (74007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [33, 40, 29, 44, 11, 26, 24], ⟨379, true, (288691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,9, true⟩, [34, 41, 30, 45, 9, 42, 22], ⟨179, true, (29243/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [34, 0, 44, 45, 16, 15], ⟨247, true, (225621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [35, 1, 45, 46, 26, 14], ⟨347, true, (38061/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [36, 2, 46, 47, 22, 11], ⟨478, true, (156489/1000000)⟩⟩, ⟨.polynomial 130, [57, 7, 50], ⟨13, true, (281517/1000000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (281517/1000000)⟩, ⟨478, true, (156489/1000000)⟩, ⟨347, true, (38061/200000)⟩, ⟨247, true, (225621/1000000)⟩, ⟨179, true, (29243/125000)⟩, ⟨379, true, (288691/1000000)⟩, ⟨357, true, (74007/500000)⟩, ⟨279, true, (11339/31250)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 113, [28, 55, 9], ⟨124, true, (312531/500000)⟩⟩, ⟨.polynomial 69, [4, 8, 49], ⟨249, true, (681469/1000000)⟩⟩, ⟨.polynomial 71, [57, 56, 12], ⟨129, true, (403091/1000000)⟩⟩, ⟨.polynomial 72, [5, 9, 53], ⟨345, true, (431319/1000000)⟩⟩, ⟨.polynomial 73, [6, 9, 52], ⟨349, true, (142999/250000)⟩⟩, ⟨.polynomial 74, [55, 6, 51], ⟨458, true, (342489/1000000)⟩⟩, ⟨.polynomial 1, [55, 54, 10], ⟨149, true, (52493/125000)⟩⟩, ⟨.polynomial 131, [63, 5, 44, 32, 47], ⟨234, true, (141241/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (141241/1000000)⟩, ⟨149, true, (52493/125000)⟩, ⟨458, true, (342489/1000000)⟩, ⟨349, true, (142999/250000)⟩, ⟨345, true, (431319/1000000)⟩, ⟨129, true, (403091/1000000)⟩, ⟨249, true, (681469/1000000)⟩, ⟨124, true, (312531/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨234, true, (141241/1000000)⟩, ⟨149, true, (52493/125000)⟩, ⟨458, true, (342489/1000000)⟩, ⟨349, true, (142999/250000)⟩, ⟨345, true, (431319/1000000)⟩, ⟨129, true, (403091/1000000)⟩, ⟨124, true, (312531/500000)⟩, ⟨13, true, (281517/1000000)⟩, ⟨135, false, (290331/500000)⟩, ⟨134, false, (310701/500000)⟩, ⟨145, true, (189299/500000)⟩, ⟨358, false, (42429/100000)⟩, ⟨38, true, (36931/100000)⟩, ⟨34, true, (140311/250000)⟩, ⟨148, true, (419661/1000000)⟩, ⟨48, true, (465777/1000000)⟩, ⟨139, true, (367/1000)⟩, ⟨15, true, (13797/125000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨89, false, (861709/1000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 19, 20, 23, 24, 29, 30, 32, 34, 42, 44, 49, 50, 51, 52, 53, 60, 61, 64, 65] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 132, [13, 23, 7, 4, 9], ⟨35, true, (622677/1000000)⟩⟩, ⟨.polynomial 5, [0, 25, 13, 5, 23], ⟨358, true, (270511/1000000)⟩⟩, ⟨.polynomial 6, [9, 0, 14, 25, 23], ⟨138, true, (144557/500000)⟩⟩, ⟨.polynomial 7, [3, 26, 29, 7, 12], ⟨235, true, (150591/500000)⟩⟩, ⟨.polynomial 76, [0, 28, 29, 8, 15], ⟨234, true, (40139/250000)⟩⟩, ⟨.polynomial 77, [0, 21, 31, 8, 14], ⟨239, true, (351641/1000000)⟩⟩, ⟨.polynomial 133, [1, 20, 12, 30, 15], ⟨248, true, (100989/500000)⟩⟩, ⟨.polynomial 134, [2, 8, 13, 10, 25], ⟨134, true, (498383/1000000)⟩⟩]
def state36 : List Endpoint := [⟨134, true, (498383/1000000)⟩, ⟨248, true, (100989/500000)⟩, ⟨239, true, (351641/1000000)⟩, ⟨234, true, (40139/250000)⟩, ⟨235, true, (150591/500000)⟩, ⟨138, true, (144557/500000)⟩, ⟨358, true, (270511/1000000)⟩, ⟨35, true, (622677/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 135, [14, 10, 1, 18, 27], ⟨148, true, (106797/250000)⟩⟩, ⟨.polynomial 82, [16, 19, 26, 1, 17], ⟨14, true, (17393/62500)⟩⟩, ⟨.polynomial 83, [17, 1, 0, 7, 19], ⟨18, true, (323007/1000000)⟩⟩, ⟨.polynomial 118, [5, 12, 16, 14, 29], ⟨139, true, (443589/1000000)⟩⟩, ⟨.polynomial 120, [13, 24, 0, 27, 15, 1, 32], ⟨134, true, (7927/12500)⟩⟩]
def state37 : List Endpoint := [⟨134, true, (7927/12500)⟩, ⟨139, true, (443589/1000000)⟩, ⟨18, true, (323007/1000000)⟩, ⟨14, true, (17393/62500)⟩, ⟨148, true, (106797/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 0) (u := 22) (low := (7927/12500)) (high := (310701/500000))
    hstate37 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmmm
