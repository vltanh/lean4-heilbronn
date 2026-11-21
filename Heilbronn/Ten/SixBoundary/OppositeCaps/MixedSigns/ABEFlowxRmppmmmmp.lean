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

/-! The scalar contradiction of the AB/EF route Rmppmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht19 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨134, false, (26732963609/31250000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (85654657699/250000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨34, true, (3945046019/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (572148036833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((572148036833/1000000000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (3148327225927/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3148327225927/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (159279417219/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((159279417219/250000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85654657699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85654657699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250917742991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250917742991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (3945046019/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3945046019/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(-1,[235, 578]), (1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (1,9,5,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 34, 31], ⟨347, false, (338317/1000000)⟩⟩, ⟨.polynomial 1, [5, 35, 22], ⟨378, false, (158091/500000)⟩⟩, ⟨.polynomial 2, [3, 33, 30], ⟨157, false, (42437/125000)⟩⟩, ⟨.polynomial 3, [3, 31, 28], ⟨179, false, (314473/1000000)⟩⟩, ⟨.polynomial 4, [66, 37, 64, 39, 19], ⟨138, true, (120911/500000)⟩⟩, ⟨.polynomial 5, [57, 42, 55, 43, 8], ⟨234, true, (101559/1000000)⟩⟩, ⟨.polynomial 6, [58, 39, 56, 41, 9], ⟨235, true, (7063/40000)⟩⟩, ⟨.polynomial 7, [71, 33, 65, 44, 6], ⟨48, true, (112321/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (112321/1000000)⟩, ⟨235, true, (7063/40000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨138, true, (120911/500000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨157, false, (42437/125000)⟩, ⟨378, false, (158091/500000)⟩, ⟨347, false, (338317/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 33, 55, 36, 8], ⟨247, true, (72549/500000)⟩⟩, ⟨.polynomial 9, [47, 35, 46, 37, 8], ⟨148, true, (156001/1000000)⟩⟩, ⟨.polynomial 10, [48, 35, 46, 38, 10], ⟨347, true, (140019/1000000)⟩⟩, ⟨.polynomial 11, [74, 32, 67, 45, 15], ⟨57, true, (144229/1000000)⟩⟩, ⟨.polynomial 12, [58, 32, 56, 35, 9], ⟨259, true, (119331/1000000)⟩⟩, ⟨.polynomial 13, [48, 34, 47, 37, 17], ⟨157, true, (69639/500000)⟩⟩, ⟨.polynomial 14, [49, 34, 48, 37, 11], ⟨359, true, (155067/1000000)⟩⟩, ⟨.polynomial 15, [77, 42, 69, 53, 17], ⟨14, true, (176767/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (176767/1000000)⟩, ⟨359, true, (155067/1000000)⟩, ⟨157, true, (69639/500000)⟩, ⟨259, true, (119331/1000000)⟩, ⟨57, true, (144229/1000000)⟩, ⟨347, true, (140019/1000000)⟩, ⟨148, true, (156001/1000000)⟩, ⟨247, true, (72549/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 39, 70, 51, 18], ⟨15, true, (50683/500000)⟩⟩, ⟨.polynomial 17, [69, 44, 58, 55, 26], ⟨139, true, (30331/125000)⟩⟩, ⟨.polynomial 18, [60, 75, 57, 2, 59, 77, 37], ⟨169, true, (99033/1000000)⟩⟩, ⟨.polynomial 19, [57, 72, 9, 80, 56, 74, 22], ⟨46, true, (19503/200000)⟩⟩, ⟨.polynomial 20, [55, 73, 44, 81, 53, 75, 23], ⟨56, true, (13897/100000)⟩⟩, ⟨.polynomial 21, [82, 64, 74, 14, 81, 66, 39], ⟨368, true, (99007/1000000)⟩⟩, ⟨.polynomial 22, [60, 61, 49, 73, 58, 64, 24], ⟨246, true, (139163/1000000)⟩⟩, ⟨.polynomial 23, [58, 62, 46, 74, 8, 65, 25], ⟨256, true, (97197/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (97197/1000000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨368, true, (99007/1000000)⟩, ⟨56, true, (13897/100000)⟩, ⟨46, true, (19503/200000)⟩, ⟨169, true, (99033/1000000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 57, 50, 87, 16, 58, 31], ⟨78, true, (158063/1000000)⟩⟩, ⟨.polynomial 25, [53, 58, 51, 60, 15, 59, 32], ⟨178, true, (40267/250000)⟩⟩, ⟨.polynomial 26, [54, 11, 51, 61, 53, 60, 33], ⟨179, true, (160903/1000000)⟩⟩, ⟨.polynomial 27, [71, 17, 48, 76, 70, 55, 28], ⟨278, true, (165797/1000000)⟩⟩, ⟨.polynomial 28, [72, 55, 48, 77, 15, 56, 29], ⟨279, true, (159307/1000000)⟩⟩, ⟨.polynomial 29, [63, 19, 50, 67, 62, 57, 30], ⟨378, true, (503/3125)⟩⟩, ⟨.polynomial 30, [64, 57, 50, 68, 15, 58, 31], ⟨379, true, (32159/200000)⟩⟩, ⟨.polynomial 31, [94, 59, 14, 20, 93, 62, 36], ⟨47, true, (9983/100000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (9983/100000)⟩, ⟨379, true, (32159/200000)⟩, ⟨378, true, (503/3125)⟩, ⟨279, true, (159307/1000000)⟩, ⟨278, true, (165797/1000000)⟩, ⟨179, true, (160903/1000000)⟩, ⟨178, true, (40267/250000)⟩, ⟨78, true, (158063/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [26, 18, 81, 66, 84, 63, 38], ⟨257, true, (50711/500000)⟩⟩, ⟨.polynomial 33, [68, 86, 16, 11, 95, 55, 48], ⟨168, true, (7599/50000)⟩⟩, ⟨.polynomial 34, [95, 87, 12], ⟨38, true, (285007/1000000)⟩⟩, ⟨.polynomial 35, [23, 10, 56], ⟨58, true, (98823/250000)⟩⟩, ⟨.polynomial 36, [27, 7, 61], ⟨249, true, (79481/200000)⟩⟩, ⟨.polynomial 37, [4, 9, 58], ⟨258, true, (360219/1000000)⟩⟩, ⟨.polynomial 38, [80, 78, 4], ⟨128, true, (16899/50000)⟩⟩, ⟨.polynomial 39, [81, 78, 20], ⟨129, true, (285033/1000000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (285033/1000000)⟩, ⟨128, true, (16899/50000)⟩, ⟨258, true, (360219/1000000)⟩, ⟨249, true, (79481/200000)⟩, ⟨58, true, (98823/250000)⟩, ⟨38, true, (285007/1000000)⟩, ⟨168, true, (7599/50000)⟩, ⟨257, true, (50711/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨129, true, (285033/1000000)⟩, ⟨128, true, (16899/50000)⟩, ⟨258, true, (360219/1000000)⟩, ⟨249, true, (79481/200000)⟩, ⟨58, true, (98823/250000)⟩, ⟨38, true, (285007/1000000)⟩, ⟨257, true, (50711/500000)⟩, ⟨47, true, (9983/100000)⟩, ⟨379, true, (32159/200000)⟩, ⟨378, true, (503/3125)⟩, ⟨179, true, (160903/1000000)⟩, ⟨178, true, (40267/250000)⟩, ⟨256, true, (97197/1000000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨56, true, (13897/100000)⟩, ⟨46, true, (19503/200000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩, ⟨157, true, (69639/500000)⟩, ⟨259, true, (119331/1000000)⟩, ⟨347, true, (140019/1000000)⟩, ⟨48, true, (112321/1000000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨138, true, (120911/500000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 16, 17, 19, 20, 22, 23, 26, 27, 29, 32, 34, 35, 36, 38, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 82, 88, 89, 90, 91, 92, 93, 94, 95, 101, 102, 103, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [20, 54, 52], ⟨345, true, (326019/1000000)⟩⟩, ⟨.polynomial 41, [21, 9, 48], ⟨349, true, (196907/500000)⟩⟩, ⟨.polynomial 42, [56, 11, 47], ⟨358, true, (4337/12500)⟩⟩, ⟨.polynomial 43, [55, 52, 21], ⟨145, true, (162639/500000)⟩⟩, ⟨.polynomial 44, [53, 51, 14], ⟨149, true, (346903/1000000)⟩⟩, ⟨.polynomial 45, [23, 50, 16], ⟨158, true, (196673/500000)⟩⟩, ⟨.polynomial 46, [75, 43], ⟨18, true, (30721/250000)⟩⟩, ⟨.polynomial 47, [71, 39], ⟨239, true, (122959/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (122959/1000000)⟩, ⟨18, true, (30721/250000)⟩, ⟨158, true, (196673/500000)⟩, ⟨149, true, (346903/1000000)⟩, ⟨145, true, (162639/500000)⟩, ⟨358, true, (4337/12500)⟩, ⟨349, true, (196907/500000)⟩, ⟨345, true, (326019/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [4], ⟨134, false, (337361/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (673981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [53, 23, 25, 81, 76, 10, 5], ⟨169, true, (3859/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [53, 23, 25, 82, 16, 73, 8], ⟨368, true, (38569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [49, 0, 77, 80, 29, 67, 6], ⟨156, true, (209193/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 2, 71, 72, 35, 70, 11], ⟨346, true, (52421/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 66, 68, 34, 6, 17, 33], ⟨279, true, (169297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [46, 67, 69, 35, 31, 10, 61], ⟨179, true, (164579/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (164579/1000000)⟩, ⟨279, true, (169297/1000000)⟩, ⟨346, true, (52421/250000)⟩, ⟨156, true, (209193/1000000)⟩, ⟨368, true, (38569/250000)⟩, ⟨169, true, (3859/25000)⟩, ⟨135, false, (673981/1000000)⟩, ⟨134, false, (337361/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [46, 61, 25, 70, 86, 20], ⟨57, true, (33153/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [47, 62, 26, 71, 48, 73], ⟨347, false, (62579/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [48, 63, 27, 72, 73, 12], ⟨157, true, (80227/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 0, 68, 71, 40, 23, 12], ⟨78, true, (164269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [47, 1, 69, 72, 80, 22, 21], ⟨278, true, (91823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [48, 2, 70, 73, 77, 18, 44], ⟨378, true, (82141/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [48, 6, 69, 71, 83, 25], ⟨247, true, (1671/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [49, 7, 70, 72, 80, 21], ⟨347, true, (80677/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (80677/500000)⟩, ⟨247, true, (1671/10000)⟩, ⟨378, true, (82141/500000)⟩, ⟨278, true, (91823/500000)⟩, ⟨78, true, (164269/1000000)⟩, ⟨157, true, (80227/500000)⟩, ⟨347, false, (62579/200000)⟩, ⟨57, true, (33153/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [50, 8, 71, 73, 51, 70], ⟨157, false, (62583/200000)⟩⟩, ⟨.polynomial 50, [93, 40, 11], ⟨34, true, (400199/1000000)⟩⟩, ⟨.polynomial 51, [94, 91, 14], ⟨38, true, (85069/250000)⟩⟩, ⟨.polynomial 52, [10, 7, 72], ⟨58, true, (211517/500000)⟩⟩, ⟨.polynomial 53, [5, 13, 75], ⟨249, true, (429397/1000000)⟩⟩, ⟨.polynomial 54, [41, 88, 16], ⟨125, true, (39939/100000)⟩⟩, ⟨.polynomial 55, [36, 9, 75], ⟨258, true, (94517/250000)⟩⟩, ⟨.polynomial 56, [90, 89, 20], ⟨129, true, (8509/25000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (8509/25000)⟩, ⟨258, true, (94517/250000)⟩, ⟨125, true, (39939/100000)⟩, ⟨249, true, (429397/1000000)⟩, ⟨58, true, (211517/500000)⟩, ⟨38, true, (85069/250000)⟩, ⟨34, true, (400199/1000000)⟩, ⟨157, false, (62583/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨129, true, (8509/25000)⟩, ⟨258, true, (94517/250000)⟩, ⟨125, true, (39939/100000)⟩, ⟨249, true, (429397/1000000)⟩, ⟨58, true, (211517/500000)⟩, ⟨38, true, (85069/250000)⟩, ⟨34, true, (400199/1000000)⟩, ⟨157, false, (62583/200000)⟩, ⟨347, true, (80677/500000)⟩, ⟨378, true, (82141/500000)⟩, ⟨157, true, (80227/500000)⟩, ⟨347, false, (62579/200000)⟩, ⟨179, true, (164579/1000000)⟩, ⟨135, false, (673981/1000000)⟩, ⟨134, false, (337361/500000)⟩, ⟨47, true, (9983/100000)⟩, ⟨379, true, (32159/200000)⟩, ⟨178, true, (40267/250000)⟩, ⟨256, true, (97197/1000000)⟩, ⟨46, true, (19503/200000)⟩, ⟨139, true, (30331/125000)⟩, ⟨15, true, (50683/500000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 16, 22, 23, 39, 40, 43, 44, 47, 48, 49, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [8, 53, 51], ⟨345, true, (173677/500000)⟩⟩, ⟨.polynomial 57, [9, 17, 47], ⟨349, true, (415149/1000000)⟩⟩, ⟨.polynomial 1, [55, 11, 46], ⟨358, true, (175141/500000)⟩⟩, ⟨.polynomial 2, [54, 51, 13], ⟨145, true, (173227/500000)⟩⟩, ⟨.polynomial 3, [52, 50, 16], ⟨149, true, (350579/1000000)⟩⟩, ⟨.polynomial 58, [15, 49, 22], ⟨158, true, (207261/500000)⟩⟩, ⟨.polynomial 4, [73, 3, 11, 60, 44], ⟨138, true, (5963/20000)⟩⟩, ⟨.polynomial 59, [29, 61, 69, 6, 21], ⟨235, true, (214839/1000000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (214839/1000000)⟩, ⟨138, true, (5963/20000)⟩, ⟨158, true, (207261/500000)⟩, ⟨149, true, (350579/1000000)⟩, ⟨145, true, (173227/500000)⟩, ⟨358, true, (175141/500000)⟩, ⟨349, true, (415149/1000000)⟩, ⟨345, true, (173677/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 60, [0, 63, 68, 7, 37], ⟨234, true, (104113/1000000)⟩⟩, ⟨.polynomial 61, [0, 29, 71, 7, 23], ⟨239, true, (209107/1000000)⟩⟩, ⟨.polynomial 7, [16, 57, 25, 65, 21], ⟨48, true, (7431/50000)⟩⟩, ⟨.polynomial 8, [70, 57, 14, 59, 36], ⟨247, true, (34609/200000)⟩⟩, ⟨.polynomial 9, [68, 59, 67, 60, 23], ⟨148, true, (42169/250000)⟩⟩, ⟨.polynomial 10, [69, 59, 11, 61, 38], ⟨347, true, (165319/1000000)⟩⟩, ⟨.polynomial 11, [82, 58, 18, 67, 43], ⟨57, true, (170903/1000000)⟩⟩, ⟨.polynomial 62, [7, 59, 16, 68, 44], ⟨257, true, (109801/1000000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (109801/1000000)⟩, ⟨57, true, (170903/1000000)⟩, ⟨347, true, (165319/1000000)⟩, ⟨148, true, (42169/250000)⟩, ⟨247, true, (34609/200000)⟩, ⟨48, true, (7431/50000)⟩, ⟨239, true, (209107/1000000)⟩, ⟨234, true, (104113/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [18, 59, 0, 61, 23], ⟨259, true, (75667/500000)⟩⟩, ⟨.polynomial 13, [71, 61, 70, 11, 46], ⟨157, true, (263/1600)⟩⟩, ⟨.polynomial 14, [72, 61, 71, 63, 25], ⟨359, true, (2103/12500)⟩⟩, ⟨.polynomial 63, [86, 15, 40, 75, 32], ⟨14, true, (107391/500000)⟩⟩, ⟨.polynomial 64, [87, 14, 41, 13, 33], ⟨18, true, (54109/250000)⟩⟩, ⟨.polynomial 65, [1, 66, 85, 17, 46], ⟨15, true, (104291/1000000)⟩⟩, ⟨.polynomial 17, [84, 17, 22, 78, 54], ⟨139, true, (59861/200000)⟩⟩, ⟨.polynomial 66, [22, 88, 19, 89, 77, 42, 37], ⟨56, true, (82001/500000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (82001/500000)⟩, ⟨139, true, (59861/200000)⟩, ⟨15, true, (104291/1000000)⟩, ⟨18, true, (54109/250000)⟩, ⟨14, true, (107391/500000)⟩, ⟨359, true, (2103/12500)⟩, ⟨157, true, (263/1600)⟩, ⟨259, true, (75667/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [23, 87, 74, 90, 79, 0, 53], ⟨46, true, (111921/1000000)⟩⟩, ⟨.polynomial 68, [20, 91, 2, 0, 23, 90, 39], ⟨69, true, (155191/1000000)⟩⟩, ⟨.polynomial 20, [80, 89, 20, 92, 23, 91, 54], ⟨56, true, (41711/250000)⟩⟩, ⟨.polynomial 22, [83, 84, 22, 88, 25, 85, 54], ⟨246, true, (167161/1000000)⟩⟩, ⟨.polynomial 69, [22, 89, 21, 46, 25, 86, 41], ⟨268, true, (148529/1000000)⟩⟩, ⟨.polynomial 70, [25, 86, 74, 1, 78, 87, 54], ⟨256, true, (112723/1000000)⟩⟩, ⟨.polynomial 25, [78, 27, 77, 84, 17, 83, 60], ⟨178, true, (4399/25000)⟩⟩, ⟨.polynomial 26, [79, 12, 77, 85, 26, 84, 61], ⟨179, true, (35187/200000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (35187/200000)⟩, ⟨178, true, (4399/25000)⟩, ⟨256, true, (112723/1000000)⟩, ⟨268, true, (148529/1000000)⟩, ⟨246, true, (167161/1000000)⟩, ⟨56, true, (41711/250000)⟩, ⟨69, true, (155191/1000000)⟩, ⟨46, true, (111921/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [85, 19, 76, 88, 29, 80, 58], ⟨378, true, (87909/500000)⟩⟩, ⟨.polynomial 30, [86, 28, 76, 89, 14, 81, 59], ⟨379, true, (87897/500000)⟩⟩, ⟨.polynomial 31, [102, 82, 12, 20, 101, 85, 47], ⟨47, true, (26609/200000)⟩⟩, ⟨.polynomial 32, [26, 17, 94, 88, 97, 86, 49], ⟨257, true, (132989/1000000)⟩⟩, ⟨.polynomial 71, [42, 5, 16, 3, 103, 83, 50], ⟨78, true, (19879/100000)⟩⟩, ⟨.polynomial 72, [29, 6, 39, 4, 99, 81, 50], ⟨278, true, (99387/500000)⟩⟩, ⟨.polynomial 73, [30, 6, 40, 4, 100, 81, 51], ⟨279, true, (198751/1000000)⟩⟩, ⟨.polynomial 35, [24, 2, 83], ⟨58, true, (462693/1000000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (462693/1000000)⟩, ⟨279, true, (198751/1000000)⟩, ⟨278, true, (99387/500000)⟩, ⟨78, true, (19879/100000)⟩, ⟨257, true, (132989/1000000)⟩, ⟨47, true, (26609/200000)⟩, ⟨379, true, (87897/500000)⟩, ⟨378, true, (87909/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨58, true, (462693/1000000)⟩, ⟨279, true, (198751/1000000)⟩, ⟨278, true, (99387/500000)⟩, ⟨257, true, (132989/1000000)⟩, ⟨47, true, (26609/200000)⟩, ⟨379, true, (87897/500000)⟩, ⟨378, true, (87909/500000)⟩, ⟨179, true, (35187/200000)⟩, ⟨178, true, (4399/25000)⟩, ⟨256, true, (112723/1000000)⟩, ⟨268, true, (148529/1000000)⟩, ⟨246, true, (167161/1000000)⟩, ⟨56, true, (41711/250000)⟩, ⟨69, true, (155191/1000000)⟩, ⟨46, true, (111921/1000000)⟩, ⟨139, true, (59861/200000)⟩, ⟨15, true, (104291/1000000)⟩, ⟨18, true, (54109/250000)⟩, ⟨14, true, (107391/500000)⟩, ⟨359, true, (2103/12500)⟩, ⟨157, true, (263/1600)⟩, ⟨259, true, (75667/500000)⟩, ⟨57, true, (170903/1000000)⟩, ⟨347, true, (165319/1000000)⟩, ⟨148, true, (42169/250000)⟩, ⟨247, true, (34609/200000)⟩, ⟨48, true, (7431/50000)⟩, ⟨239, true, (209107/1000000)⟩, ⟨234, true, (104113/1000000)⟩, ⟨235, true, (214839/1000000)⟩, ⟨129, true, (8509/25000)⟩, ⟨38, true, (85069/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 40, 45, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [25, 1, 53], ⟨249, true, (116199/250000)⟩⟩, ⟨.polynomial 40, [24, 61, 59], ⟨345, true, (351319/1000000)⟩⟩, ⟨.polynomial 41, [25, 7, 55], ⟨349, true, (434113/1000000)⟩⟩, ⟨.polynomial 42, [63, 9, 54], ⟨358, true, (180909/500000)⟩⟩, ⟨.polynomial 43, [62, 59, 24], ⟨145, true, (2803/8000)⟩⟩, ⟨.polynomial 44, [60, 58, 12], ⟨149, true, (72387/200000)⟩⟩, ⟨.polynomial 45, [26, 57, 14], ⟨158, true, (86667/200000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (5197/8000)⟩⟩]
def state14 : List Endpoint := [⟨134, false, (5197/8000)⟩, ⟨158, true, (86667/200000)⟩, ⟨149, true, (72387/200000)⟩, ⟨145, true, (2803/8000)⟩, ⟨358, true, (180909/500000)⟩, ⟨349, true, (434113/1000000)⟩, ⟨345, true, (351319/1000000)⟩, ⟨249, true, (116199/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 49, [6], ⟨135, false, (648681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 20, 23, 85, 80, 39, 3], ⟨169, true, (16937/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [58, 19, 22, 86, 41, 77, 6], ⟨368, true, (42407/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 21, 81, 87, 29, 77, 35], ⟨146, true, (117829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 76, 25, 88, 87, 41, 31], ⟨356, true, (47159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 77, 26, 89, 35, 16, 63], ⟨567, true, (11687/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 3, 84, 87, 30, 75, 7], ⟨156, true, (3401/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [57, 73, 37, 19, 46, 77, 11], ⟨378, true, (178161/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (178161/1000000)⟩, ⟨156, true, (3401/15625)⟩, ⟨567, true, (11687/100000)⟩, ⟨356, true, (47159/200000)⟩, ⟨146, true, (117829/500000)⟩, ⟨368, true, (42407/250000)⟩, ⟨169, true, (16937/100000)⟩, ⟨135, false, (648681/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 75, 81, 84, 18, 0, 24], ⟨678, true, (89967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 75, 20, 42, 47, 11, 69], ⟨179, true, (179409/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 8, 82, 83, 46, 81, 15], ⟨346, true, (108979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 77, 79, 42, 46, 18, 40], ⟨279, true, (217181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [56, 71, 4, 80, 95, 20], ⟨57, true, (178247/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [57, 72, 5, 81, 82, 14], ⟨157, true, (167859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 0, 77, 80, 48, 22, 39], ⟨78, true, (43241/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [57, 5, 76, 78, 89, 22], ⟨247, true, (179623/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (179623/1000000)⟩, ⟨78, true, (43241/200000)⟩, ⟨157, true, (167859/1000000)⟩, ⟨57, true, (178247/1000000)⟩, ⟨279, true, (217181/1000000)⟩, ⟨346, true, (108979/500000)⟩, ⟨179, true, (179409/1000000)⟩, ⟨678, true, (89967/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [58, 6, 77, 79, 87, 21], ⟨347, true, (168843/1000000)⟩⟩, ⟨.polynomial 50, [98, 39, 6], ⟨34, true, (422879/1000000)⟩⟩, ⟨.polynomial 51, [99, 96, 15], ⟨38, true, (88907/250000)⟩⟩, ⟨.polynomial 52, [6, 4, 78], ⟨58, true, (121863/250000)⟩⟩, ⟨.polynomial 53, [4, 8, 81], ⟨249, true, (122451/250000)⟩⟩, ⟨.polynomial 54, [38, 94, 14], ⟨125, true, (423387/1000000)⟩⟩, ⟨.polynomial 56, [95, 94, 20], ⟨129, true, (35537/100000)⟩⟩, ⟨.polynomial 0, [6, 91, 89], ⟨345, true, (354843/1000000)⟩⟩]
def state17 : List Endpoint := [⟨345, true, (354843/1000000)⟩, ⟨129, true, (35537/100000)⟩, ⟨125, true, (423387/1000000)⟩, ⟨249, true, (122451/250000)⟩, ⟨58, true, (121863/250000)⟩, ⟨38, true, (88907/250000)⟩, ⟨34, true, (422879/1000000)⟩, ⟨347, true, (168843/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨345, true, (354843/1000000)⟩, ⟨129, true, (35537/100000)⟩, ⟨125, true, (423387/1000000)⟩, ⟨249, true, (122451/250000)⟩, ⟨58, true, (121863/250000)⟩, ⟨38, true, (88907/250000)⟩, ⟨34, true, (422879/1000000)⟩, ⟨347, true, (168843/1000000)⟩, ⟨78, true, (43241/200000)⟩, ⟨157, true, (167859/1000000)⟩, ⟨279, true, (217181/1000000)⟩, ⟨179, true, (179409/1000000)⟩, ⟨678, true, (89967/500000)⟩, ⟨378, true, (178161/1000000)⟩, ⟨567, true, (11687/100000)⟩, ⟨356, true, (47159/200000)⟩, ⟨146, true, (117829/500000)⟩, ⟨368, true, (42407/250000)⟩, ⟨135, false, (648681/1000000)⟩, ⟨134, false, (5197/8000)⟩, ⟨379, true, (87897/500000)⟩, ⟨178, true, (4399/25000)⟩, ⟨256, true, (112723/1000000)⟩, ⟨46, true, (111921/1000000)⟩, ⟨139, true, (59861/200000)⟩, ⟨15, true, (104291/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨234, true, (104113/1000000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 23, 24, 37, 40, 41, 46, 47, 48, 51, 56, 60, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [7, 20, 48], ⟨349, true, (437637/1000000)⟩⟩, ⟨.polynomial 1, [56, 14, 47], ⟨358, true, (364161/1000000)⟩⟩, ⟨.polynomial 2, [55, 52, 11], ⟨145, true, (353859/1000000)⟩⟩, ⟨.polynomial 3, [53, 51, 14], ⟨149, true, (365409/1000000)⟩⟩, ⟨.polynomial 58, [13, 50, 25], ⟨158, true, (436819/1000000)⟩⟩, ⟨.polynomial 74, [19, 51, 17], ⟨568, true, (97451/250000)⟩⟩, ⟨.polynomial 4, [75, 4, 11, 62, 46], ⟨138, true, (155491/500000)⟩⟩, ⟨.polynomial 59, [35, 63, 71, 7, 26], ⟨235, true, (45643/200000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (45643/200000)⟩, ⟨138, true, (155491/500000)⟩, ⟨568, true, (97451/250000)⟩, ⟨158, true, (436819/1000000)⟩, ⟨149, true, (365409/1000000)⟩, ⟨145, true, (353859/1000000)⟩, ⟨358, true, (364161/1000000)⟩, ⟨349, true, (437637/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [0, 65, 70, 8, 41], ⟨234, true, (107977/1000000)⟩⟩, ⟨.polynomial 61, [0, 33, 73, 8, 28], ⟨239, true, (29713/125000)⟩⟩, ⟨.polynomial 75, [1, 37, 71, 67, 29], ⟨248, true, (49939/500000)⟩⟩, ⟨.polynomial 8, [72, 59, 14, 61, 42], ⟨247, true, (18427/100000)⟩⟩, ⟨.polynomial 10, [70, 60, 11, 62, 43], ⟨347, true, (84749/500000)⟩⟩, ⟨.polynomial 11, [83, 59, 17, 68, 46], ⟨57, true, (11427/62500)⟩⟩, ⟨.polynomial 13, [70, 60, 69, 9, 47], ⟨157, true, (21063/125000)⟩⟩, ⟨.polynomial 63, [84, 12, 40, 73, 33], ⟨14, true, (228483/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (228483/1000000)⟩, ⟨157, true, (21063/125000)⟩, ⟨57, true, (11427/62500)⟩, ⟨347, true, (84749/500000)⟩, ⟨247, true, (18427/100000)⟩, ⟨248, true, (49939/500000)⟩, ⟨239, true, (29713/125000)⟩, ⟨234, true, (107977/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [85, 11, 41, 9, 34], ⟨18, true, (1903/8000)⟩⟩, ⟨.polynomial 65, [1, 64, 83, 14, 48], ⟨15, true, (108213/1000000)⟩⟩, ⟨.polynomial 17, [82, 14, 19, 76, 53], ⟨139, true, (312301/1000000)⟩⟩, ⟨.polynomial 76, [24, 68, 27, 76, 49], ⟨48, true, (33639/200000)⟩⟩, ⟨.polynomial 77, [21, 65, 30, 67, 49], ⟨259, true, (84661/500000)⟩⟩, ⟨.polynomial 66, [21, 88, 18, 89, 77, 44, 40], ⟨56, true, (182961/1000000)⟩⟩, ⟨.polynomial 67, [22, 87, 74, 90, 79, 0, 55], ⟨46, true, (116819/1000000)⟩⟩, ⟨.polynomial 68, [19, 91, 4, 0, 22, 90, 42], ⟨69, true, (171123/1000000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (171123/1000000)⟩, ⟨46, true, (116819/1000000)⟩, ⟨56, true, (182961/1000000)⟩, ⟨259, true, (84661/500000)⟩, ⟨48, true, (33639/200000)⟩, ⟨139, true, (312301/1000000)⟩, ⟨15, true, (108213/1000000)⟩, ⟨18, true, (1903/8000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 78, [24, 84, 21, 87, 82, 46, 42], ⟨246, true, (9203/50000)⟩⟩, ⟨.polynomial 69, [20, 88, 18, 47, 23, 85, 43], ⟨268, true, (84437/500000)⟩⟩, ⟨.polynomial 70, [23, 85, 73, 1, 77, 86, 57], ⟨256, true, (2931/25000)⟩⟩, ⟨.polynomial 79, [22, 17, 20, 6, 25, 28, 45], ⟨289, true, (440743/1000000)⟩⟩, ⟨.polynomial 25, [78, 26, 77, 84, 55, 83, 62], ⟨178, true, (89211/500000)⟩⟩, ⟨.polynomial 29, [84, 56, 75, 87, 27, 79, 61], ⟨378, true, (89137/500000)⟩⟩, ⟨.polynomial 30, [85, 26, 75, 88, 56, 80, 62], ⟨379, true, (89209/500000)⟩⟩, ⟨.polynomial 31, [101, 81, 13, 18, 100, 84, 49], ⟨47, true, (139931/1000000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (139931/1000000)⟩, ⟨379, true, (89209/500000)⟩, ⟨378, true, (89137/500000)⟩, ⟨178, true, (89211/500000)⟩, ⟨289, true, (440743/1000000)⟩, ⟨256, true, (2931/25000)⟩, ⟨268, true, (84437/500000)⟩, ⟨246, true, (9203/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [23, 17, 93, 87, 96, 85, 51], ⟨257, true, (139791/1000000)⟩⟩, ⟨.polynomial 33, [89, 98, 15, 50, 102, 27, 73], ⟨168, true, (49299/250000)⟩⟩, ⟨.polynomial 71, [40, 5, 18, 4, 103, 83, 53], ⟨78, true, (54697/250000)⟩⟩, ⟨.polynomial 72, [27, 6, 37, 5, 99, 81, 53], ⟨278, true, (27391/125000)⟩⟩, ⟨.polynomial 73, [28, 47, 38, 5, 100, 81, 54], ⟨279, true, (219569/1000000)⟩⟩, ⟨.polynomial 80, [105, 15, 52], ⟨35, true, (127939/250000)⟩⟩, ⟨.polynomial 35, [24, 3, 84], ⟨58, true, (24731/50000)⟩⟩, ⟨.polynomial 81, [14, 99, 55], ⟨124, true, (256359/500000)⟩⟩]
def state22 : List Endpoint := [⟨124, true, (256359/500000)⟩, ⟨58, true, (24731/50000)⟩, ⟨35, true, (127939/250000)⟩, ⟨279, true, (219569/1000000)⟩, ⟨278, true, (27391/125000)⟩, ⟨78, true, (54697/250000)⟩, ⟨168, true, (49299/250000)⟩, ⟨257, true, (139791/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨124, true, (256359/500000)⟩, ⟨58, true, (24731/50000)⟩, ⟨35, true, (127939/250000)⟩, ⟨279, true, (219569/1000000)⟩, ⟨278, true, (27391/125000)⟩, ⟨168, true, (49299/250000)⟩, ⟨257, true, (139791/1000000)⟩, ⟨47, true, (139931/1000000)⟩, ⟨379, true, (89209/500000)⟩, ⟨378, true, (89137/500000)⟩, ⟨178, true, (89211/500000)⟩, ⟨289, true, (440743/1000000)⟩, ⟨256, true, (2931/25000)⟩, ⟨268, true, (84437/500000)⟩, ⟨246, true, (9203/50000)⟩, ⟨69, true, (171123/1000000)⟩, ⟨46, true, (116819/1000000)⟩, ⟨56, true, (182961/1000000)⟩, ⟨259, true, (84661/500000)⟩, ⟨48, true, (33639/200000)⟩, ⟨139, true, (312301/1000000)⟩, ⟨15, true, (108213/1000000)⟩, ⟨18, true, (1903/8000)⟩, ⟨14, true, (228483/1000000)⟩, ⟨157, true, (21063/125000)⟩, ⟨57, true, (11427/62500)⟩, ⟨347, true, (84749/500000)⟩, ⟨247, true, (18427/100000)⟩, ⟨248, true, (49939/500000)⟩, ⟨239, true, (29713/125000)⟩, ⟨234, true, (107977/1000000)⟩, ⟨235, true, (45643/200000)⟩, ⟨149, true, (365409/1000000)⟩, ⟨129, true, (35537/100000)⟩, ⟨38, true, (88907/250000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 41, 45, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [27, 3, 56], ⟨249, true, (496839/1000000)⟩⟩, ⟨.polynomial 38, [69, 14, 6], ⟨128, true, (45907/100000)⟩⟩, ⟨.polynomial 40, [28, 65, 63], ⟨345, true, (177749/500000)⟩⟩, ⟨.polynomial 41, [29, 11, 59], ⟨349, true, (110229/250000)⟩⟩, ⟨.polynomial 42, [67, 13, 58], ⟨358, true, (182137/500000)⟩⟩, ⟨.polynomial 43, [66, 63, 29], ⟨145, true, (44313/125000)⟩⟩, ⟨.polynomial 45, [30, 60, 16], ⟨158, true, (219963/500000)⟩⟩, ⟨.polynomial 48, [1], ⟨134, false, (80687/125000)⟩⟩]
def state23 : List Endpoint := [⟨134, false, (80687/125000)⟩, ⟨158, true, (219963/500000)⟩, ⟨145, true, (44313/125000)⟩, ⟨358, true, (182137/500000)⟩, ⟨349, true, (110229/250000)⟩, ⟨345, true, (177749/500000)⟩, ⟨128, true, (45907/100000)⟩, ⟨249, true, (496839/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [5], ⟨135, false, (322251/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [61, 23, 25, 86, 82, 42, 41], ⟨169, true, (34827/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [61, 22, 27, 87, 44, 79, 5], ⟨368, true, (87093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 24, 83, 88, 34, 11, 47], ⟨146, true, (243207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 79, 27, 89, 14, 43, 47], ⟨356, true, (121573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [62, 80, 28, 90, 38, 19, 66], ⟨567, true, (24407/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 75, 39, 21, 48, 79, 9], ⟨378, true, (183411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 77, 83, 85, 19, 0, 25], ⟨678, true, (185681/1000000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (185681/1000000)⟩, ⟨378, true, (183411/1000000)⟩, ⟨567, true, (24407/200000)⟩, ⟨356, true, (121573/500000)⟩, ⟨146, true, (243207/1000000)⟩, ⟨368, true, (87093/500000)⟩, ⟨169, true, (34827/200000)⟩, ⟨135, false, (322251/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 77, 22, 43, 49, 48, 71], ⟨179, true, (36973/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [59, 78, 80, 43, 46, 16, 35], ⟨279, true, (29943/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [59, 72, 3, 81, 20, 19], ⟨57, true, (46593/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [60, 73, 4, 82, 83, 12], ⟨157, true, (4227/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 0, 78, 81, 39, 21, 42], ⟨78, true, (47659/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [60, 4, 77, 79, 21, 20], ⟨247, true, (469/2500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 5, 78, 80, 50, 20, 33], ⟨278, true, (45993/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [62, 6, 79, 81, 89, 19], ⟨347, true, (170107/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (170107/1000000)⟩, ⟨278, true, (45993/200000)⟩, ⟨247, true, (469/2500)⟩, ⟨78, true, (47659/200000)⟩, ⟨157, true, (4227/25000)⟩, ⟨57, true, (46593/250000)⟩, ⟨279, true, (29943/125000)⟩, ⟨179, true, (36973/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (170107/1000000)⟩, ⟨278, true, (45993/200000)⟩, ⟨247, true, (469/2500)⟩, ⟨78, true, (47659/200000)⟩, ⟨157, true, (4227/25000)⟩, ⟨57, true, (46593/250000)⟩, ⟨279, true, (29943/125000)⟩, ⟨179, true, (36973/200000)⟩, ⟨678, true, (185681/1000000)⟩, ⟨378, true, (183411/1000000)⟩, ⟨567, true, (24407/200000)⟩, ⟨356, true, (121573/500000)⟩, ⟨146, true, (243207/1000000)⟩, ⟨368, true, (87093/500000)⟩, ⟨169, true, (34827/200000)⟩, ⟨135, false, (322251/500000)⟩, ⟨134, false, (80687/125000)⟩, ⟨379, true, (89209/500000)⟩, ⟨178, true, (89211/500000)⟩, ⟨256, true, (2931/25000)⟩, ⟨246, true, (9203/50000)⟩, ⟨46, true, (116819/1000000)⟩, ⟨56, true, (182961/1000000)⟩, ⟨139, true, (312301/1000000)⟩, ⟨15, true, (108213/1000000)⟩, ⟨234, true, (107977/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 34, 36, 38, 40, 41, 44, 45, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [66, 22, 11], ⟨35, true, (519107/1000000)⟩⟩, ⟨.polynomial 51, [67, 64, 14], ⟨38, true, (180093/500000)⟩⟩, ⟨.polynomial 52, [7, 5, 47], ⟨58, true, (517667/1000000)⟩⟩, ⟨.polynomial 83, [23, 62, 15], ⟨124, true, (520267/1000000)⟩⟩, ⟨.polynomial 53, [6, 10, 51], ⟨249, true, (32509/62500)⟩⟩, ⟨.polynomial 56, [64, 63, 19], ⟨129, true, (72027/200000)⟩⟩, ⟨.polynomial 0, [6, 60, 58], ⟨345, true, (356107/1000000)⟩⟩, ⟨.polynomial 57, [7, 24, 54], ⟨349, true, (17661/40000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (17661/40000)⟩, ⟨345, true, (356107/1000000)⟩, ⟨129, true, (72027/200000)⟩, ⟨249, true, (32509/62500)⟩, ⟨124, true, (520267/1000000)⟩, ⟨58, true, (517667/1000000)⟩, ⟨38, true, (180093/500000)⟩, ⟨35, true, (519107/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [62, 17, 53], ⟨358, true, (369411/1000000)⟩⟩, ⟨.polynomial 2, [61, 58, 13], ⟨145, true, (8877/25000)⟩⟩, ⟨.polynomial 3, [59, 57, 17], ⟨149, true, (74173/200000)⟩⟩, ⟨.polynomial 58, [15, 56, 29], ⟨158, true, (220251/500000)⟩⟩, ⟨.polynomial 74, [22, 57, 20], ⟨568, true, (100179/250000)⟩⟩, ⟨.polynomial 4, [80, 4, 11, 68, 52], ⟨138, true, (63031/200000)⟩⟩, ⟨.polynomial 59, [39, 69, 76, 7, 30], ⟨235, true, (233053/1000000)⟩⟩, ⟨.polynomial 60, [0, 71, 75, 8, 47], ⟨234, true, (109107/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (109107/1000000)⟩, ⟨235, true, (233053/1000000)⟩, ⟨138, true, (63031/200000)⟩, ⟨568, true, (100179/250000)⟩, ⟨158, true, (220251/500000)⟩, ⟨149, true, (74173/200000)⟩, ⟨145, true, (8877/25000)⟩, ⟨358, true, (369411/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [0, 39, 78, 8, 32], ⟨239, true, (121813/500000)⟩⟩, ⟨.polynomial 75, [1, 44, 13, 73, 33], ⟨248, true, (25867/250000)⟩⟩, ⟨.polynomial 8, [14, 65, 13, 67, 48], ⟨247, true, (193333/1000000)⟩⟩, ⟨.polynomial 10, [76, 66, 11, 68, 49], ⟨347, true, (8511/50000)⟩⟩, ⟨.polynomial 11, [19, 65, 17, 74, 52], ⟨57, true, (96001/500000)⟩⟩, ⟨.polynomial 13, [76, 66, 75, 9, 53], ⟨157, true, (84593/500000)⟩⟩, ⟨.polynomial 63, [89, 12, 46, 79, 37], ⟨14, true, (233381/1000000)⟩⟩, ⟨.polynomial 64, [90, 11, 47, 9, 38], ⟨18, true, (48721/200000)⟩⟩]
def state28 : List Endpoint := [⟨18, true, (48721/200000)⟩, ⟨14, true, (233381/1000000)⟩, ⟨157, true, (84593/500000)⟩, ⟨57, true, (96001/500000)⟩, ⟨347, true, (8511/50000)⟩, ⟨247, true, (193333/1000000)⟩, ⟨248, true, (25867/250000)⟩, ⟨239, true, (121813/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [1, 70, 88, 14, 54], ⟨15, true, (2187/20000)⟩⟩, ⟨.polynomial 17, [87, 14, 19, 82, 59], ⟨139, true, (79167/250000)⟩⟩, ⟨.polynomial 76, [24, 74, 29, 82, 55], ⟨48, true, (176033/1000000)⟩⟩, ⟨.polynomial 77, [21, 71, 33, 73, 55], ⟨259, true, (2771/15625)⟩⟩, ⟨.polynomial 66, [21, 93, 18, 94, 83, 49, 44], ⟨56, true, (188079/1000000)⟩⟩, ⟨.polynomial 67, [22, 92, 80, 95, 85, 0, 61], ⟨46, true, (118001/1000000)⟩⟩, ⟨.polynomial 68, [19, 96, 4, 0, 22, 95, 46], ⟨69, true, (87467/500000)⟩⟩, ⟨.polynomial 78, [24, 90, 21, 92, 88, 50, 46], ⟨246, true, (94469/500000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (94469/500000)⟩, ⟨69, true, (87467/500000)⟩, ⟨46, true, (118001/1000000)⟩, ⟨56, true, (188079/1000000)⟩, ⟨259, true, (2771/15625)⟩, ⟨48, true, (176033/1000000)⟩, ⟨139, true, (79167/250000)⟩, ⟨15, true, (2187/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 69, [20, 93, 18, 51, 23, 91, 47], ⟨268, true, (174197/1000000)⟩⟩, ⟨.polynomial 70, [23, 91, 79, 1, 83, 92, 63], ⟨256, true, (118373/1000000)⟩⟩, ⟨.polynomial 79, [22, 17, 20, 6, 25, 28, 49], ⟨289, true, (459651/1000000)⟩⟩, ⟨.polynomial 25, [84, 26, 83, 90, 62, 89, 68], ⟨178, true, (179353/1000000)⟩⟩, ⟨.polynomial 30, [90, 25, 80, 93, 62, 85, 67], ⟨379, true, (22423/125000)⟩⟩, ⟨.polynomial 31, [36, 86, 12, 17, 104, 89, 52], ⟨47, true, (28809/200000)⟩⟩, ⟨.polynomial 32, [22, 16, 34, 92, 100, 90, 54], ⟨257, true, (143751/1000000)⟩⟩, ⟨.polynomial 33, [94, 102, 14, 52, 106, 26, 78], ⟨168, true, (201501/1000000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (201501/1000000)⟩, ⟨257, true, (143751/1000000)⟩, ⟨47, true, (28809/200000)⟩, ⟨379, true, (22423/125000)⟩, ⟨178, true, (179353/1000000)⟩, ⟨289, true, (459651/1000000)⟩, ⟨256, true, (118373/1000000)⟩, ⟨268, true, (174197/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 80, [106, 11, 51], ⟨35, true, (20969/40000)⟩⟩, ⟨.polynomial 35, [20, 44, 86], ⟨58, true, (523297/1000000)⟩⟩, ⟨.polynomial 81, [10, 101, 54], ⟨124, true, (105029/200000)⟩⟩, ⟨.polynomial 36, [24, 49, 90], ⟨249, true, (525877/1000000)⟩⟩, ⟨.polynomial 38, [103, 11, 4], ⟨128, true, (234349/500000)⟩⟩, ⟨.polynomial 40, [25, 99, 97], ⟨345, true, (17811/50000)⟩⟩, ⟨.polynomial 41, [26, 9, 93], ⟨349, true, (110651/250000)⟩⟩, ⟨.polynomial 43, [99, 96, 25], ⟨145, true, (177593/500000)⟩⟩]
def state31 : List Endpoint := [⟨145, true, (177593/500000)⟩, ⟨349, true, (110651/250000)⟩, ⟨345, true, (17811/50000)⟩, ⟨128, true, (234349/500000)⟩, ⟨249, true, (525877/1000000)⟩, ⟨124, true, (105029/200000)⟩, ⟨58, true, (523297/1000000)⟩, ⟨35, true, (20969/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨145, true, (177593/500000)⟩, ⟨349, true, (110651/250000)⟩, ⟨345, true, (17811/50000)⟩, ⟨128, true, (234349/500000)⟩, ⟨249, true, (525877/1000000)⟩, ⟨124, true, (105029/200000)⟩, ⟨58, true, (523297/1000000)⟩, ⟨35, true, (20969/40000)⟩, ⟨257, true, (143751/1000000)⟩, ⟨47, true, (28809/200000)⟩, ⟨379, true, (22423/125000)⟩, ⟨178, true, (179353/1000000)⟩, ⟨289, true, (459651/1000000)⟩, ⟨256, true, (118373/1000000)⟩, ⟨268, true, (174197/1000000)⟩, ⟨246, true, (94469/500000)⟩, ⟨69, true, (87467/500000)⟩, ⟨46, true, (118001/1000000)⟩, ⟨56, true, (188079/1000000)⟩, ⟨259, true, (2771/15625)⟩, ⟨48, true, (176033/1000000)⟩, ⟨139, true, (79167/250000)⟩, ⟨15, true, (2187/20000)⟩, ⟨18, true, (48721/200000)⟩, ⟨14, true, (233381/1000000)⟩, ⟨157, true, (84593/500000)⟩, ⟨57, true, (96001/500000)⟩, ⟨347, true, (8511/50000)⟩, ⟨247, true, (193333/1000000)⟩, ⟨248, true, (25867/250000)⟩, ⟨239, true, (121813/500000)⟩, ⟨234, true, (109107/1000000)⟩, ⟨235, true, (233053/1000000)⟩, ⟨149, true, (74173/200000)⟩, ⟨358, true, (369411/1000000)⟩, ⟨129, true, (72027/200000)⟩, ⟨38, true, (180093/500000)⟩, ⟨278, true, (45993/200000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 42, 46, 49, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [25, 57, 11], ⟨158, true, (441539/1000000)⟩⟩, ⟨.polynomial 48, [1], ⟨134, false, (322407/500000)⟩⟩, ⟨.polynomial 49, [4], ⟨135, false, (32189/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 18, 20, 83, 79, 38, 36], ⟨169, true, (35227/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [58, 17, 22, 84, 40, 76, 38], ⟨368, true, (44023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 19, 80, 85, 29, 10, 44], ⟨146, true, (247327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 76, 22, 86, 13, 38, 44], ⟨356, true, (247111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 77, 23, 87, 33, 15, 63], ⟨567, true, (62547/500000)⟩⟩]
def state32 : List Endpoint := [⟨567, true, (62547/500000)⟩, ⟨356, true, (247111/1000000)⟩, ⟨146, true, (247327/1000000)⟩, ⟨368, true, (44023/250000)⟩, ⟨169, true, (35227/200000)⟩, ⟨135, false, (32189/50000)⟩, ⟨134, false, (322407/500000)⟩, ⟨158, true, (441539/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [57, 72, 34, 17, 44, 76, 42], ⟨378, true, (37343/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 74, 80, 82, 46, 0, 20], ⟨678, true, (188563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [57, 74, 18, 38, 84, 8, 7], ⟨137, false, (2591/5000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 75, 19, 39, 46, 44, 69], ⟨179, true, (5883/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [57, 76, 78, 39, 42, 16, 31], ⟨279, true, (250921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [57, 70, 4, 79, 20, 19], ⟨57, true, (24249/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [58, 71, 5, 80, 81, 13], ⟨157, true, (84689/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 0, 76, 79, 35, 21, 38], ⟨78, true, (31181/125000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (31181/125000)⟩, ⟨157, true, (84689/500000)⟩, ⟨57, true, (24249/125000)⟩, ⟨279, true, (250921/1000000)⟩, ⟨179, true, (5883/31250)⟩, ⟨137, false, (2591/5000)⟩, ⟨678, true, (188563/1000000)⟩, ⟨378, true, (37343/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [58, 4, 75, 77, 21, 20], ⟨247, true, (39061/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [59, 5, 76, 78, 46, 20, 29], ⟨278, true, (59381/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [60, 6, 77, 79, 87, 19], ⟨347, true, (170421/1000000)⟩⟩, ⟨.polynomial 82, [97, 37, 12], ⟨35, true, (52819/100000)⟩⟩, ⟨.polynomial 51, [98, 95, 15], ⟨38, true, (90523/250000)⟩⟩, ⟨.polynomial 52, [7, 5, 78], ⟨58, true, (13411/25000)⟩⟩, ⟨.polynomial 83, [37, 93, 16], ⟨124, true, (105853/200000)⟩⟩, ⟨.polynomial 53, [6, 10, 82], ⟨249, true, (269613/500000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (269613/500000)⟩, ⟨124, true, (105853/200000)⟩, ⟨58, true, (13411/25000)⟩, ⟨38, true, (90523/250000)⟩, ⟨35, true, (52819/100000)⟩, ⟨347, true, (170421/1000000)⟩, ⟨278, true, (59381/250000)⟩, ⟨247, true, (39061/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨249, true, (269613/500000)⟩, ⟨124, true, (105853/200000)⟩, ⟨58, true, (13411/25000)⟩, ⟨38, true, (90523/250000)⟩, ⟨35, true, (52819/100000)⟩, ⟨347, true, (170421/1000000)⟩, ⟨278, true, (59381/250000)⟩, ⟨78, true, (31181/125000)⟩, ⟨157, true, (84689/500000)⟩, ⟨279, true, (250921/1000000)⟩, ⟨179, true, (5883/31250)⟩, ⟨137, false, (2591/5000)⟩, ⟨678, true, (188563/1000000)⟩, ⟨378, true, (37343/200000)⟩, ⟨567, true, (62547/500000)⟩, ⟨356, true, (247111/1000000)⟩, ⟨146, true, (247327/1000000)⟩, ⟨169, true, (35227/200000)⟩, ⟨135, false, (32189/50000)⟩, ⟨134, false, (322407/500000)⟩, ⟨257, true, (143751/1000000)⟩, ⟨379, true, (22423/125000)⟩, ⟨178, true, (179353/1000000)⟩, ⟨289, true, (459651/1000000)⟩, ⟨256, true, (118373/1000000)⟩, ⟨46, true, (118001/1000000)⟩, ⟨139, true, (79167/250000)⟩, ⟨15, true, (2187/20000)⟩, ⟨234, true, (109107/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 32, 34, 35, 36, 37, 41, 45, 46, 55, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [20, 6, 47], ⟨258, true, (18971/40000)⟩⟩, ⟨.polynomial 56, [62, 61, 18], ⟨129, true, (72427/200000)⟩⟩, ⟨.polynomial 0, [7, 58, 56], ⟨345, true, (356421/1000000)⟩⟩, ⟨.polynomial 57, [8, 24, 52], ⟨349, true, (88561/200000)⟩⟩, ⟨.polynomial 1, [60, 17, 51], ⟨358, true, (74543/200000)⟩⟩, ⟨.polynomial 2, [59, 56, 13], ⟨145, true, (177689/500000)⟩⟩, ⟨.polynomial 3, [57, 55, 16], ⟨149, true, (23391/62500)⟩⟩, ⟨.polynomial 58, [15, 54, 29], ⟨158, true, (441731/1000000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (441731/1000000)⟩, ⟨149, true, (23391/62500)⟩, ⟨145, true, (177689/500000)⟩, ⟨358, true, (74543/200000)⟩, ⟨349, true, (88561/200000)⟩, ⟨345, true, (356421/1000000)⟩, ⟨129, true, (72427/200000)⟩, ⟨258, true, (18971/40000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 74, [22, 55, 20], ⟨568, true, (406657/1000000)⟩⟩, ⟨.polynomial 4, [78, 4, 12, 66, 50], ⟨138, true, (317257/1000000)⟩⟩, ⟨.polynomial 59, [38, 67, 74, 7, 29], ⟨235, true, (29283/125000)⟩⟩, ⟨.polynomial 60, [0, 69, 73, 8, 46], ⟨234, true, (10939/100000)⟩⟩, ⟨.polynomial 61, [0, 38, 76, 8, 31], ⟨239, true, (49063/200000)⟩⟩, ⟨.polynomial 8, [14, 62, 13, 64, 46], ⟨247, true, (198551/1000000)⟩⟩, ⟨.polynomial 10, [73, 63, 10, 65, 47], ⟨347, true, (85229/500000)⟩⟩, ⟨.polynomial 11, [19, 62, 17, 71, 50], ⟨57, true, (197161/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (197161/1000000)⟩, ⟨347, true, (85229/500000)⟩, ⟨247, true, (198551/1000000)⟩, ⟨239, true, (49063/200000)⟩, ⟨234, true, (10939/100000)⟩, ⟨235, true, (29283/125000)⟩, ⟨138, true, (317257/1000000)⟩, ⟨568, true, (406657/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [73, 63, 72, 8, 51], ⟨157, true, (84707/500000)⟩⟩, ⟨.polynomial 63, [86, 11, 44, 76, 35], ⟨14, true, (23461/100000)⟩⟩, ⟨.polynomial 64, [87, 10, 45, 8, 36], ⟨18, true, (61331/250000)⟩⟩, ⟨.polynomial 65, [1, 67, 85, 13, 52], ⟨15, true, (54817/500000)⟩⟩, ⟨.polynomial 17, [84, 13, 18, 79, 57], ⟨139, true, (63771/200000)⟩⟩, ⟨.polynomial 76, [24, 71, 28, 79, 53], ⟨48, true, (89937/500000)⟩⟩, ⟨.polynomial 84, [84, 75, 21, 80, 57], ⟨248, true, (52527/500000)⟩⟩, ⟨.polynomial 77, [21, 69, 32, 71, 54], ⟨259, true, (1813/10000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (1813/10000)⟩, ⟨248, true, (52527/500000)⟩, ⟨48, true, (89937/500000)⟩, ⟨139, true, (63771/200000)⟩, ⟨15, true, (54817/500000)⟩, ⟨18, true, (61331/250000)⟩, ⟨14, true, (23461/100000)⟩, ⟨157, true, (84707/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [21, 91, 18, 92, 81, 49, 43], ⟨56, true, (189233/1000000)⟩⟩, ⟨.polynomial 67, [22, 90, 78, 93, 83, 0, 60], ⟨46, true, (118273/1000000)⟩⟩, ⟨.polynomial 68, [19, 94, 5, 0, 22, 93, 45], ⟨69, true, (176327/1000000)⟩⟩, ⟨.polynomial 85, [20, 30, 6, 5, 23, 8, 46], ⟨89, true, (18703/40000)⟩⟩, ⟨.polynomial 78, [25, 89, 22, 91, 87, 52, 46], ⟨246, true, (190073/1000000)⟩⟩, ⟨.polynomial 69, [21, 92, 19, 53, 24, 90, 47], ⟨268, true, (43997/250000)⟩⟩, ⟨.polynomial 70, [24, 90, 78, 1, 82, 91, 63], ⟨256, true, (118639/1000000)⟩⟩, ⟨.polynomial 86, [99, 54, 96, 18, 34, 91, 73], ⟨368, true, (88053/500000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (88053/500000)⟩, ⟨256, true, (118639/1000000)⟩, ⟨268, true, (43997/250000)⟩, ⟨246, true, (190073/1000000)⟩, ⟨89, true, (18703/40000)⟩, ⟨69, true, (176327/1000000)⟩, ⟨46, true, (118273/1000000)⟩, ⟨56, true, (189233/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 79, [24, 19, 22, 8, 27, 30, 50], ⟨289, true, (18693/40000)⟩⟩, ⟨.polynomial 25, [84, 28, 83, 90, 63, 89, 69], ⟨178, true, (179939/1000000)⟩⟩, ⟨.polynomial 30, [90, 27, 80, 93, 63, 85, 68], ⟨379, true, (11249/62500)⟩⟩, ⟨.polynomial 31, [39, 86, 15, 20, 104, 89, 53], ⟨47, true, (72817/500000)⟩⟩, ⟨.polynomial 32, [24, 19, 37, 92, 100, 90, 55], ⟨257, true, (72657/500000)⟩⟩, ⟨.polynomial 33, [94, 102, 17, 5, 106, 28, 78], ⟨168, true, (203711/1000000)⟩⟩, ⟨.polynomial 80, [106, 13, 53], ⟨35, true, (8271/15625)⟩⟩, ⟨.polynomial 34, [107, 104, 7], ⟨38, true, (181053/500000)⟩⟩]
def state39 : List Endpoint := [⟨38, true, (181053/500000)⟩, ⟨35, true, (8271/15625)⟩, ⟨168, true, (203711/1000000)⟩, ⟨257, true, (72657/500000)⟩, ⟨47, true, (72817/500000)⟩, ⟨379, true, (11249/62500)⟩, ⟨178, true, (179939/1000000)⟩, ⟨289, true, (18693/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨38, true, (181053/500000)⟩, ⟨35, true, (8271/15625)⟩, ⟨168, true, (203711/1000000)⟩, ⟨257, true, (72657/500000)⟩, ⟨47, true, (72817/500000)⟩, ⟨379, true, (11249/62500)⟩, ⟨178, true, (179939/1000000)⟩, ⟨289, true, (18693/40000)⟩, ⟨256, true, (118639/1000000)⟩, ⟨268, true, (43997/250000)⟩, ⟨246, true, (190073/1000000)⟩, ⟨89, true, (18703/40000)⟩, ⟨69, true, (176327/1000000)⟩, ⟨46, true, (118273/1000000)⟩, ⟨56, true, (189233/1000000)⟩, ⟨259, true, (1813/10000)⟩, ⟨248, true, (52527/500000)⟩, ⟨48, true, (89937/500000)⟩, ⟨139, true, (63771/200000)⟩, ⟨15, true, (54817/500000)⟩, ⟨18, true, (61331/250000)⟩, ⟨14, true, (23461/100000)⟩, ⟨157, true, (84707/500000)⟩, ⟨57, true, (197161/1000000)⟩, ⟨347, true, (85229/500000)⟩, ⟨247, true, (198551/1000000)⟩, ⟨239, true, (49063/200000)⟩, ⟨234, true, (10939/100000)⟩, ⟨235, true, (29283/125000)⟩, ⟨149, true, (23391/62500)⟩, ⟨358, true, (74543/200000)⟩, ⟨129, true, (72427/200000)⟩, ⟨78, true, (31181/125000)⟩, ⟨279, true, (250921/1000000)⟩, ⟨137, false, (2591/5000)⟩, ⟨378, true, (37343/200000)⟩, ⟨146, true, (247327/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 35, 38, 47, 49, 51, 53, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [23, 32, 55], ⟨58, true, (539609/1000000)⟩⟩, ⟨.polynomial 81, [11, 70, 37], ⟨124, true, (663/1250)⟩⟩, ⟨.polynomial 36, [27, 35, 59], ⟨249, true, (67809/125000)⟩⟩, ⟨.polynomial 38, [72, 12, 5], ⟨128, true, (472699/1000000)⟩⟩, ⟨.polynomial 40, [28, 68, 66], ⟨345, true, (178229/500000)⟩⟩, ⟨.polynomial 41, [29, 10, 62], ⟨349, true, (221721/500000)⟩⟩, ⟨.polynomial 43, [68, 65, 28], ⟨145, true, (177707/500000)⟩⟩, ⟨.polynomial 45, [29, 62, 13], ⟨158, true, (442353/1000000)⟩⟩]
def state40 : List Endpoint := [⟨158, true, (442353/1000000)⟩, ⟨145, true, (177707/500000)⟩, ⟨349, true, (221721/500000)⟩, ⟨345, true, (178229/500000)⟩, ⟨128, true, (472699/1000000)⟩, ⟨249, true, (67809/125000)⟩, ⟨124, true, (663/1250)⟩, ⟨58, true, (539609/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [47, 42], ⟨139, false, (318647/500000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (322293/500000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (321771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [64, 21, 24, 89, 85, 42, 40], ⟨169, true, (2213/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [64, 20, 26, 90, 12, 82, 42], ⟨368, true, (17697/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 22, 86, 91, 34, 11, 51], ⟨146, true, (248781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 82, 26, 92, 15, 42, 51], ⟨356, true, (49699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 83, 27, 93, 38, 18, 69], ⟨567, true, (791/6250)⟩⟩]
def state41 : List Endpoint := [⟨567, true, (791/6250)⟩, ⟨356, true, (49699/200000)⟩, ⟨146, true, (248781/1000000)⟩, ⟨368, true, (17697/100000)⟩, ⟨169, true, (2213/12500)⟩, ⟨135, false, (321771/500000)⟩, ⟨134, false, (322293/500000)⟩, ⟨139, false, (318647/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 79, 91, 92, 48, 51, 22], ⟨678, true, (95537/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [64, 79, 40, 21, 17, 83, 47], ⟨378, true, (47077/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [64, 80, 21, 43, 90, 8, 7], ⟨137, false, (517993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [65, 81, 22, 44, 50, 48, 75], ⟨179, true, (47473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [64, 82, 84, 44, 46, 17, 35], ⟨279, true, (256717/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [64, 76, 3, 85, 22, 20], ⟨57, true, (197961/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 77, 4, 86, 87, 14], ⟨157, true, (169529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 0, 82, 85, 40, 22, 43], ⟨78, true, (255121/1000000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (255121/1000000)⟩, ⟨157, true, (169529/1000000)⟩, ⟨57, true, (197961/1000000)⟩, ⟨279, true, (256717/1000000)⟩, ⟨179, true, (47473/250000)⟩, ⟨137, false, (517993/1000000)⟩, ⟨378, true, (47077/250000)⟩, ⟨678, true, (95537/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [65, 4, 81, 83, 22, 21], ⟨247, true, (39873/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [66, 5, 82, 84, 41, 21, 32], ⟨278, true, (24069/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [67, 6, 83, 85, 93, 20], ⟨347, true, (10661/62500)⟩⟩, ⟨.polynomial 82, [103, 41, 12], ⟨35, true, (66341/125000)⟩⟩, ⟨.polynomial 51, [104, 101, 15], ⟨38, true, (36297/100000)⟩⟩, ⟨.polynomial 52, [7, 5, 84], ⟨58, true, (273041/500000)⟩⟩, ⟨.polynomial 83, [40, 99, 16], ⟨124, true, (265927/500000)⟩⟩, ⟨.polynomial 53, [6, 10, 88], ⟨249, true, (274541/500000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (274541/500000)⟩, ⟨124, true, (265927/500000)⟩, ⟨58, true, (273041/500000)⟩, ⟨38, true, (36297/100000)⟩, ⟨35, true, (66341/125000)⟩, ⟨347, true, (10661/62500)⟩, ⟨278, true, (24069/100000)⟩, ⟨247, true, (39873/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨249, true, (274541/500000)⟩, ⟨124, true, (265927/500000)⟩, ⟨58, true, (273041/500000)⟩, ⟨38, true, (36297/100000)⟩, ⟨35, true, (66341/125000)⟩, ⟨347, true, (10661/62500)⟩, ⟨278, true, (24069/100000)⟩, ⟨78, true, (255121/1000000)⟩, ⟨157, true, (169529/1000000)⟩, ⟨279, true, (256717/1000000)⟩, ⟨179, true, (47473/250000)⟩, ⟨137, false, (517993/1000000)⟩, ⟨378, true, (47077/250000)⟩, ⟨678, true, (95537/500000)⟩, ⟨567, true, (791/6250)⟩, ⟨356, true, (49699/200000)⟩, ⟨146, true, (248781/1000000)⟩, ⟨169, true, (2213/12500)⟩, ⟨135, false, (321771/500000)⟩, ⟨134, false, (322293/500000)⟩, ⟨139, false, (318647/500000)⟩, ⟨257, true, (72657/500000)⟩, ⟨379, true, (11249/62500)⟩, ⟨178, true, (179939/1000000)⟩, ⟨289, true, (18693/40000)⟩, ⟨256, true, (118639/1000000)⟩, ⟨89, true, (18703/40000)⟩, ⟨46, true, (118273/1000000)⟩, ⟨139, true, (63771/200000)⟩, ⟨15, true, (54817/500000)⟩, ⟨234, true, (10939/100000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 35, 37, 38, 39, 40, 43, 45, 50, 51, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [21, 6, 48], ⟨258, true, (119751/250000)⟩⟩, ⟨.polynomial 56, [63, 62, 18], ⟨129, true, (2269/6250)⟩⟩, ⟨.polynomial 0, [7, 59, 57], ⟨345, true, (11143/31250)⟩⟩, ⟨.polynomial 57, [8, 25, 53], ⟨349, true, (11089/25000)⟩⟩, ⟨.polynomial 1, [61, 16, 52], ⟨358, true, (93577/250000)⟩⟩, ⟨.polynomial 2, [60, 57, 13], ⟨145, true, (355529/1000000)⟩⟩, ⟨.polynomial 3, [58, 56, 16], ⟨149, true, (93973/250000)⟩⟩, ⟨.polynomial 58, [15, 55, 30], ⟨158, true, (110617/250000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (110617/250000)⟩, ⟨149, true, (93973/250000)⟩, ⟨145, true, (355529/1000000)⟩, ⟨358, true, (93577/250000)⟩, ⟨349, true, (11089/25000)⟩, ⟨345, true, (11143/31250)⟩, ⟨129, true, (2269/6250)⟩, ⟨258, true, (119751/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [22, 56, 21], ⟨568, true, (205317/500000)⟩⟩, ⟨.polynomial 4, [79, 4, 12, 67, 52], ⟨138, true, (39781/125000)⟩⟩, ⟨.polynomial 59, [40, 68, 75, 7, 29], ⟨235, true, (117311/500000)⟩⟩, ⟨.polynomial 60, [0, 70, 74, 8, 48], ⟨234, true, (21897/200000)⟩⟩, ⟨.polynomial 61, [0, 40, 77, 8, 31], ⟨239, true, (246147/1000000)⟩⟩, ⟨.polynomial 8, [14, 63, 13, 65, 48], ⟨247, true, (6277/31250)⟩⟩, ⟨.polynomial 10, [74, 64, 10, 66, 49], ⟨347, true, (85299/500000)⟩⟩, ⟨.polynomial 11, [19, 63, 17, 72, 52], ⟨57, true, (24927/125000)⟩⟩]
def state45 : List Endpoint := [⟨57, true, (24927/125000)⟩, ⟨347, true, (85299/500000)⟩, ⟨247, true, (6277/31250)⟩, ⟨239, true, (246147/1000000)⟩, ⟨234, true, (21897/200000)⟩, ⟨235, true, (117311/500000)⟩, ⟨138, true, (39781/125000)⟩, ⟨568, true, (205317/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 13, [74, 64, 73, 8, 53], ⟨157, true, (169551/1000000)⟩⟩, ⟨.polynomial 63, [87, 11, 46, 77, 35], ⟨14, true, (58743/250000)⟩⟩, ⟨.polynomial 64, [88, 10, 47, 8, 36], ⟨18, true, (246043/1000000)⟩⟩, ⟨.polynomial 16, [89, 68, 86, 77, 39], ⟨15, true, (109749/1000000)⟩⟩, ⟨.polynomial 17, [85, 13, 18, 80, 59], ⟨139, true, (319877/1000000)⟩⟩, ⟨.polynomial 76, [24, 72, 28, 80, 55], ⟨48, true, (181801/1000000)⟩⟩, ⟨.polynomial 84, [85, 76, 21, 81, 59], ⟨248, true, (10593/100000)⟩⟩, ⟨.polynomial 77, [21, 70, 32, 72, 56], ⟨259, true, (91641/500000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (91641/500000)⟩, ⟨248, true, (10593/100000)⟩, ⟨48, true, (181801/1000000)⟩, ⟨139, true, (319877/1000000)⟩, ⟨15, true, (109749/1000000)⟩, ⟨18, true, (246043/1000000)⟩, ⟨14, true, (58743/250000)⟩, ⟨157, true, (169551/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [21, 92, 18, 93, 82, 51, 43], ⟨56, true, (23693/125000)⟩⟩, ⟨.polynomial 67, [22, 91, 79, 94, 84, 0, 62], ⟨46, true, (118359/1000000)⟩⟩, ⟨.polynomial 68, [19, 95, 5, 0, 22, 94, 45], ⟨69, true, (35393/200000)⟩⟩, ⟨.polynomial 88, [89, 53, 88, 8, 25, 93, 72], ⟨169, true, (554/3125)⟩⟩, ⟨.polynomial 85, [21, 31, 7, 6, 24, 9, 47], ⟨89, true, (94239/200000)⟩⟩, ⟨.polynomial 78, [26, 91, 23, 93, 89, 54, 47], ⟨246, true, (11899/62500)⟩⟩, ⟨.polynomial 69, [22, 94, 20, 55, 25, 92, 48], ⟨268, true, (2761/15625)⟩⟩, ⟨.polynomial 70, [25, 92, 80, 1, 84, 93, 66], ⟨256, true, (4749/40000)⟩⟩]
def state47 : List Endpoint := [⟨256, true, (4749/40000)⟩, ⟨268, true, (2761/15625)⟩, ⟨246, true, (11899/62500)⟩, ⟨89, true, (94239/200000)⟩, ⟨169, true, (554/3125)⟩, ⟨69, true, (35393/200000)⟩, ⟨46, true, (118359/1000000)⟩, ⟨56, true, (23693/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 86, [101, 56, 98, 19, 35, 93, 76], ⟨368, true, (88827/500000)⟩⟩, ⟨.polynomial 79, [25, 20, 23, 9, 28, 31, 51], ⟨289, true, (471033/1000000)⟩⟩, ⟨.polynomial 25, [86, 29, 85, 92, 66, 91, 72], ⟨178, true, (90111/500000)⟩⟩, ⟨.polynomial 30, [92, 28, 82, 95, 66, 87, 71], ⟨379, true, (180273/1000000)⟩⟩, ⟨.polynomial 31, [40, 88, 16, 21, 106, 91, 54], ⟨47, true, (146109/1000000)⟩⟩, ⟨.polynomial 32, [25, 20, 38, 94, 102, 92, 56], ⟨257, true, (145787/1000000)⟩⟩, ⟨.polynomial 33, [96, 104, 18, 5, 108, 29, 81], ⟨168, true, (205209/1000000)⟩⟩, ⟨.polynomial 80, [108, 14, 54], ⟨35, true, (531039/1000000)⟩⟩]
def state48 : List Endpoint := [⟨35, true, (531039/1000000)⟩, ⟨168, true, (205209/1000000)⟩, ⟨257, true, (145787/1000000)⟩, ⟨47, true, (146109/1000000)⟩, ⟨379, true, (180273/1000000)⟩, ⟨178, true, (90111/500000)⟩, ⟨289, true, (471033/1000000)⟩, ⟨368, true, (88827/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨35, true, (531039/1000000)⟩, ⟨168, true, (205209/1000000)⟩, ⟨257, true, (145787/1000000)⟩, ⟨47, true, (146109/1000000)⟩, ⟨379, true, (180273/1000000)⟩, ⟨178, true, (90111/500000)⟩, ⟨289, true, (471033/1000000)⟩, ⟨368, true, (88827/500000)⟩, ⟨256, true, (4749/40000)⟩, ⟨268, true, (2761/15625)⟩, ⟨246, true, (11899/62500)⟩, ⟨89, true, (94239/200000)⟩, ⟨169, true, (554/3125)⟩, ⟨69, true, (35393/200000)⟩, ⟨46, true, (118359/1000000)⟩, ⟨56, true, (23693/125000)⟩, ⟨259, true, (91641/500000)⟩, ⟨248, true, (10593/100000)⟩, ⟨48, true, (181801/1000000)⟩, ⟨139, true, (319877/1000000)⟩, ⟨15, true, (109749/1000000)⟩, ⟨18, true, (246043/1000000)⟩, ⟨14, true, (58743/250000)⟩, ⟨157, true, (169551/1000000)⟩, ⟨57, true, (24927/125000)⟩, ⟨347, true, (85299/500000)⟩, ⟨247, true, (6277/31250)⟩, ⟨239, true, (246147/1000000)⟩, ⟨234, true, (21897/200000)⟩, ⟨235, true, (117311/500000)⟩, ⟨149, true, (93973/250000)⟩, ⟨358, true, (93577/250000)⟩, ⟨78, true, (255121/1000000)⟩, ⟨279, true, (256717/1000000)⟩, ⟨137, false, (517993/1000000)⟩, ⟨378, true, (47077/250000)⟩, ⟨146, true, (248781/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 35, 47, 49, 51, 52, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 34, [75, 72, 7], ⟨38, true, (181827/500000)⟩⟩, ⟨.polynomial 35, [25, 33, 55], ⟨58, true, (547537/1000000)⟩⟩, ⟨.polynomial 81, [12, 70, 38], ⟨124, true, (106433/200000)⟩⟩, ⟨.polynomial 36, [29, 36, 59], ⟨249, true, (550581/1000000)⟩⟩, ⟨.polynomial 38, [72, 13, 5], ⟨128, true, (474913/1000000)⟩⟩, ⟨.polynomial 39, [73, 72, 17], ⟨129, true, (4541/12500)⟩⟩, ⟨.polynomial 40, [31, 69, 67], ⟨345, true, (178299/500000)⟩⟩, ⟨.polynomial 41, [32, 11, 63], ⟨349, true, (443871/1000000)⟩⟩]
def state49 : List Endpoint := [⟨349, true, (443871/1000000)⟩, ⟨345, true, (178299/500000)⟩, ⟨129, true, (4541/12500)⟩, ⟨128, true, (474913/1000000)⟩, ⟨249, true, (550581/1000000)⟩, ⟨124, true, (106433/200000)⟩, ⟨58, true, (547537/1000000)⟩, ⟨38, true, (181827/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [69, 66, 31], ⟨145, true, (355551/1000000)⟩⟩, ⟨.polynomial 45, [32, 63, 14], ⟨158, true, (442773/1000000)⟩⟩, ⟨.polynomial 87, [49, 44], ⟨139, false, (637033/1000000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (644449/1000000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (321701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [65, 23, 27, 90, 86, 7, 43], ⟨169, true, (177491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 23, 86, 91, 36, 11, 52], ⟨146, true, (62317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 82, 28, 92, 15, 44, 52], ⟨356, true, (124481/500000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (124481/500000)⟩, ⟨146, true, (62317/250000)⟩, ⟨169, true, (177491/1000000)⟩, ⟨135, false, (321701/500000)⟩, ⟨134, false, (644449/1000000)⟩, ⟨139, false, (637033/1000000)⟩, ⟨158, true, (442773/1000000)⟩, ⟨145, true, (355551/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 83, 29, 93, 40, 18, 69], ⟨567, true, (6357/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 79, 91, 92, 49, 52, 22], ⟨678, true, (38467/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [65, 79, 42, 21, 17, 83, 49], ⟨378, true, (189047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [65, 80, 21, 45, 90, 7, 6], ⟨137, false, (51787/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 81, 22, 46, 14, 50, 75], ⟨179, true, (38119/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 82, 84, 46, 48, 17, 37], ⟨279, true, (259581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 76, 3, 85, 22, 20], ⟨57, true, (199743/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [66, 77, 4, 86, 87, 13], ⟨157, true, (169607/1000000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (169607/1000000)⟩, ⟨57, true, (199743/1000000)⟩, ⟨279, true, (259581/1000000)⟩, ⟨179, true, (38119/200000)⟩, ⟨137, false, (51787/100000)⟩, ⟨378, true, (189047/1000000)⟩, ⟨678, true, (38467/200000)⟩, ⟨567, true, (6357/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 0, 82, 85, 42, 22, 45], ⟨78, true, (32237/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [66, 4, 81, 83, 22, 21], ⟨247, true, (503/2500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [67, 5, 82, 84, 43, 21, 32], ⟨278, true, (242341/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [68, 6, 83, 85, 93, 19], ⟨347, true, (5333/31250)⟩⟩, ⟨.polynomial 82, [103, 43, 12], ⟨35, true, (265753/500000)⟩⟩, ⟨.polynomial 52, [6, 4, 83], ⟨58, true, (550639/1000000)⟩⟩, ⟨.polynomial 83, [40, 98, 15], ⟨124, true, (133163/250000)⟩⟩, ⟨.polynomial 53, [5, 9, 87], ⟨249, true, (553781/1000000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (553781/1000000)⟩, ⟨124, true, (133163/250000)⟩, ⟨58, true, (550639/1000000)⟩, ⟨35, true, (265753/500000)⟩, ⟨347, true, (5333/31250)⟩, ⟨278, true, (242341/1000000)⟩, ⟨247, true, (503/2500)⟩, ⟨78, true, (32237/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨249, true, (553781/1000000)⟩, ⟨124, true, (133163/250000)⟩, ⟨58, true, (550639/1000000)⟩, ⟨35, true, (265753/500000)⟩, ⟨347, true, (5333/31250)⟩, ⟨278, true, (242341/1000000)⟩, ⟨78, true, (32237/125000)⟩, ⟨157, true, (169607/1000000)⟩, ⟨279, true, (259581/1000000)⟩, ⟨179, true, (38119/200000)⟩, ⟨137, false, (51787/100000)⟩, ⟨378, true, (189047/1000000)⟩, ⟨678, true, (38467/200000)⟩, ⟨567, true, (6357/50000)⟩, ⟨356, true, (124481/500000)⟩, ⟨146, true, (62317/250000)⟩, ⟨169, true, (177491/1000000)⟩, ⟨135, false, (321701/500000)⟩, ⟨134, false, (644449/1000000)⟩, ⟨139, false, (637033/1000000)⟩, ⟨38, true, (181827/500000)⟩, ⟨257, true, (145787/1000000)⟩, ⟨379, true, (180273/1000000)⟩, ⟨178, true, (90111/500000)⟩, ⟨289, true, (471033/1000000)⟩, ⟨256, true, (4749/40000)⟩, ⟨89, true, (94239/200000)⟩, ⟨46, true, (118359/1000000)⟩, ⟨139, true, (319877/1000000)⟩, ⟨15, true, (109749/1000000)⟩, ⟨234, true, (21897/200000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 34, 36, 37, 38, 40, 43, 46, 51, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 55, [21, 5, 47], ⟨258, true, (60141/125000)⟩⟩, ⟨.polynomial 56, [62, 61, 17], ⟨129, true, (363491/1000000)⟩⟩, ⟨.polynomial 0, [6, 58, 56], ⟨345, true, (22291/62500)⟩⟩, ⟨.polynomial 57, [7, 25, 52], ⟨349, true, (443929/1000000)⟩⟩, ⟨.polynomial 1, [60, 15, 51], ⟨358, true, (375047/1000000)⟩⟩, ⟨.polynomial 2, [59, 56, 12], ⟨145, true, (355607/1000000)⟩⟩, ⟨.polynomial 3, [57, 55, 15], ⟨149, true, (75319/200000)⟩⟩, ⟨.polynomial 58, [14, 54, 30], ⟨158, true, (442829/1000000)⟩⟩]
def state53 : List Endpoint := [⟨158, true, (442829/1000000)⟩, ⟨149, true, (75319/200000)⟩, ⟨145, true, (355607/1000000)⟩, ⟨358, true, (375047/1000000)⟩, ⟨349, true, (443929/1000000)⟩, ⟨345, true, (22291/62500)⟩, ⟨129, true, (363491/1000000)⟩, ⟨258, true, (60141/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [21, 55, 20], ⟨568, true, (16499/40000)⟩⟩, ⟨.polynomial 4, [78, 4, 29, 66, 52], ⟨138, true, (159429/500000)⟩⟩, ⟨.polynomial 59, [40, 67, 74, 7, 28], ⟨235, true, (29347/125000)⟩⟩, ⟨.polynomial 60, [0, 69, 73, 8, 48], ⟨234, true, (13691/125000)⟩⟩, ⟨.polynomial 61, [0, 40, 76, 8, 30], ⟨239, true, (123277/500000)⟩⟩, ⟨.polynomial 8, [14, 62, 13, 64, 48], ⟨247, true, (40377/200000)⟩⟩, ⟨.polynomial 10, [73, 63, 10, 65, 49], ⟨347, true, (170667/1000000)⟩⟩, ⟨.polynomial 11, [18, 62, 17, 71, 52], ⟨57, true, (50101/250000)⟩⟩]
def state54 : List Endpoint := [⟨57, true, (50101/250000)⟩, ⟨347, true, (170667/1000000)⟩, ⟨247, true, (40377/200000)⟩, ⟨239, true, (123277/500000)⟩, ⟨234, true, (13691/125000)⟩, ⟨235, true, (29347/125000)⟩, ⟨138, true, (159429/500000)⟩, ⟨568, true, (16499/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [73, 63, 72, 8, 53], ⟨157, true, (169617/1000000)⟩⟩, ⟨.polynomial 63, [86, 11, 46, 76, 34], ⟨14, true, (235141/1000000)⟩⟩, ⟨.polynomial 64, [87, 10, 47, 8, 35], ⟨18, true, (123207/500000)⟩⟩, ⟨.polynomial 16, [88, 67, 85, 76, 38], ⟨15, true, (54897/500000)⟩⟩, ⟨.polynomial 17, [84, 13, 18, 79, 59], ⟨139, true, (320351/1000000)⟩⟩, ⟨.polynomial 76, [41, 71, 27, 79, 55], ⟨48, true, (182819/1000000)⟩⟩, ⟨.polynomial 84, [84, 75, 21, 80, 59], ⟨248, true, (106323/1000000)⟩⟩, ⟨.polynomial 77, [21, 69, 31, 71, 56], ⟨259, true, (92131/500000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (92131/500000)⟩, ⟨248, true, (106323/1000000)⟩, ⟨48, true, (182819/1000000)⟩, ⟨139, true, (320351/1000000)⟩, ⟨15, true, (54897/500000)⟩, ⟨18, true, (123207/500000)⟩, ⟨14, true, (235141/1000000)⟩, ⟨157, true, (169617/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 66, [21, 91, 18, 92, 81, 51, 42], ⟨56, true, (18967/100000)⟩⟩, ⟨.polynomial 67, [22, 90, 78, 93, 83, 0, 62], ⟨46, true, (59199/500000)⟩⟩, ⟨.polynomial 68, [19, 94, 5, 0, 22, 93, 44], ⟨69, true, (11079/62500)⟩⟩, ⟨.polynomial 88, [88, 53, 87, 8, 25, 92, 72], ⟨169, true, (44503/250000)⟩⟩, ⟨.polynomial 85, [21, 48, 7, 6, 24, 9, 46], ⟨89, true, (473127/1000000)⟩⟩, ⟨.polynomial 78, [26, 90, 23, 92, 88, 54, 46], ⟨246, true, (11907/62500)⟩⟩, ⟨.polynomial 69, [22, 93, 20, 55, 25, 91, 47], ⟨268, true, (177057/1000000)⟩⟩, ⟨.polynomial 70, [25, 91, 79, 1, 83, 92, 66], ⟨256, true, (118763/1000000)⟩⟩]
def state56 : List Endpoint := [⟨256, true, (118763/1000000)⟩, ⟨268, true, (177057/1000000)⟩, ⟨246, true, (11907/62500)⟩, ⟨89, true, (473127/1000000)⟩, ⟨169, true, (44503/250000)⟩, ⟨69, true, (11079/62500)⟩, ⟨46, true, (59199/500000)⟩, ⟨56, true, (18967/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 86, [100, 56, 97, 19, 52, 92, 76], ⟨368, true, (89223/500000)⟩⟩, ⟨.polynomial 79, [25, 20, 23, 9, 28, 31, 50], ⟨289, true, (472893/1000000)⟩⟩, ⟨.polynomial 25, [85, 29, 84, 91, 66, 90, 72], ⟨178, true, (180353/1000000)⟩⟩, ⟨.polynomial 30, [91, 28, 81, 94, 66, 86, 71], ⟨379, true, (90199/500000)⟩⟩, ⟨.polynomial 31, [39, 87, 16, 21, 105, 90, 53], ⟨47, true, (146277/1000000)⟩⟩, ⟨.polynomial 32, [25, 20, 38, 93, 101, 91, 55], ⟨257, true, (36489/250000)⟩⟩, ⟨.polynomial 33, [95, 103, 18, 5, 107, 29, 81], ⟨168, true, (205911/1000000)⟩⟩, ⟨.polynomial 80, [107, 14, 53], ⟨35, true, (33227/62500)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (33227/62500)⟩, ⟨168, true, (205911/1000000)⟩, ⟨257, true, (36489/250000)⟩, ⟨47, true, (146277/1000000)⟩, ⟨379, true, (90199/500000)⟩, ⟨178, true, (180353/1000000)⟩, ⟨289, true, (472893/1000000)⟩, ⟨368, true, (89223/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨35, true, (33227/62500)⟩, ⟨168, true, (205911/1000000)⟩, ⟨257, true, (36489/250000)⟩, ⟨47, true, (146277/1000000)⟩, ⟨379, true, (90199/500000)⟩, ⟨178, true, (180353/1000000)⟩, ⟨289, true, (472893/1000000)⟩, ⟨368, true, (89223/500000)⟩, ⟨256, true, (118763/1000000)⟩, ⟨268, true, (177057/1000000)⟩, ⟨246, true, (11907/62500)⟩, ⟨89, true, (473127/1000000)⟩, ⟨169, true, (44503/250000)⟩, ⟨69, true, (11079/62500)⟩, ⟨46, true, (59199/500000)⟩, ⟨56, true, (18967/100000)⟩, ⟨259, true, (92131/500000)⟩, ⟨248, true, (106323/1000000)⟩, ⟨48, true, (182819/1000000)⟩, ⟨139, true, (320351/1000000)⟩, ⟨15, true, (54897/500000)⟩, ⟨18, true, (123207/500000)⟩, ⟨14, true, (235141/1000000)⟩, ⟨157, true, (169617/1000000)⟩, ⟨57, true, (50101/250000)⟩, ⟨347, true, (170667/1000000)⟩, ⟨247, true, (40377/200000)⟩, ⟨239, true, (123277/500000)⟩, ⟨234, true, (13691/125000)⟩, ⟨235, true, (29347/125000)⟩, ⟨149, true, (75319/200000)⟩, ⟨358, true, (375047/1000000)⟩, ⟨78, true, (32237/125000)⟩, ⟨279, true, (259581/1000000)⟩, ⟨137, false, (51787/100000)⟩, ⟨378, true, (189047/1000000)⟩, ⟨146, true, (62317/250000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 35, 46, 48, 50, 51, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 34, [74, 71, 7], ⟨38, true, (182223/500000)⟩⟩, ⟨.polynomial 35, [25, 33, 54], ⟨58, true, (5513/10000)⟩⟩, ⟨.polynomial 81, [12, 69, 38], ⟨124, true, (26639/50000)⟩⟩, ⟨.polynomial 36, [29, 36, 58], ⟨249, true, (277233/500000)⟩⟩, ⟨.polynomial 38, [71, 13, 5], ⟨128, true, (7437/15625)⟩⟩, ⟨.polynomial 39, [72, 71, 17], ⟨129, true, (91003/250000)⟩⟩, ⟨.polynomial 40, [31, 68, 66], ⟨345, true, (356667/1000000)⟩⟩, ⟨.polynomial 41, [32, 11, 62], ⟨349, true, (88813/200000)⟩⟩]
def state58 : List Endpoint := [⟨349, true, (88813/200000)⟩, ⟨345, true, (356667/1000000)⟩, ⟨129, true, (91003/250000)⟩, ⟨128, true, (7437/15625)⟩, ⟨249, true, (277233/500000)⟩, ⟨124, true, (26639/50000)⟩, ⟨58, true, (5513/10000)⟩, ⟨38, true, (182223/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [68, 65, 31], ⟨145, true, (355617/1000000)⟩⟩, ⟨.polynomial 45, [32, 62, 14], ⟨158, true, (44297/100000)⟩⟩, ⟨.polynomial 87, [49, 44], ⟨139, false, (318439/500000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (644383/1000000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (643333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 22, 84, 89, 35, 10, 51], ⟨146, true, (31183/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 80, 27, 90, 14, 43, 51], ⟨356, true, (31143/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 81, 28, 91, 39, 17, 67], ⟨567, true, (15923/125000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (15923/125000)⟩, ⟨356, true, (31143/125000)⟩, ⟨146, true, (31183/125000)⟩, ⟨135, false, (643333/1000000)⟩, ⟨134, false, (644383/1000000)⟩, ⟨139, false, (318439/500000)⟩, ⟨158, true, (44297/100000)⟩, ⟨145, true, (355617/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 77, 89, 90, 48, 51, 21], ⟨678, true, (192941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [64, 77, 41, 20, 16, 81, 48], ⟨378, true, (94689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [64, 78, 20, 44, 88, 6, 5], ⟨137, false, (517811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [65, 79, 21, 45, 13, 49, 73], ⟨179, true, (47729/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [64, 80, 82, 45, 47, 16, 36], ⟨279, true, (10439/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [64, 74, 3, 83, 21, 19], ⟨57, true, (4011/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 75, 4, 84, 85, 12], ⟨157, true, (169643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 0, 80, 83, 41, 21, 44], ⟨78, true, (51857/200000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (51857/200000)⟩, ⟨157, true, (169643/1000000)⟩, ⟨57, true, (4011/20000)⟩, ⟨279, true, (10439/40000)⟩, ⟨179, true, (47729/250000)⟩, ⟨137, false, (517811/1000000)⟩, ⟨378, true, (94689/500000)⟩, ⟨678, true, (192941/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [65, 4, 79, 81, 21, 20], ⟨247, true, (50509/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [66, 5, 80, 82, 42, 20, 31], ⟨278, true, (243129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [67, 6, 81, 83, 91, 18], ⟨347, true, (42673/250000)⟩⟩, ⟨.polynomial 82, [101, 42, 12], ⟨35, true, (265907/500000)⟩⟩, ⟨.polynomial 52, [6, 4, 81], ⟨58, true, (110567/200000)⟩⟩, ⟨.polynomial 83, [39, 96, 15], ⟨124, true, (33311/62500)⟩⟩, ⟨.polynomial 53, [5, 9, 85], ⟨249, true, (556011/1000000)⟩⟩, ⟨.polynomial 55, [33, 5, 84], ⟨258, true, (96417/200000)⟩⟩]
def state61 : List Endpoint := [⟨258, true, (96417/200000)⟩, ⟨249, true, (556011/1000000)⟩, ⟨124, true, (33311/62500)⟩, ⟨58, true, (110567/200000)⟩, ⟨35, true, (265907/500000)⟩, ⟨347, true, (42673/250000)⟩, ⟨278, true, (243129/1000000)⟩, ⟨247, true, (50509/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨258, true, (96417/200000)⟩, ⟨249, true, (556011/1000000)⟩, ⟨124, true, (33311/62500)⟩, ⟨58, true, (110567/200000)⟩, ⟨35, true, (265907/500000)⟩, ⟨347, true, (42673/250000)⟩, ⟨78, true, (51857/200000)⟩, ⟨157, true, (169643/1000000)⟩, ⟨279, true, (10439/40000)⟩, ⟨179, true, (47729/250000)⟩, ⟨137, false, (517811/1000000)⟩, ⟨378, true, (94689/500000)⟩, ⟨678, true, (192941/1000000)⟩, ⟨567, true, (15923/125000)⟩, ⟨356, true, (31143/125000)⟩, ⟨146, true, (31183/125000)⟩, ⟨135, false, (643333/1000000)⟩, ⟨134, false, (644383/1000000)⟩, ⟨139, false, (318439/500000)⟩, ⟨129, true, (91003/250000)⟩, ⟨38, true, (182223/500000)⟩, ⟨379, true, (90199/500000)⟩, ⟨178, true, (180353/1000000)⟩, ⟨289, true, (472893/1000000)⟩, ⟨256, true, (118763/1000000)⟩, ⟨89, true, (473127/1000000)⟩, ⟨46, true, (59199/500000)⟩, ⟨139, true, (320351/1000000)⟩, ⟨15, true, (54897/500000)⟩, ⟨234, true, (13691/125000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 31, 36, 37, 38, 40, 43, 46, 51, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 0, [5, 55, 53], ⟨345, true, (89173/250000)⟩⟩, ⟨.polynomial 57, [6, 22, 49], ⟨349, true, (44409/100000)⟩⟩, ⟨.polynomial 1, [57, 13, 48], ⟨358, true, (187689/500000)⟩⟩, ⟨.polynomial 2, [56, 53, 10], ⟨145, true, (355643/1000000)⟩⟩, ⟨.polynomial 3, [54, 52, 13], ⟨149, true, (94229/250000)⟩⟩, ⟨.polynomial 58, [12, 51, 27], ⟨158, true, (110749/250000)⟩⟩, ⟨.polynomial 74, [19, 52, 18], ⟨568, true, (16533/40000)⟩⟩, ⟨.polynomial 4, [75, 4, 27, 63, 49], ⟨138, true, (319397/1000000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (319397/1000000)⟩, ⟨568, true, (16533/40000)⟩, ⟨158, true, (110749/250000)⟩, ⟨149, true, (94229/250000)⟩, ⟨145, true, (355643/1000000)⟩, ⟨358, true, (187689/500000)⟩, ⟨349, true, (44409/100000)⟩, ⟨345, true, (89173/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [37, 64, 71, 7, 25], ⟨235, true, (234847/1000000)⟩⟩, ⟨.polynomial 60, [0, 66, 70, 8, 45], ⟨234, true, (27387/250000)⟩⟩, ⟨.polynomial 61, [0, 37, 73, 8, 27], ⟨239, true, (246739/1000000)⟩⟩, ⟨.polynomial 8, [13, 59, 12, 61, 45], ⟨247, true, (5059/25000)⟩⟩, ⟨.polynomial 10, [70, 60, 10, 62, 46], ⟨347, true, (170697/1000000)⟩⟩, ⟨.polynomial 11, [17, 59, 16, 68, 49], ⟨57, true, (50217/250000)⟩⟩, ⟨.polynomial 13, [70, 60, 69, 8, 50], ⟨157, true, (10603/62500)⟩⟩, ⟨.polynomial 63, [83, 11, 43, 73, 31], ⟨14, true, (47043/200000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (47043/200000)⟩, ⟨157, true, (10603/62500)⟩, ⟨57, true, (50217/250000)⟩, ⟨347, true, (170697/1000000)⟩, ⟨247, true, (5059/25000)⟩, ⟨239, true, (246739/1000000)⟩, ⟨234, true, (27387/250000)⟩, ⟨235, true, (234847/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 64, [84, 10, 44, 8, 32], ⟨18, true, (246627/1000000)⟩⟩, ⟨.polynomial 16, [85, 64, 82, 73, 35], ⟨15, true, (109821/1000000)⟩⟩, ⟨.polynomial 17, [81, 13, 37, 76, 56], ⟨139, true, (16037/50000)⟩⟩, ⟨.polynomial 76, [39, 68, 25, 76, 52], ⟨48, true, (9173/50000)⟩⟩, ⟨.polynomial 84, [81, 72, 20, 77, 56], ⟨248, true, (106501/1000000)⟩⟩, ⟨.polynomial 77, [40, 66, 29, 68, 53], ⟨259, true, (184829/1000000)⟩⟩, ⟨.polynomial 66, [21, 88, 18, 89, 78, 48, 39], ⟨56, true, (5929/31250)⟩⟩, ⟨.polynomial 67, [22, 87, 75, 90, 80, 0, 59], ⟨46, true, (23683/200000)⟩⟩]
def state64 : List Endpoint := [⟨46, true, (23683/200000)⟩, ⟨56, true, (5929/31250)⟩, ⟨259, true, (184829/1000000)⟩, ⟨248, true, (106501/1000000)⟩, ⟨48, true, (9173/50000)⟩, ⟨139, true, (16037/50000)⟩, ⟨15, true, (109821/1000000)⟩, ⟨18, true, (246627/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 68, [19, 91, 5, 0, 22, 90, 41], ⟨69, true, (177431/1000000)⟩⟩, ⟨.polynomial 88, [85, 50, 84, 8, 44, 89, 69], ⟨169, true, (178451/1000000)⟩⟩, ⟨.polynomial 85, [21, 46, 7, 6, 24, 9, 43], ⟨89, true, (237229/500000)⟩⟩, ⟨.polynomial 78, [26, 87, 23, 89, 85, 51, 43], ⟨246, true, (190571/1000000)⟩⟩, ⟨.polynomial 69, [22, 90, 20, 52, 25, 88, 44], ⟨268, true, (88633/500000)⟩⟩, ⟨.polynomial 70, [25, 88, 76, 1, 80, 89, 63], ⟨256, true, (118781/1000000)⟩⟩, ⟨.polynomial 86, [97, 53, 94, 19, 50, 89, 73], ⟨368, true, (35783/200000)⟩⟩, ⟨.polynomial 79, [25, 20, 23, 9, 28, 50, 47], ⟨289, true, (237031/500000)⟩⟩]
def state65 : List Endpoint := [⟨289, true, (237031/500000)⟩, ⟨368, true, (35783/200000)⟩, ⟨256, true, (118781/1000000)⟩, ⟨268, true, (88633/500000)⟩, ⟨246, true, (190571/1000000)⟩, ⟨89, true, (237229/500000)⟩, ⟨169, true, (178451/1000000)⟩, ⟨69, true, (177431/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 25, [82, 29, 81, 88, 63, 87, 69], ⟨178, true, (180411/1000000)⟩⟩, ⟨.polynomial 30, [88, 28, 78, 91, 63, 83, 68], ⟨379, true, (36091/200000)⟩⟩, ⟨.polynomial 31, [38, 84, 16, 21, 102, 87, 50], ⟨47, true, (2927/20000)⟩⟩, ⟨.polynomial 32, [25, 20, 37, 90, 98, 88, 52], ⟨257, true, (36507/250000)⟩⟩, ⟨.polynomial 33, [92, 100, 18, 5, 104, 29, 78], ⟨168, true, (206249/1000000)⟩⟩, ⟨.polynomial 80, [104, 14, 51], ⟨35, true, (16621/31250)⟩⟩, ⟨.polynomial 34, [105, 102, 7], ⟨38, true, (72983/200000)⟩⟩, ⟨.polynomial 35, [25, 45, 85], ⟨58, true, (553153/1000000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (553153/1000000)⟩, ⟨38, true, (72983/200000)⟩, ⟨35, true, (16621/31250)⟩, ⟨168, true, (206249/1000000)⟩, ⟨257, true, (36507/250000)⟩, ⟨47, true, (2927/20000)⟩, ⟨379, true, (36091/200000)⟩, ⟨178, true, (180411/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨58, true, (553153/1000000)⟩, ⟨38, true, (72983/200000)⟩, ⟨35, true, (16621/31250)⟩, ⟨168, true, (206249/1000000)⟩, ⟨257, true, (36507/250000)⟩, ⟨47, true, (2927/20000)⟩, ⟨379, true, (36091/200000)⟩, ⟨178, true, (180411/1000000)⟩, ⟨289, true, (237031/500000)⟩, ⟨256, true, (118781/1000000)⟩, ⟨268, true, (88633/500000)⟩, ⟨246, true, (190571/1000000)⟩, ⟨89, true, (237229/500000)⟩, ⟨169, true, (178451/1000000)⟩, ⟨69, true, (177431/1000000)⟩, ⟨46, true, (23683/200000)⟩, ⟨56, true, (5929/31250)⟩, ⟨259, true, (184829/1000000)⟩, ⟨248, true, (106501/1000000)⟩, ⟨48, true, (9173/50000)⟩, ⟨139, true, (16037/50000)⟩, ⟨15, true, (109821/1000000)⟩, ⟨18, true, (246627/1000000)⟩, ⟨14, true, (47043/200000)⟩, ⟨157, true, (10603/62500)⟩, ⟨57, true, (50217/250000)⟩, ⟨347, true, (170697/1000000)⟩, ⟨247, true, (5059/25000)⟩, ⟨239, true, (246739/1000000)⟩, ⟨234, true, (27387/250000)⟩, ⟨235, true, (234847/1000000)⟩, ⟨149, true, (94229/250000)⟩, ⟨358, true, (187689/500000)⟩, ⟨78, true, (51857/200000)⟩, ⟨279, true, (10439/40000)⟩, ⟨137, false, (517811/1000000)⟩, ⟨378, true, (94689/500000)⟩, ⟨146, true, (31183/125000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 37, 46, 48, 50, 51, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 81, [11, 68, 37], ⟨124, true, (106607/200000)⟩⟩, ⟨.polynomial 36, [28, 35, 57], ⟨249, true, (111267/200000)⟩⟩, ⟨.polynomial 38, [70, 12, 5], ⟨128, true, (95303/200000)⟩⟩, ⟨.polynomial 39, [71, 70, 16], ⟨129, true, (364451/1000000)⟩⟩, ⟨.polynomial 40, [30, 67, 65], ⟨345, true, (356697/1000000)⟩⟩, ⟨.polynomial 41, [31, 11, 61], ⟨349, true, (55519/125000)⟩⟩, ⟨.polynomial 43, [67, 64, 30], ⟨145, true, (5557/15625)⟩⟩, ⟨.polynomial 45, [31, 61, 14], ⟨158, true, (443059/1000000)⟩⟩]
def state67 : List Endpoint := [⟨158, true, (443059/1000000)⟩, ⟨145, true, (5557/15625)⟩, ⟨349, true, (55519/125000)⟩, ⟨345, true, (356697/1000000)⟩, ⟨129, true, (364451/1000000)⟩, ⟨128, true, (95303/200000)⟩, ⟨249, true, (111267/200000)⟩, ⟨124, true, (106607/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 87, [48, 43], ⟨139, false, (159201/250000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (10068/15625)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (643303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 21, 83, 88, 34, 10, 50], ⟨146, true, (124777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 79, 26, 89, 14, 42, 50], ⟨356, true, (124613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 80, 27, 90, 38, 17, 66], ⟨567, true, (127499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 76, 88, 89, 47, 50, 21], ⟨678, true, (193233/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [63, 76, 40, 20, 16, 80, 47], ⟨378, true, (94771/500000)⟩⟩]
def state68 : List Endpoint := [⟨378, true, (94771/500000)⟩, ⟨678, true, (193233/1000000)⟩, ⟨567, true, (127499/1000000)⟩, ⟨356, true, (124613/500000)⟩, ⟨146, true, (124777/500000)⟩, ⟨135, false, (643303/1000000)⟩, ⟨134, false, (10068/15625)⟩, ⟨139, false, (159201/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [63, 77, 20, 43, 87, 6, 5], ⟨137, false, (517783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [64, 78, 21, 44, 13, 48, 72], ⟨179, true, (7643/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [63, 79, 81, 44, 46, 16, 35], ⟨279, true, (52341/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [63, 73, 3, 82, 21, 19], ⟨57, true, (100469/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [64, 74, 4, 83, 84, 12], ⟨157, true, (8483/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 0, 79, 82, 40, 21, 43], ⟨78, true, (52013/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [64, 4, 78, 80, 21, 20], ⟨247, true, (202431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [65, 5, 79, 81, 41, 20, 31], ⟨278, true, (6089/25000)⟩⟩]
def state69 : List Endpoint := [⟨278, true, (6089/25000)⟩, ⟨247, true, (202431/1000000)⟩, ⟨78, true, (52013/200000)⟩, ⟨157, true, (8483/50000)⟩, ⟨57, true, (100469/500000)⟩, ⟨279, true, (52341/200000)⟩, ⟨179, true, (7643/40000)⟩, ⟨137, false, (517783/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨278, true, (6089/25000)⟩, ⟨247, true, (202431/1000000)⟩, ⟨78, true, (52013/200000)⟩, ⟨157, true, (8483/50000)⟩, ⟨57, true, (100469/500000)⟩, ⟨279, true, (52341/200000)⟩, ⟨179, true, (7643/40000)⟩, ⟨137, false, (517783/1000000)⟩, ⟨378, true, (94771/500000)⟩, ⟨678, true, (193233/1000000)⟩, ⟨567, true, (127499/1000000)⟩, ⟨356, true, (124613/500000)⟩, ⟨146, true, (124777/500000)⟩, ⟨135, false, (643303/1000000)⟩, ⟨134, false, (10068/15625)⟩, ⟨139, false, (159201/250000)⟩, ⟨349, true, (55519/125000)⟩, ⟨129, true, (364451/1000000)⟩, ⟨38, true, (72983/200000)⟩, ⟨257, true, (36507/250000)⟩, ⟨379, true, (36091/200000)⟩, ⟨178, true, (180411/1000000)⟩, ⟨289, true, (237031/500000)⟩, ⟨256, true, (118781/1000000)⟩, ⟨246, true, (190571/1000000)⟩, ⟨89, true, (237229/500000)⟩, ⟨46, true, (23683/200000)⟩, ⟨56, true, (5929/31250)⟩, ⟨139, true, (16037/50000)⟩, ⟨15, true, (109821/1000000)⟩, ⟨234, true, (27387/250000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨378, false, (158091/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 25, 28, 30, 31, 32, 33, 35, 36, 39, 40, 44, 45, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [35, 6, 48, 50, 58, 16], ⟨347, true, (42677/250000)⟩⟩, ⟨.polynomial 82, [68, 28, 12], ⟨35, true, (265977/500000)⟩⟩, ⟨.polynomial 52, [6, 4, 48], ⟨58, true, (554003/1000000)⟩⟩, ⟨.polynomial 83, [27, 63, 15], ⟨124, true, (853/1600)⟩⟩, ⟨.polynomial 53, [5, 9, 52], ⟨249, true, (34821/62500)⟩⟩, ⟨.polynomial 55, [24, 5, 51], ⟨258, true, (120647/250000)⟩⟩, ⟨.polynomial 0, [5, 61, 59], ⟨345, true, (89177/250000)⟩⟩, ⟨.polynomial 57, [6, 27, 55], ⟨349, true, (444163/1000000)⟩⟩]
def state70 : List Endpoint := [⟨349, true, (444163/1000000)⟩, ⟨345, true, (89177/250000)⟩, ⟨258, true, (120647/250000)⟩, ⟨249, true, (34821/62500)⟩, ⟨124, true, (853/1600)⟩, ⟨58, true, (554003/1000000)⟩, ⟨35, true, (265977/500000)⟩, ⟨347, true, (42677/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 1, [63, 16, 54], ⟨358, true, (187771/500000)⟩⟩, ⟨.polynomial 2, [62, 59, 12], ⟨145, true, (17783/50000)⟩⟩, ⟨.polynomial 3, [60, 58, 16], ⟨149, true, (15083/40000)⟩⟩, ⟨.polynomial 58, [14, 57, 32], ⟨158, true, (443071/1000000)⟩⟩, ⟨.polynomial 74, [22, 58, 21], ⟨568, true, (103433/250000)⟩⟩, ⟨.polynomial 4, [81, 4, 31, 69, 55], ⟨138, true, (63941/200000)⟩⟩, ⟨.polynomial 59, [44, 70, 77, 7, 28], ⟨235, true, (734/3125)⟩⟩, ⟨.polynomial 60, [0, 72, 76, 8, 52], ⟨234, true, (109557/1000000)⟩⟩]
def state71 : List Endpoint := [⟨234, true, (109557/1000000)⟩, ⟨235, true, (734/3125)⟩, ⟨138, true, (63941/200000)⟩, ⟨568, true, (103433/250000)⟩, ⟨158, true, (443071/1000000)⟩, ⟨149, true, (15083/40000)⟩, ⟨145, true, (17783/50000)⟩, ⟨358, true, (187771/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 61, [0, 44, 79, 8, 30], ⟨239, true, (246853/1000000)⟩⟩, ⟨.polynomial 8, [13, 65, 12, 67, 52], ⟨247, true, (202597/1000000)⟩⟩, ⟨.polynomial 10, [76, 66, 10, 68, 53], ⟨347, true, (17071/100000)⟩⟩, ⟨.polynomial 11, [17, 65, 16, 74, 56], ⟨57, true, (20111/100000)⟩⟩, ⟨.polynomial 13, [76, 66, 75, 8, 57], ⟨157, true, (84831/500000)⟩⟩, ⟨.polynomial 63, [89, 11, 50, 79, 34], ⟨14, true, (117627/500000)⟩⟩, ⟨.polynomial 64, [90, 10, 51, 8, 35], ⟨18, true, (246737/1000000)⟩⟩, ⟨.polynomial 16, [91, 70, 88, 79, 38], ⟨15, true, (54917/500000)⟩⟩]
def state72 : List Endpoint := [⟨15, true, (54917/500000)⟩, ⟨18, true, (246737/1000000)⟩, ⟨14, true, (117627/500000)⟩, ⟨157, true, (84831/500000)⟩, ⟨57, true, (20111/100000)⟩, ⟨347, true, (17071/100000)⟩, ⟨247, true, (202597/1000000)⟩, ⟨239, true, (246853/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 17, [87, 13, 41, 82, 63], ⟨139, true, (321031/1000000)⟩⟩, ⟨.polynomial 76, [43, 74, 27, 82, 59], ⟨48, true, (45957/250000)⟩⟩, ⟨.polynomial 84, [87, 78, 20, 83, 63], ⟨248, true, (53297/500000)⟩⟩, ⟨.polynomial 77, [44, 72, 32, 74, 60], ⟨259, true, (92587/500000)⟩⟩, ⟨.polynomial 66, [21, 94, 18, 95, 84, 54, 42], ⟨56, true, (37951/200000)⟩⟩, ⟨.polynomial 67, [22, 93, 81, 96, 86, 0, 66], ⟨46, true, (118423/1000000)⟩⟩, ⟨.polynomial 68, [19, 97, 5, 0, 22, 96, 44], ⟨69, true, (177531/1000000)⟩⟩, ⟨.polynomial 88, [91, 56, 90, 8, 48, 95, 75], ⟨169, true, (4469/25000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (4469/25000)⟩, ⟨69, true, (177531/1000000)⟩, ⟨46, true, (118423/1000000)⟩, ⟨56, true, (37951/200000)⟩, ⟨259, true, (92587/500000)⟩, ⟨248, true, (53297/500000)⟩, ⟨48, true, (45957/250000)⟩, ⟨139, true, (321031/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 85, [21, 50, 7, 6, 24, 9, 46], ⟨89, true, (95043/200000)⟩⟩, ⟨.polynomial 78, [26, 93, 23, 95, 91, 56, 46], ⟨246, true, (95299/500000)⟩⟩, ⟨.polynomial 69, [22, 96, 20, 57, 25, 94, 47], ⟨268, true, (1419/8000)⟩⟩, ⟨.polynomial 70, [25, 94, 82, 1, 86, 95, 70], ⟨256, true, (118789/1000000)⟩⟩, ⟨.polynomial 86, [103, 58, 100, 19, 54, 95, 79], ⟨368, true, (44801/250000)⟩⟩, ⟨.polynomial 79, [25, 20, 23, 9, 28, 54, 50], ⟨289, true, (474801/1000000)⟩⟩, ⟨.polynomial 25, [88, 29, 87, 94, 70, 93, 76], ⟨178, true, (4511/25000)⟩⟩, ⟨.polynomial 30, [94, 28, 84, 97, 70, 89, 75], ⟨379, true, (180483/1000000)⟩⟩]
def state74 : List Endpoint := [⟨379, true, (180483/1000000)⟩, ⟨178, true, (4511/25000)⟩, ⟨289, true, (474801/1000000)⟩, ⟨368, true, (44801/250000)⟩, ⟨256, true, (118789/1000000)⟩, ⟨268, true, (1419/8000)⟩, ⟨246, true, (95299/500000)⟩, ⟨89, true, (95043/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨379, true, (180483/1000000)⟩, ⟨178, true, (4511/25000)⟩, ⟨289, true, (474801/1000000)⟩, ⟨368, true, (44801/250000)⟩, ⟨256, true, (118789/1000000)⟩, ⟨268, true, (1419/8000)⟩, ⟨246, true, (95299/500000)⟩, ⟨89, true, (95043/200000)⟩, ⟨169, true, (4469/25000)⟩, ⟨69, true, (177531/1000000)⟩, ⟨46, true, (118423/1000000)⟩, ⟨56, true, (37951/200000)⟩, ⟨248, true, (53297/500000)⟩, ⟨48, true, (45957/250000)⟩, ⟨139, true, (321031/1000000)⟩, ⟨15, true, (54917/500000)⟩, ⟨18, true, (246737/1000000)⟩, ⟨14, true, (117627/500000)⟩, ⟨157, true, (84831/500000)⟩, ⟨57, true, (20111/100000)⟩, ⟨347, true, (17071/100000)⟩, ⟨247, true, (202597/1000000)⟩, ⟨234, true, (109557/1000000)⟩, ⟨235, true, (734/3125)⟩, ⟨568, true, (103433/250000)⟩, ⟨149, true, (15083/40000)⟩, ⟨358, true, (187771/500000)⟩, ⟨124, true, (853/1600)⟩, ⟨35, true, (265977/500000)⟩, ⟨78, true, (52013/200000)⟩, ⟨137, false, (517783/1000000)⟩, ⟨356, true, (124613/500000)⟩, ⟨146, true, (124777/500000)⟩, ⟨135, false, (643303/1000000)⟩, ⟨134, false, (10068/15625)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨179, false, (314473/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 36, 38, 42, 47, 51, 52, 53, 54, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 31, [28, 53, 15, 20, 71, 56, 33], ⟨47, true, (73191/500000)⟩⟩, ⟨.polynomial 32, [23, 19, 28, 59, 67, 57, 35], ⟨257, true, (146061/1000000)⟩⟩, ⟨.polynomial 33, [61, 69, 17, 5, 73, 26, 47], ⟨168, true, (206419/1000000)⟩⟩, ⟨.polynomial 80, [73, 14, 34], ⟨35, true, (531981/1000000)⟩⟩, ⟨.polynomial 34, [74, 71, 7], ⟨38, true, (91301/250000)⟩⟩, ⟨.polynomial 35, [24, 34, 54], ⟨58, true, (22167/40000)⟩⟩, ⟨.polynomial 81, [12, 69, 38], ⟨124, true, (16661/31250)⟩⟩, ⟨.polynomial 38, [70, 12, 4], ⟨128, true, (238397/500000)⟩⟩]
def state75 : List Endpoint := [⟨128, true, (238397/500000)⟩, ⟨124, true, (16661/31250)⟩, ⟨58, true, (22167/40000)⟩, ⟨38, true, (91301/250000)⟩, ⟨35, true, (531981/1000000)⟩, ⟨168, true, (206419/1000000)⟩, ⟨257, true, (146061/1000000)⟩, ⟨47, true, (73191/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 39, [71, 70, 16], ⟨129, true, (9119/25000)⟩⟩, ⟨.polynomial 40, [29, 67, 65], ⟨345, true, (35671/100000)⟩⟩, ⟨.polynomial 41, [30, 10, 61], ⟨349, true, (444193/1000000)⟩⟩, ⟨.polynomial 43, [67, 64, 29], ⟨145, true, (177831/500000)⟩⟩, ⟨.polynomial 45, [30, 61, 13], ⟨158, true, (221551/500000)⟩⟩, ⟨.polynomial 87, [50, 43], ⟨139, false, (19899/31250)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (322169/500000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (64329/100000)⟩⟩]
def state76 : List Endpoint := [⟨135, false, (64329/100000)⟩, ⟨134, false, (322169/500000)⟩, ⟨139, false, (19899/31250)⟩, ⟨158, true, (221551/500000)⟩, ⟨145, true, (177831/500000)⟩, ⟨349, true, (444193/1000000)⟩, ⟨345, true, (35671/100000)⟩, ⟨129, true, (9119/25000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 21, 83, 88, 33, 9, 52], ⟨146, true, (124799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 79, 26, 89, 13, 40, 52], ⟨356, true, (124633/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 74, 37, 17, 13, 78, 44], ⟨378, true, (189629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [62, 75, 17, 40, 10, 44, 69], ⟨179, true, (38233/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [60, 69, 1, 78, 16, 14], ⟨57, true, (201147/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [61, 70, 2, 79, 80, 8], ⟨157, true, (42417/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 0, 75, 78, 35, 16, 38], ⟨78, true, (260503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 3, 74, 76, 35, 15, 25], ⟨278, true, (7619/31250)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (7619/31250)⟩, ⟨78, true, (260503/1000000)⟩, ⟨157, true, (42417/250000)⟩, ⟨57, true, (201147/1000000)⟩, ⟨179, true, (38233/200000)⟩, ⟨378, true, (189629/1000000)⟩, ⟨356, true, (124633/500000)⟩, ⟨146, true, (124799/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨278, true, (7619/31250)⟩, ⟨78, true, (260503/1000000)⟩, ⟨157, true, (42417/250000)⟩, ⟨57, true, (201147/1000000)⟩, ⟨179, true, (38233/200000)⟩, ⟨378, true, (189629/1000000)⟩, ⟨356, true, (124633/500000)⟩, ⟨146, true, (124799/500000)⟩, ⟨135, false, (64329/100000)⟩, ⟨134, false, (322169/500000)⟩, ⟨139, false, (19899/31250)⟩, ⟨349, true, (444193/1000000)⟩, ⟨129, true, (9119/25000)⟩, ⟨38, true, (91301/250000)⟩, ⟨379, true, (180483/1000000)⟩, ⟨178, true, (4511/25000)⟩, ⟨289, true, (474801/1000000)⟩, ⟨256, true, (118789/1000000)⟩, ⟨246, true, (95299/500000)⟩, ⟨89, true, (95043/200000)⟩, ⟨46, true, (118423/1000000)⟩, ⟨56, true, (37951/200000)⟩, ⟨139, true, (321031/1000000)⟩, ⟨15, true, (54917/500000)⟩, ⟨234, true, (109557/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 19, 24, 25, 26, 28, 30, 31, 34, 35, 38, 39, 46, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [27, 4, 39, 41, 49, 11], ⟨347, true, (42679/250000)⟩⟩, ⟨.polynomial 82, [59, 22, 7], ⟨35, true, (532021/1000000)⟩⟩, ⟨.polynomial 52, [5, 3, 39], ⟨58, true, (11093/20000)⟩⟩, ⟨.polynomial 83, [21, 54, 10], ⟨124, true, (133299/250000)⟩⟩, ⟨.polynomial 0, [3, 50, 48], ⟨345, true, (89179/250000)⟩⟩, ⟨.polynomial 57, [4, 19, 44], ⟨349, true, (444199/1000000)⟩⟩, ⟨.polynomial 1, [52, 11, 43], ⟨358, true, (375629/1000000)⟩⟩, ⟨.polynomial 2, [51, 48, 9], ⟨145, true, (88917/250000)⟩⟩]
def state78 : List Endpoint := [⟨145, true, (88917/250000)⟩, ⟨358, true, (375629/1000000)⟩, ⟨349, true, (444199/1000000)⟩, ⟨345, true, (89179/250000)⟩, ⟨124, true, (133299/250000)⟩, ⟨58, true, (11093/20000)⟩, ⟨35, true, (532021/1000000)⟩, ⟨347, true, (42679/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 3, [49, 47, 12], ⟨149, true, (75433/200000)⟩⟩, ⟨.polynomial 58, [11, 46, 24], ⟨158, true, (110777/250000)⟩⟩, ⟨.polynomial 4, [69, 3, 23, 57, 43], ⟨138, true, (319891/1000000)⟩⟩, ⟨.polynomial 59, [35, 58, 65, 6, 20], ⟨235, true, (46979/200000)⟩⟩, ⟨.polynomial 60, [0, 60, 64, 7, 41], ⟨234, true, (109561/1000000)⟩⟩, ⟨.polynomial 61, [0, 35, 67, 7, 22], ⟨239, true, (123463/500000)⟩⟩, ⟨.polynomial 10, [63, 53, 8, 55, 41], ⟨347, true, (170717/1000000)⟩⟩, ⟨.polynomial 11, [13, 52, 12, 61, 44], ⟨57, true, (100621/500000)⟩⟩]
def state79 : List Endpoint := [⟨57, true, (100621/500000)⟩, ⟨347, true, (170717/1000000)⟩, ⟨239, true, (123463/500000)⟩, ⟨234, true, (109561/1000000)⟩, ⟨235, true, (46979/200000)⟩, ⟨138, true, (319891/1000000)⟩, ⟨158, true, (110777/250000)⟩, ⟨149, true, (75433/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 13, [63, 53, 62, 6, 45], ⟨157, true, (169669/1000000)⟩⟩, ⟨.polynomial 64, [76, 7, 40, 6, 25], ⟨18, true, (61699/250000)⟩⟩, ⟨.polynomial 16, [77, 56, 74, 65, 28], ⟨15, true, (1373/12500)⟩⟩, ⟨.polynomial 17, [73, 10, 31, 68, 50], ⟨139, true, (321229/1000000)⟩⟩, ⟨.polynomial 66, [15, 77, 12, 78, 67, 40, 29], ⟨56, true, (189767/1000000)⟩⟩, ⟨.polynomial 67, [16, 76, 64, 79, 69, 0, 50], ⟨46, true, (118427/1000000)⟩⟩, ⟨.polynomial 68, [13, 80, 2, 0, 16, 79, 31], ⟨69, true, (177591/1000000)⟩⟩, ⟨.polynomial 88, [74, 42, 73, 5, 35, 78, 58], ⟨169, true, (35789/200000)⟩⟩]
def state80 : List Endpoint := [⟨169, true, (35789/200000)⟩, ⟨69, true, (177591/1000000)⟩, ⟨46, true, (118427/1000000)⟩, ⟨56, true, (189767/1000000)⟩, ⟨139, true, (321229/1000000)⟩, ⟨15, true, (1373/12500)⟩, ⟨18, true, (61699/250000)⟩, ⟨157, true, (169669/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨169, true, (35789/200000)⟩, ⟨69, true, (177591/1000000)⟩, ⟨56, true, (189767/1000000)⟩, ⟨15, true, (1373/12500)⟩, ⟨157, true, (169669/1000000)⟩, ⟨57, true, (100621/500000)⟩, ⟨347, true, (170717/1000000)⟩, ⟨239, true, (123463/500000)⟩, ⟨234, true, (109561/1000000)⟩, ⟨138, true, (319891/1000000)⟩, ⟨158, true, (110777/250000)⟩, ⟨149, true, (75433/200000)⟩, ⟨358, true, (375629/1000000)⟩, ⟨124, true, (133299/250000)⟩, ⟨35, true, (532021/1000000)⟩, ⟨278, true, (7619/31250)⟩, ⟨78, true, (260503/1000000)⟩, ⟨356, true, (124633/500000)⟩, ⟨135, false, (64329/100000)⟩, ⟨134, false, (322169/500000)⟩, ⟨38, true, (91301/250000)⟩, ⟨289, true, (474801/1000000)⟩, ⟨256, true, (118789/1000000)⟩, ⟨359, true, (2103/12500)⟩, ⟨148, true, (42169/250000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 22, 24, 25, 30, 32, 33, 37, 40, 41, 49, 50, 52, 53, 54, 56, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 82, 83, 84, 85] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 69, [10, 45, 9, 22, 12, 44, 18], ⟨268, true, (88717/500000)⟩⟩, ⟨.polynomial 86, [49, 22, 48, 8, 21, 44, 30], ⟨368, true, (35877/200000)⟩⟩, ⟨.polynomial 25, [37, 14, 36, 42, 26, 41, 29], ⟨178, true, (22557/125000)⟩⟩, ⟨.polynomial 30, [42, 14, 33, 45, 26, 38, 28], ⟨379, true, (180499/1000000)⟩⟩, ⟨.polynomial 31, [18, 39, 7, 10, 53, 41, 22], ⟨47, true, (73199/500000)⟩⟩, ⟨.polynomial 32, [13, 9, 18, 44, 51, 42, 24], ⟨257, true, (146077/1000000)⟩⟩, ⟨.polynomial 89, [56, 53, 5], ⟨28, true, (181717/500000)⟩⟩, ⟨.polynomial 90, [57, 8, 50], ⟨29, true, (363591/1000000)⟩⟩]
def state81 : List Endpoint := [⟨29, true, (363591/1000000)⟩, ⟨28, true, (181717/500000)⟩, ⟨257, true, (146077/1000000)⟩, ⟨47, true, (73199/500000)⟩, ⟨379, true, (180499/1000000)⟩, ⟨178, true, (22557/125000)⟩, ⟨368, true, (35877/200000)⟩, ⟨268, true, (88717/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 80, [56, 10, 25], ⟨35, true, (532033/1000000)⟩⟩, ⟨.polynomial 34, [57, 56, 7], ⟨38, true, (73077/200000)⟩⟩, ⟨.polynomial 35, [15, 26, 41], ⟨58, true, (110949/200000)⟩⟩, ⟨.polynomial 37, [5, 26, 42], ⟨258, true, (96577/200000)⟩⟩, ⟨.polynomial 39, [56, 55, 12], ⟨129, true, (72989/200000)⟩⟩, ⟨.polynomial 40, [19, 52, 50], ⟨345, true, (356717/1000000)⟩⟩, ⟨.polynomial 41, [20, 10, 47], ⟨349, true, (55527/125000)⟩⟩, ⟨.polynomial 43, [52, 50, 19], ⟨145, true, (355669/1000000)⟩⟩]
def state82 : List Endpoint := [⟨145, true, (355669/1000000)⟩, ⟨349, true, (55527/125000)⟩, ⟨345, true, (356717/1000000)⟩, ⟨129, true, (72989/200000)⟩, ⟨258, true, (96577/200000)⟩, ⟨58, true, (110949/200000)⟩, ⟨38, true, (73077/200000)⟩, ⟨35, true, (532033/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 45, [20, 47, 13], ⟨158, true, (709/1600)⟩⟩, ⟨.polynomial 48, [1], ⟨134, false, (644331/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨135, false, (643283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [48, 62, 20, 69, 24, 13, 49], ⟨567, true, (127591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [48, 57, 25, 15, 10, 61, 32], ⟨378, true, (94839/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [47, 52, 0, 60, 12, 10], ⟨57, true, (100631/500000)⟩⟩]
def state83 : List Endpoint := [⟨57, true, (100631/500000)⟩, ⟨378, true, (94839/500000)⟩, ⟨567, true, (127591/1000000)⟩, ⟨135, false, (643283/1000000)⟩, ⟨134, false, (644331/1000000)⟩, ⟨158, true, (709/1600)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-73077/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-96577/200000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-72989/200000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-375629/1000000),[])]
def factor8 : Polynomial := [((643283/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-55527/125000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((644331/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((643283/1000000),[])]
def factor12 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-42169/250000),[])]
def factor13 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-709/1600),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-75433/200000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-100631/500000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-127591/1000000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6]), (1,[1])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor33 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor35 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-181717/500000),[])]
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-363591/1000000),[])]
def factor37 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-2103/12500),[])]
def factor39 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor40 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((644331/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (73077/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((73077/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (96577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((96577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (72989/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((72989/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (375629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((375629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (356717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((356717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (55527/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((55527/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (644331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((644331/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (643283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((643283/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (42169/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((42169/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (709/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((709/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (75433/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((75433/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (100631/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((100631/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (127591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((127591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (181717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((181717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (363591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((363591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (2103/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((2103/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (355669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((355669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((278601/1000000),(389429/1000000)), ((140201/500000),(400507/1000000)), ((664613/1000000),(704899/1000000)), ((37269/62500),(5143/8000)), ((101519/200000),(113203/200000)), ((64623/100000),(70697/100000)), ((228449/1000000),(95333/250000)), ((3266/15625),(97809/250000)), ((617603/1000000),(29671/40000)), ((613661/1000000),(147377/200000)), ((244039/250000),1), ((319013/1000000),(20407/50000)), ((345477/1000000),(102253/250000)), ((183819/200000),(990853/1000000))]

def box0 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(547947/1000000)), ((545779/1000000),(852593/1000000)), ((463171/1000000),(33649/40000)), ((231227/500000),(433849/500000)), ((548833/1000000),(872553/1000000)), ((98421/500000),(4683/10000)), ((42667/250000),(469909/1000000)), ((438931/1000000),(220/251)), ((14151/25000),(220/251)), ((384947/500000),1), ((210319/1000000),(31657/55000)), ((53627/250000),(31657/55000)), ((90887/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(34657/250000)⟩, ⟨1,11,true,(210319/1000000)⟩, ⟨2,0,false,(551013/1000000)⟩, ⟨3,1,false,(547947/1000000)⟩, ⟨4,10,true,(73559/100000)⟩, ⟨5,12,true,(53627/250000)⟩, ⟨6,2,false,(852593/1000000)⟩, ⟨6,10,true,(384947/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(547947/1000000)), ((545779/1000000),(421979/500000)), ((463171/1000000),(723809/1000000)), ((231227/500000),(180859/250000)), ((548833/1000000),(872553/1000000)), ((98421/500000),(4683/10000)), ((42667/250000),(469909/1000000)), ((438931/1000000),(220/251)), ((14151/25000),(220/251)), ((873447/1000000),1), ((210319/1000000),(566223/1000000)), ((53627/250000),(567381/1000000)), ((90887/125000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(421979/500000)⟩, ⟨7,10,true,(873447/1000000)⟩, ⟨8,4,false,(378147/500000)⟩, ⟨9,12,false,(567381/1000000)⟩, ⟨10,3,false,(723809/1000000)⟩, ⟨11,4,false,(180859/250000)⟩, ⟨12,11,false,(573957/1000000)⟩, ⟨13,11,false,(566223/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(547947/1000000)), ((545779/1000000),(421979/500000)), ((463171/1000000),(723809/1000000)), ((231227/500000),(180859/250000)), ((548833/1000000),(817263/1000000)), ((98421/500000),(4683/10000)), ((42667/250000),(469909/1000000)), ((119329/250000),(856517/1000000)), ((14151/25000),(212331/250000)), ((873447/1000000),1), ((210319/1000000),(566223/1000000)), ((53627/250000),(64663/125000)), ((175479/200000),1)]
def cutGroup2 : List Cut := [⟨14,5,false,(166447/200000)⟩, ⟨14,13,true,(175479/200000)⟩, ⟨15,5,false,(817263/1000000)⟩, ⟨15,12,false,(64663/125000)⟩, ⟨16,8,false,(856517/1000000)⟩, ⟨17,9,false,(212331/250000)⟩, ⟨18,8,true,(231561/500000)⟩, ⟨19,8,true,(119329/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(547947/1000000)), ((545779/1000000),(421979/500000)), ((463171/1000000),(723809/1000000)), ((231227/500000),(180859/250000)), ((548833/1000000),(817263/1000000)), ((99303/500000),(5621/12500)), ((1719/10000),(29071/62500)), ((568009/1000000),(784177/1000000)), ((284231/500000),(9729/12500)), ((873447/1000000),1), ((210319/1000000),(566223/1000000)), ((53627/250000),(64663/125000)), ((175479/200000),1)]
def cutGroup3 : List Cut := [⟨20,9,true,(284231/500000)⟩, ⟨21,7,true,(1719/10000)⟩, ⟨22,7,false,(29071/62500)⟩, ⟨23,6,true,(99303/500000)⟩, ⟨24,6,false,(5621/12500)⟩, ⟨25,8,true,(568009/1000000)⟩, ⟨26,9,false,(9729/12500)⟩, ⟨27,8,false,(784177/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((71857/500000),(551013/1000000)), ((99303/500000),(121447/250000)), ((545779/1000000),(818887/1000000)), ((464191/1000000),(180859/250000)), ((463171/1000000),(180859/250000)), ((548833/1000000),(817263/1000000)), ((99303/500000),(5621/12500)), ((1719/10000),(29071/62500)), ((568009/1000000),(784177/1000000)), ((284231/500000),(9729/12500)), ((873447/1000000),1), ((210319/1000000),(519063/1000000)), ((53627/250000),(64663/125000)), ((175479/200000),1)]
def cutGroup4 : List Cut := [⟨28,0,true,(71857/500000)⟩, ⟨29,2,false,(818887/1000000)⟩, ⟨29,11,false,(519063/1000000)⟩, ⟨30,1,true,(99303/500000)⟩, ⟨31,3,false,(180859/250000)⟩, ⟨31,4,true,(463171/1000000)⟩, ⟨32,1,false,(121447/250000)⟩, ⟨32,3,true,(464191/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((216407/1000000),(476557/1000000)), ((109187/500000),(121447/250000)), ((584319/1000000),(818887/1000000)), ((464191/1000000),(180859/250000)), ((463171/1000000),(180859/250000)), ((14579/25000),(817263/1000000)), ((99303/500000),(5621/12500)), ((1719/10000),(29071/62500)), ((568009/1000000),(784177/1000000)), ((284231/500000),(9729/12500)), ((873447/1000000),1), ((279731/1000000),(519063/1000000)), ((53627/250000),(64663/125000)), ((175479/200000),1)]
def cutGroup5 : List Cut := [⟨33,0,false,(121447/250000)⟩, ⟨34,2,true,(584319/1000000)⟩, ⟨34,5,true,(14579/25000)⟩, ⟨0,0,true,(37483/250000)⟩, ⟨35,0,true,(216407/1000000)⟩, ⟨36,1,true,(109187/500000)⟩, ⟨1,11,true,(279731/1000000)⟩, ⟨2,0,false,(476557/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((216407/1000000),(476557/1000000)), ((109187/500000),(7461/15625)), ((584319/1000000),(785383/1000000)), ((25173/50000),(180859/250000)), ((463171/1000000),(180859/250000)), ((14579/25000),(817263/1000000)), ((99303/500000),(5621/12500)), ((1719/10000),(29071/62500)), ((568009/1000000),(784177/1000000)), ((284231/500000),(9729/12500)), ((899409/1000000),1), ((279731/1000000),(499707/1000000)), ((35561/125000),(64663/125000)), ((175479/200000),1)]
def cutGroup6 : List Cut := [⟨3,1,false,(7461/15625)⟩, ⟨5,12,true,(35561/125000)⟩, ⟨6,2,false,(395201/500000)⟩, ⟨6,3,true,(25173/50000)⟩, ⟨6,10,true,(873603/1000000)⟩, ⟨6,11,false,(499707/1000000)⟩, ⟨7,2,false,(785383/1000000)⟩, ⟨7,10,true,(899409/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((216407/1000000),(476557/1000000)), ((109187/500000),(7461/15625)), ((584319/1000000),(785383/1000000)), ((25173/50000),(85981/125000)), ((101519/200000),(685431/1000000)), ((14579/25000),(750769/1000000)), ((99303/500000),(5621/12500)), ((1719/10000),(442503/1000000)), ((568009/1000000),(784177/1000000)), ((284231/500000),(9729/12500)), ((899409/1000000),1), ((279731/1000000),(499707/1000000)), ((35561/125000),(115581/250000)), ((183819/200000),1)]
def cutGroup7 : List Cut := [⟨8,4,false,(701437/1000000)⟩, ⟨10,3,false,(85981/125000)⟩, ⟨11,4,false,(685431/1000000)⟩, ⟨14,5,false,(750769/1000000)⟩, ⟨14,13,true,(183819/200000)⟩, ⟨15,4,true,(101519/200000)⟩, ⟨15,12,false,(115581/250000)⟩, ⟨37,7,false,(442503/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((216407/1000000),(476557/1000000)), ((3608/15625),(7461/15625)), ((584319/1000000),(785383/1000000)), ((25173/50000),(85981/125000)), ((101519/200000),(685431/1000000)), ((14579/25000),(750769/1000000)), ((228449/1000000),(95333/250000)), ((3266/15625),(97809/250000)), ((617603/1000000),(784177/1000000)), ((613661/1000000),(9729/12500)), ((899409/1000000),1), ((279731/1000000),(493633/1000000)), ((35561/125000),(115581/250000)), ((183819/200000),1)]
def cutGroup8 : List Cut := [⟨16,11,false,(493633/1000000)⟩, ⟨20,9,true,(613661/1000000)⟩, ⟨21,7,true,(3266/15625)⟩, ⟨22,7,false,(97809/250000)⟩, ⟨23,6,true,(228449/1000000)⟩, ⟨24,1,true,(3608/15625)⟩, ⟨24,6,false,(95333/250000)⟩, ⟨25,8,true,(617603/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((216407/1000000),(114319/250000)), ((3608/15625),(114319/250000)), ((664613/1000000),(6177/8000)), ((25173/50000),(685431/1000000)), ((101519/200000),(685431/1000000)), ((14579/25000),(750769/1000000)), ((228449/1000000),(95333/250000)), ((3266/15625),(97809/250000)), ((617603/1000000),(29671/40000)), ((613661/1000000),(147377/200000)), ((899409/1000000),1), ((279731/1000000),(464119/1000000)), ((35561/125000),(115581/250000)), ((183819/200000),1)]
def cutGroup9 : List Cut := [⟨26,9,false,(147377/200000)⟩, ⟨27,8,false,(29671/40000)⟩, ⟨29,2,false,(6177/8000)⟩, ⟨29,11,false,(464119/1000000)⟩, ⟨31,3,false,(685431/1000000)⟩, ⟨32,1,false,(114319/250000)⟩, ⟨33,0,false,(114319/250000)⟩, ⟨34,2,true,(664613/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((278601/1000000),(389429/1000000)), ((140201/500000),(400507/1000000)), ((664613/1000000),(46637/62500)), ((25173/50000),(685431/1000000)), ((101519/200000),(685431/1000000)), ((64623/100000),(750769/1000000)), ((228449/1000000),(95333/250000)), ((3266/15625),(97809/250000)), ((617603/1000000),(29671/40000)), ((613661/1000000),(147377/200000)), ((899409/1000000),1), ((319013/1000000),(464119/1000000)), ((345477/1000000),(115581/250000)), ((183819/200000),1)]
def cutGroup10 : List Cut := [⟨34,5,true,(64623/100000)⟩, ⟨35,0,true,(278601/1000000)⟩, ⟨36,1,true,(140201/500000)⟩, ⟨1,11,true,(319013/1000000)⟩, ⟨2,0,false,(389429/1000000)⟩, ⟨3,1,false,(400507/1000000)⟩, ⟨5,12,true,(345477/1000000)⟩, ⟨6,2,false,(46637/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((278601/1000000),(389429/1000000)), ((140201/500000),(400507/1000000)), ((664613/1000000),(704899/1000000)), ((37269/62500),(40221/62500)), ((101519/200000),(113203/200000)), ((64623/100000),(750769/1000000)), ((228449/1000000),(95333/250000)), ((3266/15625),(97809/250000)), ((617603/1000000),(29671/40000)), ((613661/1000000),(147377/200000)), ((244039/250000),1), ((319013/1000000),(20407/50000)), ((345477/1000000),(102253/250000)), ((183819/200000),1)]
def cutGroup11 : List Cut := [⟨6,3,true,(37269/62500)⟩, ⟨6,10,true,(956389/1000000)⟩, ⟨6,11,false,(20407/50000)⟩, ⟨7,2,false,(704899/1000000)⟩, ⟨7,4,false,(113203/200000)⟩, ⟨7,10,true,(244039/250000)⟩, ⟨10,3,false,(40221/62500)⟩, ⟨38,12,false,(102253/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨39,13,false,(990853/1000000)⟩, ⟨40,3,false,(5143/8000)⟩, ⟨40,5,false,(70697/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor14.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor14 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  exact coordinate_false p hbox hs hstate83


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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmmp
