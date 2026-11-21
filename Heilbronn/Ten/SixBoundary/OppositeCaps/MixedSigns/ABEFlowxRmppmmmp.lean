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

/-! The scalar contradiction of the AB/EF route Rmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmp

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

def facts : List SFact := [Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht11 (by rfl)
  let tb22 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: tb19
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht19 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨149, false, (13762993467/27500000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨134, false, (26732963609/31250000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2534071805161/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85654657699/250000000000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (2745599993711/11000000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (427837918743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((427837918743/1000000000000))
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
    cap_seed hs (3,5,9) true (145943/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((145943/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,5,9) true (145943/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((145943/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (827034887627/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((827034887627/1000000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (2534071805161/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2534071805161/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18922940851/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18922940851/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85654657699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85654657699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2745599993711/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2745599993711/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (1,3,4,7,9) true (26244/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(1,[145]), (-1,[149]), (-1,[459]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (5,9,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,1,8)
def clause : Clause := [[(-1,[145]), (-1,[148]), (1,[458]), (1,[158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,3,7,8,9⟩
def clause : Clause := [[(1,[347, 489]), (-1,[348, 479]), (-1,[349, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 5 8 9
def clause : Clause := [[(-1,[258, 139]), (-1,[589, 123]), (1,[289, 135]), (-1,[259, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(-1,[258, 479]), (1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 9 2 5 1 8
def clause : Clause := [[(-1,[125, 489]), (1,[158, 249]), (-1,[128, 459]), (-1,[258, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(1,[247, 489]), (-1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(1,[245, 579]), (-1,[257, 459]), (-1,[259, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,1,7,9⟩
def clause : Clause := [[(-1,[123, 379]), (-1,[237, 139]), (1,[239, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,5,1,9)
def clause : Clause := [[(1,[125]), (-1,[129]), (-1,[259]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 3 4 7 9 true (86/125) (38/125) (38/125) (26244/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,3,4) true (86/125) (118626063481/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,3,4) true (118626063481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 1 3 4 false
              [(-1,[2, 3]), (1,[2, 5]), (-1,[5])] ((-118626063481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 37, 33], ⟨347, false, (338317/1000000)⟩⟩, ⟨.polynomial 1, [2, 34, 28], ⟨579, false, (120919/500000)⟩⟩, ⟨.polynomial 2, [66, 56, 64, 59, 19], ⟨56, true, (60877/500000)⟩⟩, ⟨.polynomial 3, [67, 42, 64, 44, 22], ⟨358, true, (77419/500000)⟩⟩, ⟨.polynomial 4, [56, 42, 55, 45, 12], ⟨235, true, (142423/1000000)⟩⟩, ⟨.polynomial 5, [56, 44, 54, 45, 9], ⟨234, true, (101559/1000000)⟩⟩, ⟨.polynomial 6, [54, 36, 53, 39, 8], ⟨247, true, (34547/250000)⟩⟩, ⟨.polynomial 7, [55, 36, 54, 38, 9], ⟨249, true, (157907/500000)⟩⟩]
def state0 : List Endpoint := [⟨249, true, (157907/500000)⟩, ⟨247, true, (34547/250000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨235, true, (142423/1000000)⟩, ⟨358, true, (77419/500000)⟩, ⟨56, true, (60877/500000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 38, 48, 41, 10], ⟨347, true, (133351/1000000)⟩⟩, ⟨.polynomial 9, [50, 38, 49, 40, 11], ⟨349, true, (301303/1000000)⟩⟩, ⟨.polynomial 10, [50, 38, 49, 40, 9], ⟨148, true, (156001/1000000)⟩⟩, ⟨.polynomial 11, [75, 44, 70, 48, 20], ⟨57, true, (6907/50000)⟩⟩, ⟨.polynomial 12, [71, 37, 70, 43, 14], ⟨59, true, (1543/15625)⟩⟩, ⟨.polynomial 13, [61, 38, 59, 44, 15], ⟨259, true, (231281/1000000)⟩⟩, ⟨.polynomial 14, [52, 47, 51, 49, 23], ⟨157, true, (66699/500000)⟩⟩, ⟨.polynomial 15, [56, 40, 53, 46, 17], ⟨359, true, (300543/1000000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (300543/1000000)⟩, ⟨157, true, (66699/500000)⟩, ⟨259, true, (231281/1000000)⟩, ⟨59, true, (1543/15625)⟩, ⟨57, true, (6907/50000)⟩, ⟨148, true, (156001/1000000)⟩, ⟨349, true, (301303/1000000)⟩, ⟨347, true, (133351/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 47, 0, 49, 25], ⟨579, true, (20559/200000)⟩⟩, ⟨.polynomial 17, [80, 52, 75, 57, 24], ⟨14, true, (140567/1000000)⟩⟩, ⟨.polynomial 18, [81, 43, 73, 56, 21], ⟨15, true, (50683/500000)⟩⟩, ⟨.polynomial 19, [70, 44, 63, 57, 31], ⟨139, true, (47741/250000)⟩⟩, ⟨.polynomial 20, [67, 45, 64, 55, 32], ⟨149, true, (150551/1000000)⟩⟩, ⟨.polynomial 21, [61, 75, 10, 83, 60, 77, 25], ⟨46, true, (19503/200000)⟩⟩, ⟨.polynomial 22, [62, 64, 1, 72, 12, 67, 25], ⟨246, true, (15607/125000)⟩⟩, ⟨.polynomial 23, [58, 65, 48, 0, 54, 68, 23], ⟨256, true, (126891/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (126891/1000000)⟩, ⟨246, true, (15607/125000)⟩, ⟨46, true, (19503/200000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨139, true, (47741/250000)⟩, ⟨15, true, (50683/500000)⟩, ⟨14, true, (140567/1000000)⟩, ⟨579, true, (20559/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 2, 11, 1, 89, 58, 46], ⟨469, true, (20421/125000)⟩⟩, ⟨.polynomial 25, [89, 55, 6, 16, 88, 58, 32], ⟨47, true, (99051/1000000)⟩⟩, ⟨.polynomial 26, [90, 54, 22, 0, 87, 59, 25], ⟨58, true, (259419/1000000)⟩⟩, ⟨.polynomial 27, [91, 54, 14, 18, 87, 60, 32], ⟨47, true, (117303/1000000)⟩⟩, ⟨.polynomial 28, [66, 55, 53, 19, 8, 61, 33], ⟨147, true, (12703/125000)⟩⟩, ⟨.polynomial 29, [93, 8, 10, 19, 92, 60, 36], ⟨49, true, (52907/250000)⟩⟩, ⟨.polynomial 30, [24, 15, 77, 67, 81, 63, 38], ⟨257, true, (25181/250000)⟩⟩, ⟨.polynomial 31, [25, 55, 71, 73, 82, 6, 45], ⟨369, true, (28611/250000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (28611/250000)⟩, ⟨257, true, (25181/250000)⟩, ⟨49, true, (52907/250000)⟩, ⟨147, true, (12703/125000)⟩, ⟨47, true, (117303/1000000)⟩, ⟨58, true, (259419/1000000)⟩, ⟨47, true, (99051/1000000)⟩, ⟨469, true, (20421/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 20, 65], ⟨45, true, (348443/1000000)⟩⟩, ⟨.polynomial 33, [24, 70, 66], ⟨345, true, (319351/1000000)⟩⟩, ⟨.polynomial 34, [67, 5, 19], ⟨145, true, (164011/500000)⟩⟩, ⟨.polynomial 35, [68, 62, 18], ⟨459, true, (57759/200000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (335989/500000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (680649/1000000)⟩⟩, ⟨.polynomial 38, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨159, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (680649/1000000)⟩, ⟨134, false, (335989/500000)⟩, ⟨459, true, (57759/200000)⟩, ⟨145, true, (164011/500000)⟩, ⟨345, true, (319351/1000000)⟩, ⟨45, true, (348443/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [65, 19, 20, 108, 97, 86, 21], ⟨169, true, (127043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [65, 19, 40, 109, 104, 92, 39], ⟨368, true, (6777/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 87, 98, 110, 26, 91, 33], ⟨146, true, (101297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [65, 87, 98, 111, 3, 4], ⟨16, false, (103953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 88, 99, 112, 110, 41, 30], ⟨356, true, (227501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [64, 3, 101, 109, 111, 20], ⟨56, true, (123349/1000000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (123349/1000000)⟩, ⟨356, true, (227501/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨146, true, (101297/500000)⟩, ⟨368, true, (6777/50000)⟩, ⟨169, true, (127043/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨56, true, (123349/1000000)⟩, ⟨356, true, (227501/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨146, true, (101297/500000)⟩, ⟨368, true, (6777/50000)⟩, ⟨169, true, (127043/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (680649/1000000)⟩, ⟨134, false, (335989/500000)⟩, ⟨459, true, (57759/200000)⟩, ⟨145, true, (164011/500000)⟩, ⟨345, true, (319351/1000000)⟩, ⟨45, true, (348443/1000000)⟩, ⟨369, true, (28611/250000)⟩, ⟨257, true, (25181/250000)⟩, ⟨49, true, (52907/250000)⟩, ⟨147, true, (12703/125000)⟩, ⟨256, true, (126891/1000000)⟩, ⟨46, true, (19503/200000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨15, true, (50683/500000)⟩, ⟨14, true, (140567/1000000)⟩, ⟨359, true, (300543/1000000)⟩, ⟨349, true, (301303/1000000)⟩, ⟨347, true, (133351/1000000)⟩, ⟨249, true, (157907/500000)⟩, ⟨247, true, (34547/250000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨235, true, (142423/1000000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2534071805161/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 29, 30, 32, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 80, 81, 84, 85, 86, 87, 88, 90, 92, 93, 95, 97, 98, 99, 101, 102, 103, 104, 110, 111, 112, 114] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [44, 4, 70, 73, 21, 59, 52], ⟨156, true, (36543/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [43, 57, 16, 28, 69, 10, 9], ⟨137, false, (109629/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [44, 58, 17, 29, 65, 22, 53], ⟨179, true, (31739/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 8, 65, 67, 68, 29], ⟨246, true, (26581/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 9, 66, 68, 32, 65, 28], ⟨346, true, (97323/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 10, 67, 69, 46, 25], ⟨146, false, (560261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [42, 62, 64, 31, 81, 19], ⟨57, true, (150457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [43, 63, 65, 32, 81, 29, 28], ⟨17, true, (69913/500000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (69913/500000)⟩, ⟨57, true, (150457/1000000)⟩, ⟨146, false, (560261/1000000)⟩, ⟨346, true, (97323/500000)⟩, ⟨246, true, (26581/200000)⟩, ⟨179, true, (31739/250000)⟩, ⟨137, false, (109629/200000)⟩, ⟨156, true, (36543/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [44, 64, 66, 33, 69, 42], ⟨147, false, (254913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [45, 65, 67, 34, 68, 20], ⟨157, true, (142093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [46, 66, 68, 35, 33, 20], ⟨579, true, (104533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [45, 1, 28, 67, 39, 40, 79], ⟨237, true, (2201/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [46, 2, 29, 68, 24, 73], ⟨347, true, (72867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [46, 2, 66, 69, 26, 29], ⟨47, true, (121743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [47, 3, 67, 70, 33, 14, 83], ⟨67, true, (1007/10000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [48, 4, 68, 71, 11, 33, 77], ⟨267, true, (27529/250000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (27529/250000)⟩, ⟨67, true, (1007/10000)⟩, ⟨47, true, (121743/1000000)⟩, ⟨347, true, (72867/500000)⟩, ⟨237, true, (2201/15625)⟩, ⟨579, true, (104533/1000000)⟩, ⟨157, true, (142093/1000000)⟩, ⟨147, false, (254913/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [49, 5, 69, 72, 11, 17, 30], ⟨367, true, (31723/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [50, 6, 70, 73, 28, 37], ⟨147, true, (26007/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [51, 7, 71, 74, 52, 69], ⟨157, false, (34603/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [52, 8, 72, 75, 22, 18, 24], ⟨167, true, (157603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,9, false⟩, [53, 9, 73, 76, 52, 26], ⟨179, false, (337021/1000000)⟩⟩, ⟨.polynomial 42, [19, 0], ⟨139, false, (342871/500000)⟩⟩, ⟨.polynomial 43, [95, 41, 17], ⟨34, true, (385161/1000000)⟩⟩, ⟨.polynomial 44, [96, 8, 6], ⟨37, true, (70463/200000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (70463/200000)⟩, ⟨34, true, (385161/1000000)⟩, ⟨139, false, (342871/500000)⟩, ⟨179, false, (337021/1000000)⟩, ⟨167, true, (157603/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, true, (26007/250000)⟩, ⟨367, true, (31723/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [97, 94, 28], ⟨38, true, (16077/50000)⟩⟩, ⟨.polynomial 46, [11, 18, 81], ⟨45, true, (913/2500)⟩⟩, ⟨.polynomial 47, [44, 90, 25], ⟨125, true, (201303/500000)⟩⟩, ⟨.polynomial 48, [91, 11, 7], ⟨127, true, (360719/1000000)⟩⟩, ⟨.polynomial 49, [92, 90, 33], ⟨129, true, (313043/1000000)⟩⟩, ⟨.polynomial 0, [16, 87, 85], ⟨345, true, (165867/500000)⟩⟩, ⟨.polynomial 50, [86, 12, 20], ⟨145, true, (339121/1000000)⟩⟩, ⟨.polynomial 1, [87, 84, 20], ⟨459, true, (290533/1000000)⟩⟩]
def state9 : List Endpoint := [⟨459, true, (290533/1000000)⟩, ⟨145, true, (339121/1000000)⟩, ⟨345, true, (165867/500000)⟩, ⟨129, true, (313043/1000000)⟩, ⟨127, true, (360719/1000000)⟩, ⟨125, true, (201303/500000)⟩, ⟨45, true, (913/2500)⟩, ⟨38, true, (16077/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨459, true, (290533/1000000)⟩, ⟨145, true, (339121/1000000)⟩, ⟨345, true, (165867/500000)⟩, ⟨129, true, (313043/1000000)⟩, ⟨127, true, (360719/1000000)⟩, ⟨125, true, (201303/500000)⟩, ⟨45, true, (913/2500)⟩, ⟨38, true, (16077/50000)⟩, ⟨37, true, (70463/200000)⟩, ⟨34, true, (385161/1000000)⟩, ⟨139, false, (342871/500000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, true, (26007/250000)⟩, ⟨47, true, (121743/1000000)⟩, ⟨237, true, (2201/15625)⟩, ⟨147, false, (254913/1000000)⟩, ⟨17, true, (69913/500000)⟩, ⟨146, false, (560261/1000000)⟩, ⟨179, true, (31739/250000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (680649/1000000)⟩, ⟨134, false, (335989/500000)⟩, ⟨257, true, (25181/250000)⟩, ⟨256, true, (126891/1000000)⟩, ⟨46, true, (19503/200000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨15, true, (50683/500000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 20, 23, 24, 26, 29, 34, 38, 39, 40, 41, 47, 50, 51, 52, 53, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [72, 59, 7, 2, 46], ⟨358, true, (95369/500000)⟩⟩, ⟨.polynomial 51, [72, 0, 8, 59, 46], ⟨138, true, (47327/200000)⟩⟩, ⟨.polynomial 4, [31, 60, 68, 4, 25], ⟨235, true, (209231/1000000)⟩⟩, ⟨.polynomial 52, [12, 56, 16, 62, 34], ⟨48, true, (69671/500000)⟩⟩, ⟨.polynomial 9, [6, 31, 64, 4, 38], ⟨349, true, (17869/50000)⟩⟩, ⟨.polynomial 53, [7, 57, 0, 60, 38], ⟨347, true, (74897/500000)⟩⟩, ⟨.polynomial 10, [66, 59, 65, 18, 37], ⟨148, true, (19879/125000)⟩⟩, ⟨.polynomial 54, [8, 59, 62, 34, 40], ⟨147, true, (106441/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (106441/1000000)⟩, ⟨148, true, (19879/125000)⟩, ⟨347, true, (74897/500000)⟩, ⟨349, true, (17869/50000)⟩, ⟨48, true, (69671/500000)⟩, ⟨235, true, (209231/1000000)⟩, ⟨138, true, (47327/200000)⟩, ⟨358, true, (95369/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [80, 63, 14, 65, 44], ⟨57, true, (153429/1000000)⟩⟩, ⟨.polynomial 12, [15, 60, 37, 9, 43], ⟨59, true, (60337/500000)⟩⟩, ⟨.polynomial 14, [68, 65, 67, 11, 46], ⟨157, true, (72031/500000)⟩⟩, ⟨.polynomial 15, [13, 62, 69, 11, 45], ⟨359, true, (160129/500000)⟩⟩, ⟨.polynomial 16, [69, 12, 0, 67, 48], ⟨579, true, (54169/500000)⟩⟩, ⟨.polynomial 17, [84, 14, 41, 73, 35], ⟨14, true, (26209/125000)⟩⟩, ⟨.polynomial 55, [85, 7, 0, 12, 37], ⟨18, true, (17483/125000)⟩⟩, ⟨.polynomial 18, [86, 66, 83, 73, 25], ⟨15, true, (20399/200000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (20399/200000)⟩, ⟨18, true, (17483/125000)⟩, ⟨14, true, (26209/125000)⟩, ⟨579, true, (54169/500000)⟩, ⟨359, true, (160129/500000)⟩, ⟨157, true, (72031/500000)⟩, ⟨59, true, (60337/500000)⟩, ⟨57, true, (153429/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [82, 43, 19, 76, 57], ⟨139, true, (219929/1000000)⟩⟩, ⟨.polynomial 20, [80, 68, 20, 18, 56], ⟨149, true, (23099/125000)⟩⟩, ⟨.polynomial 57, [42, 10, 22, 73, 29], ⟨247, true, (159913/1000000)⟩⟩, ⟨.polynomial 58, [21, 88, 20, 89, 77, 45, 42], ⟨56, true, (32299/200000)⟩⟩, ⟨.polynomial 59, [22, 87, 74, 90, 79, 0, 55], ⟨46, true, (27141/250000)⟩⟩, ⟨.polynomial 60, [3, 91, 4, 0, 16, 90, 44], ⟨69, true, (55283/500000)⟩⟩, ⟨.polynomial 61, [24, 7, 23, 29, 80, 18, 45], ⟨58, true, (82353/250000)⟩⟩, ⟨.polynomial 62, [22, 96, 0, 88, 30, 48, 68], ⟨268, true, (102771/1000000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (102771/1000000)⟩, ⟨58, true, (82353/250000)⟩, ⟨69, true, (55283/500000)⟩, ⟨46, true, (27141/250000)⟩, ⟨56, true, (32299/200000)⟩, ⟨247, true, (159913/1000000)⟩, ⟨149, true, (23099/125000)⟩, ⟨139, true, (219929/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [26, 86, 25, 89, 84, 49, 46], ⟨246, true, (180121/1000000)⟩⟩, ⟨.polynomial 23, [26, 86, 76, 0, 25, 87, 57], ⟨256, true, (6019/40000)⟩⟩, ⟨.polynomial 64, [89, 14, 8, 23, 29, 28, 48], ⟨249, true, (222749/500000)⟩⟩, ⟨.polynomial 65, [19, 26, 80, 85, 20, 84, 63], ⟨178, true, (3771/25000)⟩⟩, ⟨.polynomial 66, [34, 11, 28, 99, 18, 88, 50], ⟨49, true, (160609/500000)⟩⟩, ⟨.polynomial 67, [101, 22, 28, 15, 36, 30, 52], ⟨58, true, (85017/250000)⟩⟩, ⟨.polynomial 25, [102, 22, 14, 24, 101, 85, 52], ⟨47, true, (17341/125000)⟩⟩, ⟨.polynomial 68, [36, 83, 82, 12, 34, 86, 46], ⟨259, true, (319431/1000000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (319431/1000000)⟩, ⟨47, true, (17341/125000)⟩, ⟨58, true, (85017/250000)⟩, ⟨49, true, (160609/500000)⟩, ⟨178, true, (3771/25000)⟩, ⟨249, true, (222749/500000)⟩, ⟨256, true, (6019/40000)⟩, ⟨246, true, (180121/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [37, 84, 83, 13, 35, 87, 70], ⟨147, true, (111587/1000000)⟩⟩, ⟨.polynomial 30, [62, 22, 96, 90, 99, 88, 56], ⟨257, true, (64919/500000)⟩⟩, ⟨.polynomial 69, [36, 52, 92, 86, 94, 21, 68], ⟨379, true, (65423/250000)⟩⟩, ⟨.polynomial 32, [4, 26, 90], ⟨45, true, (385157/1000000)⟩⟩, ⟨.polynomial 70, [15, 55, 53], ⟨14, false, (659603/1000000)⟩⟩, ⟨.polynomial 71, [18, 3, 92], ⟨245, true, (382751/1000000)⟩⟩, ⟨.polynomial 33, [32, 95, 93], ⟨345, true, (167897/500000)⟩⟩, ⟨.polynomial 72, [61, 27, 59], ⟨139, false, (609391/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, false, (609391/1000000)⟩, ⟨345, true, (167897/500000)⟩, ⟨245, true, (382751/1000000)⟩, ⟨14, false, (659603/1000000)⟩, ⟨45, true, (385157/1000000)⟩, ⟨379, true, (65423/250000)⟩, ⟨257, true, (64919/500000)⟩, ⟨147, true, (111587/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [95, 7, 29], ⟨145, true, (348649/1000000)⟩⟩, ⟨.polynomial 73, [75, 41, 61], ⟨149, false, (483963/1000000)⟩⟩, ⟨.polynomial 35, [97, 94, 29], ⟨459, true, (147169/500000)⟩⟩, ⟨.polynomial 74, [64], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 75, [3, 65], ⟨158, true, (263787/1000000)⟩⟩, ⟨.polynomial 76, [2, 66], ⟨589, true, (44539/200000)⟩⟩, ⟨.polynomial 77, [8, 67], ⟨258, true, (72397/250000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (651351/1000000)⟩⟩]
def state15 : List Endpoint := [⟨134, false, (651351/1000000)⟩, ⟨258, true, (72397/250000)⟩, ⟨589, true, (44539/200000)⟩, ⟨158, true, (263787/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, true, (147169/500000)⟩, ⟨149, false, (483963/1000000)⟩, ⟨145, true, (348649/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [9], ⟨135, false, (332103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [98, 23, 29, 122, 56, 113, 5], ⟨368, true, (157261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [99, 24, 30, 123, 118, 53, 101], ⟨169, true, (144501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [99, 27, 118, 124, 37, 114, 44], ⟨146, true, (224691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [100, 28, 119, 125, 68, 56, 24], ⟨167, true, (178011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [100, 114, 31, 126, 125, 50, 41], ⟨356, true, (275511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [101, 115, 32, 127, 62, 68, 19], ⟨367, true, (97851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [102, 116, 33, 128, 25, 8, 9], ⟨568, true, (255191/1000000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (255191/1000000)⟩, ⟨367, true, (97851/500000)⟩, ⟨356, true, (275511/1000000)⟩, ⟨167, true, (178011/1000000)⟩, ⟨146, true, (224691/1000000)⟩, ⟨169, true, (144501/1000000)⟩, ⟨368, true, (157261/1000000)⟩, ⟨135, false, (332103/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨568, true, (255191/1000000)⟩, ⟨367, true, (97851/500000)⟩, ⟨356, true, (275511/1000000)⟩, ⟨167, true, (178011/1000000)⟩, ⟨146, true, (224691/1000000)⟩, ⟨169, true, (144501/1000000)⟩, ⟨368, true, (157261/1000000)⟩, ⟨135, false, (332103/500000)⟩, ⟨134, false, (651351/1000000)⟩, ⟨258, true, (72397/250000)⟩, ⟨158, true, (263787/1000000)⟩, ⟨459, true, (147169/500000)⟩, ⟨149, false, (483963/1000000)⟩, ⟨145, true, (348649/1000000)⟩, ⟨139, false, (609391/1000000)⟩, ⟨345, true, (167897/500000)⟩, ⟨245, true, (382751/1000000)⟩, ⟨14, false, (659603/1000000)⟩, ⟨45, true, (385157/1000000)⟩, ⟨257, true, (64919/500000)⟩, ⟨147, true, (111587/1000000)⟩, ⟨259, true, (319431/1000000)⟩, ⟨49, true, (160609/500000)⟩, ⟨249, true, (222749/500000)⟩, ⟨256, true, (6019/40000)⟩, ⟨246, true, (180121/1000000)⟩, ⟨69, true, (55283/500000)⟩, ⟨46, true, (27141/250000)⟩, ⟨56, true, (32299/200000)⟩, ⟨247, true, (159913/1000000)⟩, ⟨149, true, (23099/125000)⟩, ⟨139, true, (219929/1000000)⟩, ⟨15, true, (20399/200000)⟩, ⟨359, true, (160129/500000)⟩, ⟨347, true, (74897/500000)⟩, ⟨235, true, (209231/1000000)⟩, ⟨129, true, (313043/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (101559/1000000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19992320569/40000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 44, 50, 53, 59, 67, 71, 75, 76, 77, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [57, 2, 28, 82, 17, 8, 13], ⟨146, false, (550003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [57, 7, 80, 83, 62, 36, 10], ⟨256, false, (192377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 8, 81, 84, 34, 72, 12], ⟨156, true, (23571/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [57, 70, 22, 32, 81, 11, 10], ⟨137, false, (532781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 71, 23, 33, 40, 34, 67], ⟨179, true, (140611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [53, 72, 74, 39, 89, 23], ⟨57, true, (156969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [54, 73, 75, 40, 76, 19], ⟨157, true, (18219/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [55, 74, 76, 41, 40, 18], ⟨579, true, (109013/1000000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (109013/1000000)⟩, ⟨157, true, (18219/125000)⟩, ⟨57, true, (156969/1000000)⟩, ⟨179, true, (140611/1000000)⟩, ⟨137, false, (532781/1000000)⟩, ⟨156, true, (23571/125000)⟩, ⟨256, false, (192377/500000)⟩, ⟨146, false, (550003/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 1, 28, 75, 50, 43, 86], ⟨237, true, (6233/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [55, 2, 29, 76, 61, 59, 45], ⟨279, false, (31013/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [56, 3, 30, 77, 25, 82], ⟨347, true, (1941/12500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [56, 3, 75, 78, 29, 33], ⟨47, true, (76773/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [57, 4, 76, 79, 39, 40, 38], ⟨67, true, (15063/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [58, 5, 77, 80, 29, 36], ⟨247, true, (90019/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [59, 6, 78, 81, 39, 38, 87], ⟨267, true, (127691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [60, 7, 79, 82, 28, 45], ⟨147, true, (23191/200000)⟩⟩]
def state18 : List Endpoint := [⟨147, true, (23191/200000)⟩, ⟨267, true, (127691/1000000)⟩, ⟨247, true, (90019/500000)⟩, ⟨67, true, (15063/125000)⟩, ⟨47, true, (76773/500000)⟩, ⟨347, true, (1941/12500)⟩, ⟨279, false, (31013/50000)⟩, ⟨237, true, (6233/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,9, false⟩, [61, 8, 80, 83, 28, 56], ⟨179, false, (327689/1000000)⟩⟩, ⟨.polynomial 78, [99, 45, 19], ⟨35, true, (265003/500000)⟩⟩, ⟨.polynomial 44, [100, 5, 19], ⟨37, true, (204603/500000)⟩⟩, ⟨.polynomial 45, [101, 98, 25], ⟨38, true, (343261/1000000)⟩⟩, ⟨.polynomial 46, [8, 14, 87], ⟨45, true, (80703/200000)⟩⟩, ⟨.polynomial 79, [7, 40, 88], ⟨245, true, (100719/250000)⟩⟩, ⟨.polynomial 47, [46, 96, 19], ⟨125, true, (432043/1000000)⟩⟩, ⟨.polynomial 48, [97, 8, 26], ⟨127, true, (199351/500000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (199351/500000)⟩, ⟨125, true, (432043/1000000)⟩, ⟨245, true, (100719/250000)⟩, ⟨45, true, (80703/200000)⟩, ⟨38, true, (343261/1000000)⟩, ⟨37, true, (204603/500000)⟩, ⟨35, true, (265003/500000)⟩, ⟨179, false, (327689/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [98, 97, 29], ⟨129, true, (330501/1000000)⟩⟩, ⟨.polynomial 0, [14, 94, 92], ⟨345, true, (2133/6250)⟩⟩, ⟨.polynomial 50, [93, 10, 19], ⟨145, true, (354707/1000000)⟩⟩, ⟨.polynomial 1, [94, 91, 19], ⟨459, true, (295013/1000000)⟩⟩, ⟨.polynomial 3, [10, 99, 8, 2, 86], ⟨358, true, (207291/1000000)⟩⟩, ⟨.polynomial 51, [112, 0, 9, 99, 86], ⟨138, true, (1269/5000)⟩⟩, ⟨.polynomial 4, [72, 100, 108, 4, 38], ⟨235, true, (43989/200000)⟩⟩, ⟨.polynomial 80, [0, 102, 107, 5, 78], ⟨234, true, (51967/500000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (51967/500000)⟩, ⟨235, true, (43989/200000)⟩, ⟨138, true, (1269/5000)⟩, ⟨358, true, (207291/1000000)⟩, ⟨459, true, (295013/1000000)⟩, ⟨145, true, (354707/1000000)⟩, ⟨345, true, (2133/6250)⟩, ⟨129, true, (330501/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 81, [1, 63, 110, 65, 39], ⟨239, true, (207351/1000000)⟩⟩, ⟨.polynomial 8, [7, 17, 105, 100, 79], ⟨347, true, (79641/500000)⟩⟩, ⟨.polynomial 9, [8, 64, 106, 6, 80], ⟨349, true, (193199/500000)⟩⟩, ⟨.polynomial 10, [107, 100, 106, 19, 79], ⟨148, true, (162311/1000000)⟩⟩, ⟨.polynomial 54, [9, 100, 103, 66, 81], ⟨147, true, (117271/1000000)⟩⟩, ⟨.polynomial 11, [19, 104, 16, 106, 85], ⟨57, true, (82791/500000)⟩⟩, ⟨.polynomial 12, [17, 101, 70, 10, 84], ⟨59, true, (4021/31250)⟩⟩, ⟨.polynomial 14, [109, 106, 108, 12, 87], ⟨157, true, (73413/500000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (73413/500000)⟩, ⟨59, true, (4021/31250)⟩, ⟨57, true, (82791/500000)⟩, ⟨147, true, (117271/1000000)⟩, ⟨148, true, (162311/1000000)⟩, ⟨349, true, (193199/500000)⟩, ⟨347, true, (79641/500000)⟩, ⟨239, true, (207351/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨157, true, (73413/500000)⟩, ⟨59, true, (4021/31250)⟩, ⟨57, true, (82791/500000)⟩, ⟨147, true, (117271/1000000)⟩, ⟨148, true, (162311/1000000)⟩, ⟨349, true, (193199/500000)⟩, ⟨347, true, (79641/500000)⟩, ⟨239, true, (207351/1000000)⟩, ⟨234, true, (51967/500000)⟩, ⟨235, true, (43989/200000)⟩, ⟨138, true, (1269/5000)⟩, ⟨358, true, (207291/1000000)⟩, ⟨459, true, (295013/1000000)⟩, ⟨145, true, (354707/1000000)⟩, ⟨345, true, (2133/6250)⟩, ⟨129, true, (330501/1000000)⟩, ⟨127, true, (199351/500000)⟩, ⟨125, true, (432043/1000000)⟩, ⟨245, true, (100719/250000)⟩, ⟨45, true, (80703/200000)⟩, ⟨38, true, (343261/1000000)⟩, ⟨37, true, (204603/500000)⟩, ⟨35, true, (265003/500000)⟩, ⟨179, false, (327689/1000000)⟩, ⟨279, false, (31013/50000)⟩, ⟨237, true, (6233/40000)⟩, ⟨179, true, (140611/1000000)⟩, ⟨137, false, (532781/1000000)⟩, ⟨256, false, (192377/500000)⟩, ⟨146, false, (550003/1000000)⟩, ⟨568, true, (255191/1000000)⟩, ⟨356, true, (275511/1000000)⟩, ⟨146, true, (224691/1000000)⟩, ⟨169, true, (144501/1000000)⟩, ⟨368, true, (157261/1000000)⟩, ⟨135, false, (332103/500000)⟩, ⟨134, false, (651351/1000000)⟩, ⟨158, true, (263787/1000000)⟩, ⟨149, false, (483963/1000000)⟩, ⟨139, false, (609391/1000000)⟩, ⟨257, true, (64919/500000)⟩, ⟨259, true, (319431/1000000)⟩, ⟨256, true, (6019/40000)⟩, ⟨46, true, (27141/250000)⟩, ⟨149, true, (23099/125000)⟩, ⟨15, true, (20399/200000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 35, 36, 38, 39, 40, 42, 44, 45, 46, 47, 48, 50, 52, 54, 59, 61, 64, 67, 70, 72, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [14, 71, 78, 12, 54], ⟨359, true, (325981/1000000)⟩⟩, ⟨.polynomial 16, [78, 13, 0, 76, 57], ⟨579, true, (27537/250000)⟩⟩, ⟨.polynomial 17, [93, 15, 47, 82, 37], ⟨14, true, (221859/1000000)⟩⟩, ⟨.polynomial 18, [94, 74, 91, 81, 42], ⟨15, true, (57387/500000)⟩⟩, ⟨.polynomial 56, [90, 48, 19, 84, 65], ⟨139, true, (240517/1000000)⟩⟩, ⟨.polynomial 20, [88, 76, 20, 18, 64], ⟨149, true, (198179/1000000)⟩⟩, ⟨.polynomial 57, [46, 9, 22, 81, 52], ⟨247, true, (47237/250000)⟩⟩, ⟨.polynomial 58, [21, 96, 20, 97, 85, 50, 43], ⟨56, true, (89111/500000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (89111/500000)⟩, ⟨247, true, (47237/250000)⟩, ⟨149, true, (198179/1000000)⟩, ⟨139, true, (240517/1000000)⟩, ⟨15, true, (57387/500000)⟩, ⟨14, true, (221859/1000000)⟩, ⟨579, true, (27537/250000)⟩, ⟨359, true, (325981/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [22, 95, 82, 98, 87, 0, 63], ⟨46, true, (11343/100000)⟩⟩, ⟨.polynomial 60, [3, 99, 4, 0, 14, 98, 45], ⟨69, true, (125351/1000000)⟩⟩, ⟨.polynomial 63, [24, 92, 23, 95, 90, 52, 45], ⟨246, true, (51237/250000)⟩⟩, ⟨.polynomial 82, [48, 96, 21, 53, 22, 93, 46], ⟨268, true, (1929/15625)⟩⟩, ⟨.polynomial 23, [25, 93, 83, 1, 24, 94, 40], ⟨149, true, (25823/125000)⟩⟩, ⟨.polynomial 23, [26, 94, 84, 2, 25, 95, 51], ⟨256, true, (32847/200000)⟩⟩, ⟨.polynomial 83, [28, 29, 27, 21, 94, 55, 49], ⟨249, true, (127187/250000)⟩⟩, ⟨.polynomial 66, [34, 10, 27, 106, 16, 95, 50], ⟨49, true, (9049/25000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (9049/25000)⟩, ⟨249, true, (127187/250000)⟩, ⟨256, true, (32847/200000)⟩, ⟨149, true, (25823/125000)⟩, ⟨268, true, (1929/15625)⟩, ⟨246, true, (51237/250000)⟩, ⟨69, true, (125351/1000000)⟩, ⟨46, true, (11343/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [38, 20, 27, 13, 36, 29, 52], ⟨58, true, (389609/1000000)⟩⟩, ⟨.polynomial 25, [39, 20, 13, 23, 108, 92, 52], ⟨47, true, (32033/200000)⟩⟩, ⟨.polynomial 68, [35, 90, 89, 11, 33, 93, 65], ⟨259, true, (347133/1000000)⟩⟩, ⟨.polynomial 68, [36, 91, 90, 12, 34, 94, 77], ⟨147, true, (7579/62500)⟩⟩, ⟨.polynomial 30, [28, 20, 103, 97, 106, 95, 56], ⟨257, true, (33729/250000)⟩⟩, ⟨.polynomial 84, [39, 54, 33, 103, 2, 53, 81], ⟨156, true, (7677/40000)⟩⟩, ⟨.polynomial 85, [100, 109, 18, 56, 113, 52, 87], ⟨168, true, (153559/1000000)⟩⟩, ⟨.polynomial 69, [37, 49, 101, 95, 103, 21, 77], ⟨379, true, (274501/1000000)⟩⟩]
def state24 : List Endpoint := [⟨379, true, (274501/1000000)⟩, ⟨168, true, (153559/1000000)⟩, ⟨156, true, (7677/40000)⟩, ⟨257, true, (33729/250000)⟩, ⟨147, true, (7579/62500)⟩, ⟨259, true, (347133/1000000)⟩, ⟨47, true, (32033/200000)⟩, ⟨58, true, (389609/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 86, [114, 16, 55], ⟨35, true, (546733/1000000)⟩⟩, ⟨.polynomial 32, [7, 27, 100], ⟨45, true, (418747/1000000)⟩⟩, ⟨.polynomial 70, [17, 74, 55], ⟨14, false, (644479/1000000)⟩⟩, ⟨.polynomial 71, [20, 6, 102], ⟨245, true, (13027/31250)⟩⟩, ⟨.polynomial 87, [17, 110, 60], ⟨124, true, (522639/1000000)⟩⟩, ⟨.polynomial 88, [15, 111, 7], ⟨125, true, (11229/25000)⟩⟩, ⟨.polynomial 89, [9, 54, 81], ⟨259, false, (363591/500000)⟩⟩, ⟨.polynomial 90, [113, 19, 8], ⟨128, true, (74003/200000)⟩⟩]
def state25 : List Endpoint := [⟨128, true, (74003/200000)⟩, ⟨259, false, (363591/500000)⟩, ⟨125, true, (11229/25000)⟩, ⟨124, true, (522639/1000000)⟩, ⟨245, true, (13027/31250)⟩, ⟨14, false, (644479/1000000)⟩, ⟨45, true, (418747/1000000)⟩, ⟨35, true, (546733/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨128, true, (74003/200000)⟩, ⟨259, false, (363591/500000)⟩, ⟨125, true, (11229/25000)⟩, ⟨124, true, (522639/1000000)⟩, ⟨245, true, (13027/31250)⟩, ⟨14, false, (644479/1000000)⟩, ⟨45, true, (418747/1000000)⟩, ⟨35, true, (546733/1000000)⟩, ⟨379, true, (274501/1000000)⟩, ⟨257, true, (33729/250000)⟩, ⟨147, true, (7579/62500)⟩, ⟨259, true, (347133/1000000)⟩, ⟨58, true, (389609/1000000)⟩, ⟨49, true, (9049/25000)⟩, ⟨249, true, (127187/250000)⟩, ⟨256, true, (32847/200000)⟩, ⟨149, true, (25823/125000)⟩, ⟨268, true, (1929/15625)⟩, ⟨246, true, (51237/250000)⟩, ⟨69, true, (125351/1000000)⟩, ⟨46, true, (11343/100000)⟩, ⟨56, true, (89111/500000)⟩, ⟨247, true, (47237/250000)⟩, ⟨139, true, (240517/1000000)⟩, ⟨15, true, (57387/500000)⟩, ⟨14, true, (221859/1000000)⟩, ⟨579, true, (27537/250000)⟩, ⟨359, true, (325981/1000000)⟩, ⟨157, true, (73413/500000)⟩, ⟨148, true, (162311/1000000)⟩, ⟨349, true, (193199/500000)⟩, ⟨347, true, (79641/500000)⟩, ⟨234, true, (51967/500000)⟩, ⟨235, true, (43989/200000)⟩, ⟨358, true, (207291/1000000)⟩, ⟨459, true, (295013/1000000)⟩, ⟨129, true, (330501/1000000)⟩, ⟨38, true, (343261/1000000)⟩, ⟨37, true, (204603/500000)⟩, ⟨179, false, (327689/1000000)⟩, ⟨237, true, (6233/40000)⟩, ⟨137, false, (532781/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 36, 37, 38, 40, 41, 43, 44, 47, 52, 53, 55, 57, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [31, 72, 70], ⟨345, true, (172641/500000)⟩⟩, ⟨.polynomial 91, [42, 9, 40], ⟨139, false, (585969/1000000)⟩⟩, ⟨.polynomial 34, [72, 12, 30], ⟨145, true, (36109/100000)⟩⟩, ⟨.polynomial 92, [0, 49, 32], ⟨158, true, (274401/1000000)⟩⟩, ⟨.polynomial 73, [54, 39, 49], ⟨149, false, (479483/1000000)⟩⟩, ⟨.polynomial 35, [75, 72, 31], ⟨459, true, (74037/250000)⟩⟩, ⟨.polynomial 76, [0, 52], ⟨589, true, (44813/200000)⟩⟩, ⟨.polynomial 77, [11, 53], ⟨258, true, (157699/500000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (157699/500000)⟩, ⟨589, true, (44813/200000)⟩, ⟨459, true, (74037/250000)⟩, ⟨149, false, (479483/1000000)⟩, ⟨158, true, (274401/1000000)⟩, ⟨145, true, (36109/100000)⟩, ⟨139, false, (585969/1000000)⟩, ⟨345, true, (172641/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [5], ⟨134, false, (63891/100000)⟩⟩, ⟨.polynomial 37, [8], ⟨135, false, (327359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [75, 28, 30, 96, 34, 12, 7], ⟨156, true, (202943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [75, 26, 32, 97, 48, 89, 45], ⟨368, true, (167971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [76, 27, 33, 98, 94, 48, 78], ⟨169, true, (19293/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 30, 94, 99, 38, 16, 42], ⟨146, true, (117329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 90, 33, 100, 21, 47, 41], ⟨356, true, (291377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 91, 34, 101, 53, 55, 23], ⟨367, true, (54307/250000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (54307/250000)⟩, ⟨356, true, (291377/1000000)⟩, ⟨146, true, (117329/500000)⟩, ⟨169, true, (19293/125000)⟩, ⟨368, true, (167971/1000000)⟩, ⟨156, true, (202943/1000000)⟩, ⟨135, false, (327359/500000)⟩, ⟨134, false, (63891/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [78, 92, 35, 102, 28, 8, 9], ⟨568, true, (271703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [77, 2, 38, 101, 22, 8, 14], ⟨146, false, (535559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [77, 6, 99, 102, 82, 51, 10], ⟨256, false, (18941/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [76, 89, 28, 41, 99, 10, 9], ⟨137, false, (130977/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [77, 90, 29, 42, 56, 36, 86], ⟨179, true, (74003/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 8, 97, 98, 53, 96, 51], ⟨346, true, (210081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [74, 92, 94, 53, 29, 28], ⟨57, true, (137/800)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [75, 93, 95, 54, 55, 80], ⟨247, false, (420423/1000000)⟩⟩]
def state28 : List Endpoint := [⟨247, false, (420423/1000000)⟩, ⟨57, true, (137/800)⟩, ⟨346, true, (210081/1000000)⟩, ⟨179, true, (74003/500000)⟩, ⟨137, false, (130977/250000)⟩, ⟨256, false, (18941/50000)⟩, ⟨146, false, (535559/1000000)⟩, ⟨568, true, (271703/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [76, 94, 96, 55, 97, 21], ⟨157, true, (73979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [77, 95, 97, 56, 52, 19], ⟨579, true, (110349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [76, 1, 36, 96, 58, 59, 106], ⟨237, true, (161687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [77, 2, 37, 97, 82, 28, 63], ⟨279, false, (614321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [78, 3, 38, 98, 27, 103], ⟨347, true, (163653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [78, 3, 96, 99, 35, 42], ⟨47, true, (169703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [79, 4, 97, 100, 50, 51, 49], ⟨67, true, (26021/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [80, 5, 98, 101, 35, 45], ⟨247, true, (100601/500000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (100601/500000)⟩, ⟨67, true, (26021/200000)⟩, ⟨47, true, (169703/1000000)⟩, ⟨347, true, (163653/1000000)⟩, ⟨279, false, (614321/1000000)⟩, ⟨237, true, (161687/1000000)⟩, ⟨579, true, (110349/1000000)⟩, ⟨157, true, (73979/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [81, 6, 99, 102, 29, 48], ⟨147, true, (30849/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,9, false⟩, [82, 7, 100, 103, 28, 78], ⟨179, false, (325157/1000000)⟩⟩, ⟨.polynomial 78, [118, 55, 19], ⟨35, true, (562599/1000000)⟩⟩, ⟨.polynomial 44, [119, 4, 19], ⟨37, true, (440333/1000000)⟩⟩, ⟨.polynomial 45, [120, 117, 24], ⟨38, true, (353971/1000000)⟩⟩, ⟨.polynomial 46, [7, 14, 107], ⟨45, true, (433953/1000000)⟩⟩, ⟨.polynomial 79, [6, 47, 108], ⟨245, true, (214559/500000)⟩⟩, ⟨.polynomial 93, [57, 116, 25], ⟨124, true, (266303/500000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (266303/500000)⟩, ⟨245, true, (214559/500000)⟩, ⟨45, true, (433953/1000000)⟩, ⟨38, true, (353971/1000000)⟩, ⟨37, true, (440333/1000000)⟩, ⟨35, true, (562599/1000000)⟩, ⟨179, false, (325157/1000000)⟩, ⟨147, true, (30849/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨124, true, (266303/500000)⟩, ⟨245, true, (214559/500000)⟩, ⟨45, true, (433953/1000000)⟩, ⟨38, true, (353971/1000000)⟩, ⟨37, true, (440333/1000000)⟩, ⟨35, true, (562599/1000000)⟩, ⟨179, false, (325157/1000000)⟩, ⟨147, true, (30849/250000)⟩, ⟨67, true, (26021/200000)⟩, ⟨347, true, (163653/1000000)⟩, ⟨279, false, (614321/1000000)⟩, ⟨237, true, (161687/1000000)⟩, ⟨579, true, (110349/1000000)⟩, ⟨157, true, (73979/500000)⟩, ⟨247, false, (420423/1000000)⟩, ⟨346, true, (210081/1000000)⟩, ⟨179, true, (74003/500000)⟩, ⟨137, false, (130977/250000)⟩, ⟨256, false, (18941/50000)⟩, ⟨146, false, (535559/1000000)⟩, ⟨568, true, (271703/1000000)⟩, ⟨356, true, (291377/1000000)⟩, ⟨146, true, (117329/500000)⟩, ⟨169, true, (19293/125000)⟩, ⟨368, true, (167971/1000000)⟩, ⟨156, true, (202943/1000000)⟩, ⟨135, false, (327359/500000)⟩, ⟨134, false, (63891/100000)⟩, ⟨589, true, (44813/200000)⟩, ⟨149, false, (479483/1000000)⟩, ⟨158, true, (274401/1000000)⟩, ⟨139, false, (585969/1000000)⟩, ⟨128, true, (74003/200000)⟩, ⟨259, false, (363591/500000)⟩, ⟨379, true, (274501/1000000)⟩, ⟨259, true, (347133/1000000)⟩, ⟨249, true, (127187/250000)⟩, ⟨256, true, (32847/200000)⟩, ⟨149, true, (25823/125000)⟩, ⟨46, true, (11343/100000)⟩, ⟨139, true, (240517/1000000)⟩, ⟨15, true, (57387/500000)⟩, ⟨359, true, (325981/1000000)⟩, ⟨148, true, (162311/1000000)⟩, ⟨234, true, (51967/500000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 38, 40, 41, 48, 51, 54, 55, 56, 60, 63, 64, 67, 69, 72, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [37, 78, 25], ⟨125, true, (230089/500000)⟩⟩, ⟨.polynomial 49, [79, 78, 24], ⟨129, true, (42543/125000)⟩⟩, ⟨.polynomial 0, [11, 75, 73], ⟨345, true, (349653/1000000)⟩⟩, ⟨.polynomial 50, [74, 10, 16], ⟨145, true, (182177/500000)⟩⟩, ⟨.polynomial 1, [75, 72, 16], ⟨459, true, (296349/1000000)⟩⟩, ⟨.polynomial 3, [10, 80, 8, 2, 67], ⟨358, true, (21931/100000)⟩⟩, ⟨.polynomial 51, [92, 0, 9, 80, 67], ⟨138, true, (263503/1000000)⟩⟩, ⟨.polynomial 4, [51, 81, 88, 4, 34], ⟨235, true, (229643/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (229643/1000000)⟩, ⟨138, true, (263503/1000000)⟩, ⟨358, true, (21931/100000)⟩, ⟨459, true, (296349/1000000)⟩, ⟨145, true, (182177/500000)⟩, ⟨345, true, (349653/1000000)⟩, ⟨129, true, (42543/125000)⟩, ⟨125, true, (230089/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [0, 83, 87, 5, 61], ⟨234, true, (107281/1000000)⟩⟩, ⟨.polynomial 81, [1, 49, 90, 51, 35], ⟨239, true, (111637/500000)⟩⟩, ⟨.polynomial 94, [1, 53, 10, 85, 37], ⟨248, true, (5239/50000)⟩⟩, ⟨.polynomial 95, [12, 79, 47, 82, 62], ⟨247, true, (40773/200000)⟩⟩, ⟨.polynomial 8, [9, 19, 88, 83, 64], ⟨347, true, (519/3125)⟩⟩, ⟨.polynomial 9, [10, 51, 89, 8, 65], ⟨349, true, (405049/1000000)⟩⟩, ⟨.polynomial 10, [90, 83, 89, 21, 64], ⟨148, true, (41089/250000)⟩⟩, ⟨.polynomial 96, [90, 83, 1, 84, 65], ⟨489, true, (34227/250000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (34227/250000)⟩, ⟨148, true, (41089/250000)⟩, ⟨349, true, (405049/1000000)⟩, ⟨347, true, (519/3125)⟩, ⟨247, true, (40773/200000)⟩, ⟨248, true, (5239/50000)⟩, ⟨239, true, (111637/500000)⟩, ⟨234, true, (107281/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 54, [12, 84, 87, 54, 67], ⟨147, true, (24821/200000)⟩⟩, ⟨.polynomial 11, [22, 88, 19, 90, 71], ⟨57, true, (88381/500000)⟩⟩, ⟨.polynomial 12, [20, 85, 59, 13, 70], ⟨59, true, (5661/40000)⟩⟩, ⟨.polynomial 14, [93, 90, 92, 15, 73], ⟨157, true, (148537/1000000)⟩⟩, ⟨.polynomial 15, [17, 87, 94, 15, 72], ⟨359, true, (164333/500000)⟩⟩, ⟨.polynomial 16, [94, 16, 0, 92, 75], ⟨579, true, (110861/1000000)⟩⟩, ⟨.polynomial 17, [108, 18, 63, 98, 48], ⟨14, true, (119223/500000)⟩⟩, ⟨.polynomial 18, [109, 90, 106, 97, 54], ⟨15, true, (59681/500000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (59681/500000)⟩, ⟨14, true, (119223/500000)⟩, ⟨579, true, (110861/1000000)⟩, ⟨359, true, (164333/500000)⟩, ⟨157, true, (148537/1000000)⟩, ⟨59, true, (5661/40000)⟩, ⟨57, true, (88381/500000)⟩, ⟨147, true, (24821/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [105, 62, 22, 100, 81], ⟨139, true, (10117/40000)⟩⟩, ⟨.polynomial 58, [22, 109, 21, 110, 99, 64, 52], ⟨56, true, (187919/1000000)⟩⟩, ⟨.polynomial 59, [23, 108, 96, 111, 101, 0, 79], ⟨46, true, (14597/125000)⟩⟩, ⟨.polynomial 97, [43, 112, 61, 111, 2, 35, 44], ⟨69, true, (13781/100000)⟩⟩, ⟨.polynomial 63, [25, 106, 24, 108, 104, 65, 54], ⟨246, true, (4409/20000)⟩⟩, ⟨.polynomial 82, [59, 109, 22, 66, 23, 107, 55], ⟨268, true, (34057/250000)⟩⟩, ⟨.polynomial 23, [26, 107, 97, 1, 25, 108, 48], ⟨149, true, (108161/500000)⟩⟩, ⟨.polynomial 23, [27, 108, 98, 2, 26, 109, 60], ⟨256, true, (170907/1000000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (170907/1000000)⟩, ⟨149, true, (108161/500000)⟩, ⟨268, true, (34057/250000)⟩, ⟨246, true, (4409/20000)⟩, ⟨69, true, (13781/100000)⟩, ⟨46, true, (14597/125000)⟩, ⟨56, true, (187919/1000000)⟩, ⟨139, true, (10117/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 98, [29, 64, 28, 111, 106, 21, 59], ⟨258, true, (166557/500000)⟩⟩, ⟨.polynomial 83, [30, 31, 29, 23, 109, 68, 59], ⟨249, true, (557597/1000000)⟩⟩, ⟨.polynomial 66, [36, 9, 29, 120, 15, 110, 60], ⟨49, true, (24781/62500)⟩⟩, ⟨.polynomial 99, [2, 10, 63, 116, 70, 28, 61], ⟨289, true, (181939/500000)⟩⟩, ⟨.polynomial 67, [41, 21, 30, 13, 39, 32, 63], ⟨58, true, (214217/500000)⟩⟩, ⟨.polynomial 25, [42, 20, 13, 24, 123, 108, 63], ⟨47, true, (22069/125000)⟩⟩, ⟨.polynomial 68, [37, 106, 105, 26, 36, 109, 84], ⟨259, true, (36643/100000)⟩⟩, ⟨.polynomial 68, [38, 107, 106, 27, 37, 110, 72], ⟨147, true, (32113/250000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (32113/250000)⟩, ⟨259, true, (36643/100000)⟩, ⟨47, true, (22069/125000)⟩, ⟨58, true, (214217/500000)⟩, ⟨289, true, (181939/500000)⟩, ⟨49, true, (24781/62500)⟩, ⟨249, true, (557597/1000000)⟩, ⟨258, true, (166557/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨147, true, (32113/250000)⟩, ⟨259, true, (36643/100000)⟩, ⟨47, true, (22069/125000)⟩, ⟨58, true, (214217/500000)⟩, ⟨289, true, (181939/500000)⟩, ⟨49, true, (24781/62500)⟩, ⟨249, true, (557597/1000000)⟩, ⟨258, true, (166557/500000)⟩, ⟨256, true, (170907/1000000)⟩, ⟨149, true, (108161/500000)⟩, ⟨268, true, (34057/250000)⟩, ⟨246, true, (4409/20000)⟩, ⟨69, true, (13781/100000)⟩, ⟨46, true, (14597/125000)⟩, ⟨56, true, (187919/1000000)⟩, ⟨139, true, (10117/40000)⟩, ⟨15, true, (59681/500000)⟩, ⟨14, true, (119223/500000)⟩, ⟨579, true, (110861/1000000)⟩, ⟨359, true, (164333/500000)⟩, ⟨157, true, (148537/1000000)⟩, ⟨57, true, (88381/500000)⟩, ⟨489, true, (34227/250000)⟩, ⟨148, true, (41089/250000)⟩, ⟨347, true, (519/3125)⟩, ⟨247, true, (40773/200000)⟩, ⟨234, true, (107281/1000000)⟩, ⟨235, true, (229643/1000000)⟩, ⟨459, true, (296349/1000000)⟩, ⟨345, true, (349653/1000000)⟩, ⟨129, true, (42543/125000)⟩, ⟨125, true, (230089/500000)⟩, ⟨124, true, (266303/500000)⟩, ⟨245, true, (214559/500000)⟩, ⟨38, true, (353971/1000000)⟩, ⟨37, true, (440333/1000000)⟩, ⟨179, false, (325157/1000000)⟩, ⟨279, false, (614321/1000000)⟩, ⟨237, true, (161687/1000000)⟩, ⟨247, false, (420423/1000000)⟩, ⟨346, true, (210081/1000000)⟩, ⟨179, true, (74003/500000)⟩, ⟨137, false, (130977/250000)⟩, ⟨146, false, (535559/1000000)⟩, ⟨568, true, (271703/1000000)⟩, ⟨356, true, (291377/1000000)⟩, ⟨146, true, (117329/500000)⟩, ⟨169, true, (19293/125000)⟩, ⟨368, true, (167971/1000000)⟩, ⟨134, false, (63891/100000)⟩, ⟨128, true, (74003/200000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (120919/500000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 31, 32, 35, 37, 38, 39, 40, 41, 43, 44, 46, 50, 51, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 100, [7, 74, 4, 77, 1, 75, 39], ⟨589, true, (47047/200000)⟩⟩, ⟨.polynomial 101, [32, 23, 51, 29, 8, 10, 63], ⟨158, true, (143499/500000)⟩⟩, ⟨.polynomial 30, [28, 22, 34, 81, 89, 79, 51], ⟨257, true, (71539/500000)⟩⟩, ⟨.polynomial 84, [36, 50, 31, 87, 4, 49, 65], ⟨156, true, (5271/25000)⟩⟩, ⟨.polynomial 85, [84, 92, 20, 52, 96, 48, 71], ⟨168, true, (161173/1000000)⟩⟩, ⟨.polynomial 69, [34, 46, 85, 79, 87, 23, 63], ⟨379, true, (56461/200000)⟩⟩, ⟨.polynomial 102, [97, 19, 46], ⟨34, true, (419857/1000000)⟩⟩, ⟨.polynomial 86, [98, 21, 52], ⟨35, true, (71537/125000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (71537/125000)⟩, ⟨34, true, (419857/1000000)⟩, ⟨379, true, (56461/200000)⟩, ⟨168, true, (161173/1000000)⟩, ⟨156, true, (5271/25000)⟩, ⟨257, true, (71539/500000)⟩, ⟨158, true, (143499/500000)⟩, ⟨589, true, (47047/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [10, 29, 85], ⟨45, true, (223157/500000)⟩⟩, ⟨.polynomial 70, [22, 62, 52], ⟨14, false, (626689/1000000)⟩⟩, ⟨.polynomial 71, [35, 7, 87], ⟨245, true, (439943/1000000)⟩⟩, ⟨.polynomial 87, [22, 95, 57], ⟨124, true, (137027/250000)⟩⟩, ⟨.polynomial 88, [20, 96, 8], ⟨125, true, (474747/1000000)⟩⟩, ⟨.polynomial 89, [10, 50, 68], ⟨259, false, (713081/1000000)⟩⟩, ⟨.polynomial 90, [98, 24, 9], ⟨128, true, (390401/1000000)⟩⟩, ⟨.polynomial 33, [39, 94, 92], ⟨345, true, (4401/12500)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (4401/12500)⟩, ⟨128, true, (390401/1000000)⟩, ⟨259, false, (713081/1000000)⟩, ⟨125, true, (474747/1000000)⟩, ⟨124, true, (137027/250000)⟩, ⟨245, true, (439943/1000000)⟩, ⟨14, false, (626689/1000000)⟩, ⟨45, true, (223157/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 91, [58, 10, 52], ⟨139, false, (14169/25000)⟩⟩, ⟨.polynomial 34, [94, 17, 37], ⟨145, true, (369989/1000000)⟩⟩, ⟨.polynomial 73, [76, 46, 72], ⟨149, false, (478147/1000000)⟩⟩, ⟨.polynomial 35, [96, 93, 37], ⟨459, true, (296861/1000000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (630011/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨135, false, (8099/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [94, 33, 35, 115, 56, 107, 103], ⟨368, true, (88189/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [95, 34, 36, 116, 39, 10, 5], ⟨156, true, (213287/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (213287/1000000)⟩, ⟨368, true, (88189/500000)⟩, ⟨135, false, (8099/12500)⟩, ⟨134, false, (630011/1000000)⟩, ⟨459, true, (296861/1000000)⟩, ⟨149, false, (478147/1000000)⟩, ⟨145, true, (369989/1000000)⟩, ⟨139, false, (14169/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [95, 32, 38, 117, 17, 50, 8], ⟨346, true, (108849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [96, 33, 39, 118, 114, 55, 98], ⟨169, true, (160363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 36, 114, 119, 43, 14, 49], ⟨146, true, (122707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 110, 39, 120, 19, 54, 46], ⟨356, true, (37817/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [97, 111, 40, 121, 63, 66, 22], ⟨367, true, (227581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [98, 112, 41, 122, 32, 36, 28], ⟨568, true, (291057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [97, 2, 44, 121, 20, 9, 12], ⟨146, false, (521673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [97, 8, 119, 122, 102, 58, 38], ⟨256, false, (187183/500000)⟩⟩]
def state39 : List Endpoint := [⟨256, false, (187183/500000)⟩, ⟨146, false, (521673/1000000)⟩, ⟨568, true, (291057/1000000)⟩, ⟨367, true, (227581/1000000)⟩, ⟨356, true, (37817/125000)⟩, ⟨146, true, (122707/500000)⟩, ⟨169, true, (160363/1000000)⟩, ⟨346, true, (108849/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨256, false, (187183/500000)⟩, ⟨146, false, (521673/1000000)⟩, ⟨568, true, (291057/1000000)⟩, ⟨367, true, (227581/1000000)⟩, ⟨356, true, (37817/125000)⟩, ⟨146, true, (122707/500000)⟩, ⟨169, true, (160363/1000000)⟩, ⟨346, true, (108849/500000)⟩, ⟨156, true, (213287/1000000)⟩, ⟨368, true, (88189/500000)⟩, ⟨135, false, (8099/12500)⟩, ⟨134, false, (630011/1000000)⟩, ⟨459, true, (296861/1000000)⟩, ⟨149, false, (478147/1000000)⟩, ⟨145, true, (369989/1000000)⟩, ⟨139, false, (14169/25000)⟩, ⟨345, true, (4401/12500)⟩, ⟨128, true, (390401/1000000)⟩, ⟨259, false, (713081/1000000)⟩, ⟨245, true, (439943/1000000)⟩, ⟨45, true, (223157/500000)⟩, ⟨35, true, (71537/125000)⟩, ⟨379, true, (56461/200000)⟩, ⟨257, true, (71539/500000)⟩, ⟨158, true, (143499/500000)⟩, ⟨147, true, (32113/250000)⟩, ⟨259, true, (36643/100000)⟩, ⟨49, true, (24781/62500)⟩, ⟨249, true, (557597/1000000)⟩, ⟨256, true, (170907/1000000)⟩, ⟨149, true, (108161/500000)⟩, ⟨246, true, (4409/20000)⟩, ⟨69, true, (13781/100000)⟩, ⟨46, true, (14597/125000)⟩, ⟨56, true, (187919/1000000)⟩, ⟨139, true, (10117/40000)⟩, ⟨15, true, (59681/500000)⟩, ⟨359, true, (164333/500000)⟩, ⟨148, true, (41089/250000)⟩, ⟨347, true, (519/3125)⟩, ⟨247, true, (40773/200000)⟩, ⟨234, true, (107281/1000000)⟩, ⟨235, true, (229643/1000000)⟩, ⟨129, true, (42543/125000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 26, 29, 30, 32, 33, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 51, 55, 56, 57, 58, 59, 62, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [56, 69, 23, 40, 79, 11, 10], ⟨137, false, (16169/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [57, 70, 24, 41, 27, 13], ⟨579, true, (56277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 71, 25, 42, 45, 32, 67], ⟨179, true, (38191/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [55, 72, 74, 42, 24, 23], ⟨57, true, (90337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [56, 73, 75, 43, 45, 60], ⟨247, false, (41983/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 74, 76, 44, 77, 19], ⟨157, true, (149537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 0, 31, 75, 47, 48, 85], ⟨237, true, (167581/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [57, 1, 32, 76, 23, 81], ⟨347, true, (85019/500000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (85019/500000)⟩, ⟨237, true, (167581/1000000)⟩, ⟨157, true, (149537/1000000)⟩, ⟨247, false, (41983/100000)⟩, ⟨57, true, (90337/500000)⟩, ⟨179, true, (38191/250000)⟩, ⟨579, true, (56277/500000)⟩, ⟨137, false, (16169/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [57, 6, 74, 77, 28, 35], ⟨47, true, (183203/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 7, 75, 78, 42, 43, 41], ⟨67, true, (34203/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [59, 8, 76, 79, 29, 38], ⟨247, true, (216837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,9, false⟩, [60, 9, 77, 80, 24, 58], ⟨179, false, (162201/500000)⟩⟩, ⟨.polynomial 78, [95, 46, 16], ⟨35, true, (116691/200000)⟩⟩, ⟨.polynomial 44, [96, 3, 16], ⟨37, true, (457393/1000000)⟩⟩, ⟨.polynomial 45, [97, 94, 23], ⟨38, true, (181189/500000)⟩⟩, ⟨.polynomial 46, [6, 11, 84], ⟨45, true, (456877/1000000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (456877/1000000)⟩, ⟨38, true, (181189/500000)⟩, ⟨37, true, (457393/1000000)⟩, ⟨35, true, (116691/200000)⟩, ⟨179, false, (162201/500000)⟩, ⟨247, true, (216837/1000000)⟩, ⟨67, true, (34203/250000)⟩, ⟨47, true, (183203/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [5, 39, 85], ⟨245, true, (90583/200000)⟩⟩, ⟨.polynomial 93, [48, 93, 22], ⟨124, true, (34929/62500)⟩⟩, ⟨.polynomial 47, [47, 94, 26], ⟨125, true, (238597/500000)⟩⟩, ⟨.polynomial 49, [95, 94, 25], ⟨129, true, (346363/1000000)⟩⟩, ⟨.polynomial 0, [12, 91, 89], ⟨345, true, (178019/500000)⟩⟩, ⟨.polynomial 50, [90, 46, 15], ⟨145, true, (370989/1000000)⟩⟩, ⟨.polynomial 1, [91, 88, 20], ⟨459, true, (149277/500000)⟩⟩, ⟨.polynomial 3, [10, 96, 8, 2, 83], ⟨358, true, (57067/250000)⟩⟩]
def state42 : List Endpoint := [⟨358, true, (57067/250000)⟩, ⟨459, true, (149277/500000)⟩, ⟨145, true, (370989/1000000)⟩, ⟨345, true, (178019/500000)⟩, ⟨129, true, (346363/1000000)⟩, ⟨125, true, (238597/500000)⟩, ⟨124, true, (34929/62500)⟩, ⟨245, true, (90583/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [108, 0, 9, 96, 83], ⟨138, true, (270967/1000000)⟩⟩, ⟨.polynomial 4, [66, 97, 104, 4, 36], ⟨235, true, (59557/250000)⟩⟩, ⟨.polynomial 80, [0, 99, 103, 5, 77], ⟨234, true, (110053/1000000)⟩⟩, ⟨.polynomial 81, [1, 62, 106, 64, 37], ⟨239, true, (117261/500000)⟩⟩, ⟨.polynomial 94, [1, 66, 10, 101, 39], ⟨248, true, (111207/1000000)⟩⟩, ⟨.polynomial 95, [12, 95, 57, 98, 78], ⟨247, true, (219657/1000000)⟩⟩, ⟨.polynomial 103, [1, 96, 58, 97, 25], ⟨489, true, (18519/125000)⟩⟩, ⟨.polynomial 8, [10, 56, 105, 100, 81], ⟨347, true, (34201/200000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (34201/200000)⟩, ⟨489, true, (18519/125000)⟩, ⟨247, true, (219657/1000000)⟩, ⟨248, true, (111207/1000000)⟩, ⟨239, true, (117261/500000)⟩, ⟨234, true, (110053/1000000)⟩, ⟨235, true, (59557/250000)⟩, ⟨138, true, (270967/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [106, 99, 105, 57, 80], ⟨148, true, (82873/500000)⟩⟩, ⟨.polynomial 11, [20, 102, 17, 104, 85], ⟨57, true, (184527/1000000)⟩⟩, ⟨.polynomial 12, [18, 99, 70, 11, 84], ⟨59, true, (14867/100000)⟩⟩, ⟨.polynomial 104, [58, 12, 61, 104, 91], ⟨579, true, (11291/100000)⟩⟩, ⟨.polynomial 14, [108, 105, 107, 14, 88], ⟨157, true, (74857/500000)⟩⟩, ⟨.polynomial 15, [16, 102, 109, 14, 87], ⟨359, true, (331781/1000000)⟩⟩, ⟨.polynomial 17, [122, 16, 74, 112, 48], ⟨14, true, (49433/200000)⟩⟩, ⟨.polynomial 18, [123, 104, 120, 111, 54], ⟨15, true, (7713/62500)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (7713/62500)⟩, ⟨14, true, (49433/200000)⟩, ⟨359, true, (331781/1000000)⟩, ⟨157, true, (74857/500000)⟩, ⟨579, true, (11291/100000)⟩, ⟨59, true, (14867/100000)⟩, ⟨57, true, (184527/1000000)⟩, ⟨148, true, (82873/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [119, 70, 20, 114, 95], ⟨139, true, (129679/500000)⟩⟩, ⟨.polynomial 58, [20, 123, 19, 124, 113, 74, 52], ⟨56, true, (195007/1000000)⟩⟩, ⟨.polynomial 59, [21, 122, 110, 125, 115, 0, 93], ⟨46, true, (14909/125000)⟩⟩, ⟨.polynomial 97, [40, 126, 65, 125, 2, 33, 42], ⟨69, true, (146779/1000000)⟩⟩, ⟨.polynomial 63, [23, 120, 22, 122, 118, 73, 54], ⟨246, true, (114759/500000)⟩⟩, ⟨.polynomial 82, [69, 123, 20, 74, 21, 121, 55], ⟨268, true, (72717/500000)⟩⟩, ⟨.polynomial 23, [24, 121, 111, 1, 23, 122, 46], ⟨149, true, (13959/62500)⟩⟩, ⟨.polynomial 23, [25, 122, 112, 2, 24, 123, 60], ⟨256, true, (43717/250000)⟩⟩]
def state45 : List Endpoint := [⟨256, true, (43717/250000)⟩, ⟨149, true, (13959/62500)⟩, ⟨268, true, (72717/500000)⟩, ⟨246, true, (114759/500000)⟩, ⟨69, true, (146779/1000000)⟩, ⟨46, true, (14909/125000)⟩, ⟨56, true, (195007/1000000)⟩, ⟨139, true, (129679/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨256, true, (43717/250000)⟩, ⟨149, true, (13959/62500)⟩, ⟨268, true, (72717/500000)⟩, ⟨246, true, (114759/500000)⟩, ⟨69, true, (146779/1000000)⟩, ⟨46, true, (14909/125000)⟩, ⟨56, true, (195007/1000000)⟩, ⟨139, true, (129679/500000)⟩, ⟨15, true, (7713/62500)⟩, ⟨14, true, (49433/200000)⟩, ⟨359, true, (331781/1000000)⟩, ⟨157, true, (74857/500000)⟩, ⟨579, true, (11291/100000)⟩, ⟨59, true, (14867/100000)⟩, ⟨57, true, (184527/1000000)⟩, ⟨148, true, (82873/500000)⟩, ⟨347, true, (34201/200000)⟩, ⟨489, true, (18519/125000)⟩, ⟨247, true, (219657/1000000)⟩, ⟨248, true, (111207/1000000)⟩, ⟨239, true, (117261/500000)⟩, ⟨234, true, (110053/1000000)⟩, ⟨235, true, (59557/250000)⟩, ⟨459, true, (149277/500000)⟩, ⟨145, true, (370989/1000000)⟩, ⟨345, true, (178019/500000)⟩, ⟨129, true, (346363/1000000)⟩, ⟨125, true, (238597/500000)⟩, ⟨124, true, (34929/62500)⟩, ⟨245, true, (90583/200000)⟩, ⟨45, true, (456877/1000000)⟩, ⟨38, true, (181189/500000)⟩, ⟨37, true, (457393/1000000)⟩, ⟨35, true, (116691/200000)⟩, ⟨179, false, (162201/500000)⟩, ⟨237, true, (167581/1000000)⟩, ⟨137, false, (16169/31250)⟩, ⟨146, false, (521673/1000000)⟩, ⟨568, true, (291057/1000000)⟩, ⟨356, true, (37817/125000)⟩, ⟨146, true, (122707/500000)⟩, ⟨169, true, (160363/1000000)⟩, ⟨346, true, (108849/500000)⟩, ⟨368, true, (88189/500000)⟩, ⟨135, false, (8099/12500)⟩, ⟨134, false, (630011/1000000)⟩, ⟨128, true, (390401/1000000)⟩, ⟨259, false, (713081/1000000)⟩, ⟨147, true, (32113/250000)⟩, ⟨259, true, (36643/100000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 41, 47, 49, 50, 52, 53, 54, 55, 57, 58, 59, 65, 66, 73, 74, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 98, [25, 46, 24, 83, 78, 19, 45], ⟨258, true, (22431/62500)⟩⟩, ⟨.polynomial 83, [26, 27, 25, 21, 81, 50, 45], ⟨249, true, (74121/125000)⟩⟩, ⟨.polynomial 66, [32, 9, 25, 92, 15, 82, 46], ⟨49, true, (420323/1000000)⟩⟩, ⟨.polynomial 105, [26, 35, 16, 19, 0, 80, 66], ⟨379, true, (58281/200000)⟩⟩, ⟨.polynomial 25, [37, 52, 12, 20, 94, 79, 48], ⟨47, true, (188289/1000000)⟩⟩, ⟨.polynomial 68, [32, 77, 76, 23, 31, 80, 56], ⟨259, true, (95149/250000)⟩⟩, ⟨.polynomial 68, [33, 78, 77, 24, 32, 81, 53], ⟨147, true, (27211/200000)⟩⟩, ⟨.polynomial 101, [34, 24, 53, 30, 6, 8, 67], ⟨158, true, (156807/500000)⟩⟩]
def state46 : List Endpoint := [⟨158, true, (156807/500000)⟩, ⟨147, true, (27211/200000)⟩, ⟨259, true, (95149/250000)⟩, ⟨47, true, (188289/1000000)⟩, ⟨379, true, (58281/200000)⟩, ⟨49, true, (420323/1000000)⟩, ⟨249, true, (74121/125000)⟩, ⟨258, true, (22431/62500)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 30, [29, 19, 36, 85, 93, 83, 53], ⟨257, true, (29967/200000)⟩⟩, ⟨.polynomial 106, [37, 21, 10, 0, 35, 84, 69], ⟨157, true, (37757/250000)⟩⟩, ⟨.polynomial 84, [39, 51, 33, 92, 4, 50, 70], ⟨156, true, (45457/200000)⟩⟩, ⟨.polynomial 85, [89, 97, 19, 54, 101, 49, 76], ⟨168, true, (271/1600)⟩⟩, ⟨.polynomial 102, [101, 17, 54], ⟨34, true, (42997/100000)⟩⟩, ⟨.polynomial 86, [102, 19, 52], ⟨35, true, (590543/1000000)⟩⟩, ⟨.polynomial 32, [9, 28, 89], ⟨45, true, (58227/125000)⟩⟩, ⟨.polynomial 70, [20, 67, 52], ⟨14, false, (610307/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, false, (610307/1000000)⟩, ⟨45, true, (58227/125000)⟩, ⟨35, true, (590543/1000000)⟩, ⟨34, true, (42997/100000)⟩, ⟨168, true, (271/1600)⟩, ⟨156, true, (45457/200000)⟩, ⟨157, true, (37757/250000)⟩, ⟨257, true, (29967/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [34, 7, 91], ⟨245, true, (115623/250000)⟩⟩, ⟨.polynomial 87, [20, 99, 57], ⟨124, true, (141983/250000)⟩⟩, ⟨.polynomial 88, [18, 100, 7], ⟨125, true, (495153/1000000)⟩⟩, ⟨.polynomial 90, [101, 21, 7], ⟨128, true, (407809/1000000)⟩⟩, ⟨.polynomial 33, [36, 97, 95], ⟨345, true, (71401/200000)⟩⟩, ⟨.polynomial 91, [57, 17, 55], ⟨139, false, (110081/200000)⟩⟩, ⟨.polynomial 34, [97, 15, 12], ⟨145, true, (380083/1000000)⟩⟩, ⟨.polynomial 73, [79, 46, 76], ⟨149, false, (237971/500000)⟩⟩]
def state48 : List Endpoint := [⟨149, false, (237971/500000)⟩, ⟨145, true, (380083/1000000)⟩, ⟨139, false, (110081/200000)⟩, ⟨345, true, (71401/200000)⟩, ⟨128, true, (407809/1000000)⟩, ⟨125, true, (495153/1000000)⟩, ⟨124, true, (141983/250000)⟩, ⟨245, true, (115623/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨149, false, (237971/500000)⟩, ⟨145, true, (380083/1000000)⟩, ⟨139, false, (110081/200000)⟩, ⟨345, true, (71401/200000)⟩, ⟨128, true, (407809/1000000)⟩, ⟨125, true, (495153/1000000)⟩, ⟨124, true, (141983/250000)⟩, ⟨245, true, (115623/250000)⟩, ⟨14, false, (610307/1000000)⟩, ⟨45, true, (58227/125000)⟩, ⟨35, true, (590543/1000000)⟩, ⟨34, true, (42997/100000)⟩, ⟨257, true, (29967/200000)⟩, ⟨158, true, (156807/500000)⟩, ⟨147, true, (27211/200000)⟩, ⟨259, true, (95149/250000)⟩, ⟨379, true, (58281/200000)⟩, ⟨49, true, (420323/1000000)⟩, ⟨249, true, (74121/125000)⟩, ⟨258, true, (22431/62500)⟩, ⟨256, true, (43717/250000)⟩, ⟨149, true, (13959/62500)⟩, ⟨268, true, (72717/500000)⟩, ⟨246, true, (114759/500000)⟩, ⟨69, true, (146779/1000000)⟩, ⟨46, true, (14909/125000)⟩, ⟨56, true, (195007/1000000)⟩, ⟨139, true, (129679/500000)⟩, ⟨15, true, (7713/62500)⟩, ⟨14, true, (49433/200000)⟩, ⟨359, true, (331781/1000000)⟩, ⟨579, true, (11291/100000)⟩, ⟨59, true, (14867/100000)⟩, ⟨148, true, (82873/500000)⟩, ⟨347, true, (34201/200000)⟩, ⟨247, true, (219657/1000000)⟩, ⟨234, true, (110053/1000000)⟩, ⟨235, true, (59557/250000)⟩, ⟨129, true, (346363/1000000)⟩, ⟨38, true, (181189/500000)⟩, ⟨37, true, (457393/1000000)⟩, ⟨237, true, (167581/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 42, 45, 46, 50, 55, 56, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [67, 64, 31], ⟨459, true, (29891/100000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (619917/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨135, false, (128599/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 26, 28, 86, 42, 78, 74], ⟨368, true, (45651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [65, 24, 30, 87, 15, 40, 7], ⟨346, true, (44883/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 25, 31, 88, 84, 43, 68], ⟨169, true, (32921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 28, 84, 89, 35, 12, 39], ⟨146, true, (126467/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 80, 31, 90, 17, 44, 37], ⟨356, true, (311813/1000000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (311813/1000000)⟩, ⟨146, true, (126467/500000)⟩, ⟨169, true, (32921/200000)⟩, ⟨346, true, (44883/200000)⟩, ⟨368, true, (45651/250000)⟩, ⟨135, false, (128599/200000)⟩, ⟨134, false, (619917/1000000)⟩, ⟨459, true, (29891/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 81, 32, 91, 48, 49, 24], ⟨367, true, (235847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [66, 1, 35, 90, 17, 7, 10], ⟨146, false, (127321/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [66, 6, 88, 91, 71, 47, 29], ⟨256, false, (368783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [65, 78, 23, 46, 88, 9, 8], ⟨137, false, (3199/6250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [66, 79, 24, 47, 17, 13], ⟨157, true, (151439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [67, 80, 25, 48, 28, 12], ⟨579, true, (29473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [68, 81, 26, 49, 52, 35, 77], ⟨179, true, (156359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [65, 82, 84, 49, 25, 24], ⟨57, true, (18737/100000)⟩⟩]
def state50 : List Endpoint := [⟨57, true, (18737/100000)⟩, ⟨179, true, (156359/1000000)⟩, ⟨579, true, (29473/250000)⟩, ⟨157, true, (151439/1000000)⟩, ⟨137, false, (3199/6250)⟩, ⟨256, false, (368783/1000000)⟩, ⟨146, false, (127321/250000)⟩, ⟨367, true, (235847/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [66, 83, 85, 50, 52, 70], ⟨247, false, (209669/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [65, 4, 31, 84, 53, 54, 94], ⟨237, true, (86569/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [66, 5, 32, 85, 71, 69], ⟨127, false, (702869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [67, 6, 33, 86, 22, 91], ⟨347, true, (176407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [67, 6, 84, 87, 29, 37], ⟨47, true, (192621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [68, 7, 85, 88, 46, 47, 45], ⟨67, true, (141713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [69, 8, 86, 89, 29, 40], ⟨247, true, (229427/1000000)⟩⟩, ⟨.polynomial 78, [104, 49, 15], ⟨35, true, (29991/50000)⟩⟩]
def state51 : List Endpoint := [⟨35, true, (29991/50000)⟩, ⟨247, true, (229427/1000000)⟩, ⟨67, true, (141713/1000000)⟩, ⟨47, true, (192621/1000000)⟩, ⟨347, true, (176407/1000000)⟩, ⟨127, false, (702869/1000000)⟩, ⟨237, true, (86569/500000)⟩, ⟨247, false, (209669/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [105, 2, 15], ⟨37, true, (2941/6250)⟩⟩, ⟨.polynomial 45, [106, 103, 21], ⟨38, true, (92151/250000)⟩⟩, ⟨.polynomial 46, [5, 10, 93], ⟨45, true, (472991/1000000)⟩⟩, ⟨.polynomial 79, [4, 39, 94], ⟨245, true, (236131/500000)⟩⟩, ⟨.polynomial 93, [51, 102, 21], ⟨124, true, (143863/250000)⟩⟩, ⟨.polynomial 49, [103, 102, 23], ⟨129, true, (70121/200000)⟩⟩, ⟨.polynomial 0, [10, 99, 97], ⟨345, true, (362407/1000000)⟩⟩, ⟨.polynomial 50, [98, 45, 18], ⟨145, true, (190247/500000)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (190247/500000)⟩, ⟨345, true, (362407/1000000)⟩, ⟨129, true, (70121/200000)⟩, ⟨124, true, (143863/250000)⟩, ⟨245, true, (236131/500000)⟩, ⟨45, true, (472991/1000000)⟩, ⟨38, true, (92151/250000)⟩, ⟨37, true, (2941/6250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨145, true, (190247/500000)⟩, ⟨345, true, (362407/1000000)⟩, ⟨129, true, (70121/200000)⟩, ⟨124, true, (143863/250000)⟩, ⟨245, true, (236131/500000)⟩, ⟨45, true, (472991/1000000)⟩, ⟨38, true, (92151/250000)⟩, ⟨37, true, (2941/6250)⟩, ⟨35, true, (29991/50000)⟩, ⟨67, true, (141713/1000000)⟩, ⟨127, false, (702869/1000000)⟩, ⟨237, true, (86569/500000)⟩, ⟨247, false, (209669/500000)⟩, ⟨179, true, (156359/1000000)⟩, ⟨579, true, (29473/250000)⟩, ⟨137, false, (3199/6250)⟩, ⟨256, false, (368783/1000000)⟩, ⟨146, false, (127321/250000)⟩, ⟨356, true, (311813/1000000)⟩, ⟨146, true, (126467/500000)⟩, ⟨169, true, (32921/200000)⟩, ⟨346, true, (44883/200000)⟩, ⟨135, false, (128599/200000)⟩, ⟨134, false, (619917/1000000)⟩, ⟨149, false, (237971/500000)⟩, ⟨139, false, (110081/200000)⟩, ⟨128, true, (407809/1000000)⟩, ⟨125, true, (495153/1000000)⟩, ⟨257, true, (29967/200000)⟩, ⟨158, true, (156807/500000)⟩, ⟨147, true, (27211/200000)⟩, ⟨259, true, (95149/250000)⟩, ⟨379, true, (58281/200000)⟩, ⟨249, true, (74121/125000)⟩, ⟨256, true, (43717/250000)⟩, ⟨149, true, (13959/62500)⟩, ⟨46, true, (14909/125000)⟩, ⟨139, true, (129679/500000)⟩, ⟨15, true, (7713/62500)⟩, ⟨59, true, (14867/100000)⟩, ⟨148, true, (82873/500000)⟩, ⟨234, true, (110053/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (338317/1000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 34, 36, 37, 44, 45, 46, 47, 48, 50, 52, 53, 57, 59, 60, 64, 65, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 1, [66, 63, 14], ⟨459, true, (75973/250000)⟩⟩, ⟨.polynomial 3, [9, 71, 7, 2, 58], ⟨358, true, (29481/125000)⟩⟩, ⟨.polynomial 51, [83, 0, 8, 71, 58], ⟨138, true, (276799/1000000)⟩⟩, ⟨.polynomial 4, [44, 72, 79, 4, 26], ⟨235, true, (247089/1000000)⟩⟩, ⟨.polynomial 80, [0, 74, 78, 5, 53], ⟨234, true, (112873/1000000)⟩⟩, ⟨.polynomial 107, [81, 37, 16, 42, 20], ⟨239, true, (123287/500000)⟩⟩, ⟨.polynomial 94, [1, 46, 9, 76, 29], ⟨248, true, (116507/1000000)⟩⟩, ⟨.polynomial 95, [11, 70, 40, 73, 54], ⟨247, true, (231551/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (231551/1000000)⟩, ⟨248, true, (116507/1000000)⟩, ⟨239, true, (123287/500000)⟩, ⟨234, true, (112873/1000000)⟩, ⟨235, true, (247089/1000000)⟩, ⟨138, true, (276799/1000000)⟩, ⟨358, true, (29481/125000)⟩, ⟨459, true, (75973/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 103, [1, 71, 41, 72, 20], ⟨489, true, (78673/500000)⟩⟩, ⟨.polynomial 8, [10, 39, 80, 75, 57], ⟨347, true, (35561/200000)⟩⟩, ⟨.polynomial 10, [81, 74, 80, 40, 56], ⟨148, true, (41959/250000)⟩⟩, ⟨.polynomial 11, [19, 77, 16, 79, 61], ⟨57, true, (11893/62500)⟩⟩, ⟨.polynomial 108, [20, 11, 51, 13, 66], ⟨359, true, (17113/50000)⟩⟩, ⟨.polynomial 12, [18, 75, 51, 12, 61], ⟨59, true, (77537/500000)⟩⟩, ⟨.polynomial 109, [41, 80, 42, 14, 67], ⟨157, true, (151529/1000000)⟩⟩, ⟨.polynomial 104, [43, 14, 46, 81, 68], ⟨579, true, (118989/1000000)⟩⟩]
def state54 : List Endpoint := [⟨579, true, (118989/1000000)⟩, ⟨157, true, (151529/1000000)⟩, ⟨59, true, (77537/500000)⟩, ⟨359, true, (17113/50000)⟩, ⟨57, true, (11893/62500)⟩, ⟨148, true, (41959/250000)⟩, ⟨347, true, (35561/200000)⟩, ⟨489, true, (78673/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 17, [97, 16, 54, 87, 38], ⟨14, true, (256169/1000000)⟩⟩, ⟨.polynomial 18, [98, 79, 95, 86, 42], ⟨15, true, (5083/40000)⟩⟩, ⟨.polynomial 56, [94, 53, 20, 89, 70], ⟨139, true, (131971/500000)⟩⟩, ⟨.polynomial 58, [20, 98, 19, 99, 88, 55, 42], ⟨56, true, (202469/1000000)⟩⟩, ⟨.polynomial 59, [21, 97, 85, 100, 90, 0, 69], ⟨46, true, (121833/1000000)⟩⟩, ⟨.polynomial 97, [34, 101, 53, 100, 2, 30, 36], ⟨69, true, (30887/200000)⟩⟩, ⟨.polynomial 63, [23, 95, 22, 97, 93, 56, 44], ⟨246, true, (47299/200000)⟩⟩, ⟨.polynomial 82, [52, 98, 20, 57, 21, 96, 45], ⟨268, true, (154749/1000000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (154749/1000000)⟩, ⟨246, true, (47299/200000)⟩, ⟨69, true, (30887/200000)⟩, ⟨46, true, (121833/1000000)⟩, ⟨56, true, (202469/1000000)⟩, ⟨139, true, (131971/500000)⟩, ⟨15, true, (5083/40000)⟩, ⟨14, true, (256169/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 23, [24, 96, 86, 1, 23, 97, 40], ⟨149, true, (58057/250000)⟩⟩, ⟨.polynomial 23, [25, 97, 87, 2, 24, 98, 49], ⟨256, true, (179941/1000000)⟩⟩, ⟨.polynomial 98, [27, 52, 26, 100, 95, 19, 49], ⟨258, true, (192199/500000)⟩⟩, ⟨.polynomial 83, [28, 29, 27, 21, 98, 58, 49], ⟨249, true, (9756/15625)⟩⟩, ⟨.polynomial 83, [50, 79, 29, 30, 28, 22, 99], ⟨259, false, (344973/500000)⟩⟩, ⟨.polynomial 66, [34, 10, 28, 110, 15, 100, 51], ⟨49, true, (55057/125000)⟩⟩, ⟨.polynomial 105, [29, 37, 16, 20, 0, 98, 84], ⟨379, true, (76643/250000)⟩⟩, ⟨.polynomial 25, [39, 61, 13, 21, 112, 97, 53], ⟨47, true, (50603/250000)⟩⟩]
def state56 : List Endpoint := [⟨47, true, (50603/250000)⟩, ⟨379, true, (76643/250000)⟩, ⟨49, true, (55057/125000)⟩, ⟨259, false, (344973/500000)⟩, ⟨249, true, (9756/15625)⟩, ⟨258, true, (192199/500000)⟩, ⟨256, true, (179941/1000000)⟩, ⟨149, true, (58057/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨47, true, (50603/250000)⟩, ⟨379, true, (76643/250000)⟩, ⟨259, false, (344973/500000)⟩, ⟨249, true, (9756/15625)⟩, ⟨258, true, (192199/500000)⟩, ⟨256, true, (179941/1000000)⟩, ⟨149, true, (58057/250000)⟩, ⟨268, true, (154749/1000000)⟩, ⟨246, true, (47299/200000)⟩, ⟨69, true, (30887/200000)⟩, ⟨46, true, (121833/1000000)⟩, ⟨56, true, (202469/1000000)⟩, ⟨139, true, (131971/500000)⟩, ⟨15, true, (5083/40000)⟩, ⟨14, true, (256169/1000000)⟩, ⟨579, true, (118989/1000000)⟩, ⟨157, true, (151529/1000000)⟩, ⟨59, true, (77537/500000)⟩, ⟨359, true, (17113/50000)⟩, ⟨57, true, (11893/62500)⟩, ⟨148, true, (41959/250000)⟩, ⟨347, true, (35561/200000)⟩, ⟨489, true, (78673/500000)⟩, ⟨247, true, (231551/1000000)⟩, ⟨234, true, (112873/1000000)⟩, ⟨235, true, (247089/1000000)⟩, ⟨459, true, (75973/250000)⟩, ⟨129, true, (70121/200000)⟩, ⟨124, true, (143863/250000)⟩, ⟨245, true, (236131/500000)⟩, ⟨38, true, (92151/250000)⟩, ⟨37, true, (2941/6250)⟩, ⟨127, false, (702869/1000000)⟩, ⟨237, true, (86569/500000)⟩, ⟨146, false, (127321/250000)⟩, ⟨356, true, (311813/1000000)⟩, ⟨146, true, (126467/500000)⟩, ⟨169, true, (32921/200000)⟩, ⟨346, true, (44883/200000)⟩, ⟨134, false, (619917/1000000)⟩, ⟨128, true, (407809/1000000)⟩, ⟨125, true, (495153/1000000)⟩, ⟨157, false, (34603/125000)⟩, ⟨147, false, (254913/1000000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 34, 35, 36, 38, 39, 42, 43, 49, 50, 51, 52, 53, 55, 58, 59, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [41, 62, 61, 23, 27, 65, 43], ⟨259, true, (78607/200000)⟩⟩, ⟨.polynomial 68, [42, 63, 62, 24, 28, 66, 3], ⟨147, true, (145213/1000000)⟩⟩, ⟨.polynomial 101, [43, 24, 42, 28, 6, 8, 52], ⟨158, true, (341407/1000000)⟩⟩, ⟨.polynomial 30, [27, 19, 31, 70, 78, 68, 42], ⟨257, true, (77887/500000)⟩⟩, ⟨.polynomial 106, [32, 19, 10, 0, 31, 69, 54], ⟨157, true, (160969/1000000)⟩⟩, ⟨.polynomial 84, [34, 42, 31, 77, 4, 41, 55], ⟨156, true, (120451/500000)⟩⟩, ⟨.polynomial 102, [85, 16, 44], ⟨34, true, (27453/62500)⟩⟩, ⟨.polynomial 86, [86, 18, 42], ⟨35, true, (303641/500000)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (303641/500000)⟩, ⟨34, true, (27453/62500)⟩, ⟨156, true, (120451/500000)⟩, ⟨157, true, (160969/1000000)⟩, ⟨257, true, (77887/500000)⟩, ⟨158, true, (341407/1000000)⟩, ⟨147, true, (145213/1000000)⟩, ⟨259, true, (78607/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 32, [8, 27, 73], ⟨45, true, (4857/10000)⟩⟩, ⟨.polynomial 70, [19, 53, 43], ⟨14, false, (595357/1000000)⟩⟩, ⟨.polynomial 71, [33, 6, 75], ⟨245, true, (19213/40000)⟩⟩, ⟨.polynomial 87, [19, 83, 47], ⟨124, true, (582429/1000000)⟩⟩, ⟨.polynomial 88, [17, 84, 6], ⟨125, true, (513843/1000000)⟩⟩, ⟨.polynomial 110, [9, 45, 55], ⟨125, false, (823919/1000000)⟩⟩, ⟨.polynomial 33, [35, 81, 79], ⟨345, true, (72761/200000)⟩⟩, ⟨.polynomial 34, [80, 13, 10], ⟨145, true, (199591/500000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (199591/500000)⟩, ⟨345, true, (72761/200000)⟩, ⟨125, false, (823919/1000000)⟩, ⟨125, true, (513843/1000000)⟩, ⟨124, true, (582429/1000000)⟩, ⟨245, true, (19213/40000)⟩, ⟨14, false, (595357/1000000)⟩, ⟨45, true, (4857/10000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 73, [63, 42, 61], ⟨149, false, (117651/250000)⟩⟩, ⟨.polynomial 35, [82, 79, 32], ⟨459, true, (304989/1000000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (300409/500000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (127239/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 28, 30, 101, 50, 93, 89], ⟨368, true, (93731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [80, 26, 32, 102, 14, 45, 6], ⟨346, true, (231807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 27, 33, 103, 99, 49, 83], ⟨169, true, (168589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 30, 99, 104, 37, 11, 43], ⟨146, true, (16269/62500)⟩⟩]
def state59 : List Endpoint := [⟨146, true, (16269/62500)⟩, ⟨169, true, (168589/1000000)⟩, ⟨346, true, (231807/1000000)⟩, ⟨368, true, (93731/500000)⟩, ⟨135, false, (127239/200000)⟩, ⟨134, false, (300409/500000)⟩, ⟨459, true, (304989/1000000)⟩, ⟨149, false, (117651/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 95, 33, 105, 16, 49, 42], ⟨356, true, (322241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 96, 34, 106, 56, 58, 26], ⟨367, true, (48849/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [81, 1, 37, 105, 16, 7, 10], ⟨146, false, (49161/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [81, 6, 103, 106, 86, 52, 31], ⟨256, false, (227/625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [80, 93, 24, 51, 103, 9, 8], ⟨137, false, (502951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,1, false⟩, [81, 94, 25, 52, 17, 76], ⟨147, false, (50729/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [82, 95, 26, 53, 17, 14], ⟨157, true, (20211/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [83, 96, 27, 54, 30, 13], ⟨579, true, (24719/200000)⟩⟩]
def state60 : List Endpoint := [⟨579, true, (24719/200000)⟩, ⟨157, true, (20211/125000)⟩, ⟨147, false, (50729/200000)⟩, ⟨137, false, (502951/1000000)⟩, ⟨256, false, (227/625)⟩, ⟨146, false, (49161/100000)⟩, ⟨367, true, (48849/200000)⟩, ⟨356, true, (322241/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨579, true, (24719/200000)⟩, ⟨157, true, (20211/125000)⟩, ⟨147, false, (50729/200000)⟩, ⟨137, false, (502951/1000000)⟩, ⟨256, false, (227/625)⟩, ⟨146, false, (49161/100000)⟩, ⟨367, true, (48849/200000)⟩, ⟨356, true, (322241/1000000)⟩, ⟨146, true, (16269/62500)⟩, ⟨169, true, (168589/1000000)⟩, ⟨346, true, (231807/1000000)⟩, ⟨368, true, (93731/500000)⟩, ⟨135, false, (127239/200000)⟩, ⟨134, false, (300409/500000)⟩, ⟨149, false, (117651/250000)⟩, ⟨345, true, (72761/200000)⟩, ⟨125, false, (823919/1000000)⟩, ⟨125, true, (513843/1000000)⟩, ⟨245, true, (19213/40000)⟩, ⟨45, true, (4857/10000)⟩, ⟨35, true, (303641/500000)⟩, ⟨257, true, (77887/500000)⟩, ⟨158, true, (341407/1000000)⟩, ⟨147, true, (145213/1000000)⟩, ⟨259, true, (78607/200000)⟩, ⟨47, true, (50603/250000)⟩, ⟨379, true, (76643/250000)⟩, ⟨249, true, (9756/15625)⟩, ⟨256, true, (179941/1000000)⟩, ⟨149, true, (58057/250000)⟩, ⟨246, true, (47299/200000)⟩, ⟨69, true, (30887/200000)⟩, ⟨46, true, (121833/1000000)⟩, ⟨56, true, (202469/1000000)⟩, ⟨139, true, (131971/500000)⟩, ⟨15, true, (5083/40000)⟩, ⟨59, true, (77537/500000)⟩, ⟨148, true, (41959/250000)⟩, ⟨347, true, (35561/200000)⟩, ⟨247, true, (231551/1000000)⟩, ⟨234, true, (112873/1000000)⟩, ⟨235, true, (247089/1000000)⟩, ⟨129, true, (70121/200000)⟩, ⟨157, false, (34603/125000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 24, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 45, 49, 52, 53, 55, 56, 57, 59, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [52, 63, 21, 39, 42, 29, 59], ⟨179, true, (10007/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [50, 64, 66, 39, 21, 20], ⟨57, true, (96933/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [51, 65, 67, 40, 42, 54], ⟨247, false, (209419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 4, 26, 66, 43, 44, 76], ⟨237, true, (89681/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [51, 5, 27, 67, 55, 20], ⟨127, false, (350661/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [52, 6, 28, 68, 20, 73], ⟨347, true, (184507/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [52, 6, 66, 69, 38, 39, 37], ⟨67, true, (146447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [53, 7, 67, 70, 25, 34], ⟨247, true, (60033/250000)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (60033/250000)⟩, ⟨67, true, (146447/1000000)⟩, ⟨347, true, (184507/1000000)⟩, ⟨127, false, (350661/500000)⟩, ⟨237, true, (89681/500000)⟩, ⟨247, false, (209419/500000)⟩, ⟨57, true, (96933/500000)⟩, ⟨179, true, (10007/62500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [85, 40, 18], ⟨34, true, (5583/12500)⟩⟩, ⟨.polynomial 78, [86, 42, 16], ⟨35, true, (61771/100000)⟩⟩, ⟨.polynomial 44, [87, 3, 16], ⟨37, true, (120923/250000)⟩⟩, ⟨.polynomial 45, [88, 85, 22], ⟨38, true, (186731/500000)⟩⟩, ⟨.polynomial 46, [37, 10, 75], ⟨45, true, (244639/500000)⟩⟩, ⟨.polynomial 79, [5, 34, 76], ⟨245, true, (244453/500000)⟩⟩, ⟨.polynomial 93, [44, 84, 22], ⟨124, true, (589799/1000000)⟩⟩, ⟨.polynomial 49, [85, 84, 24], ⟨129, true, (354589/1000000)⟩⟩]
def state62 : List Endpoint := [⟨129, true, (354589/1000000)⟩, ⟨124, true, (589799/1000000)⟩, ⟨245, true, (244453/500000)⟩, ⟨45, true, (244639/500000)⟩, ⟨38, true, (186731/500000)⟩, ⟨37, true, (120923/250000)⟩, ⟨35, true, (61771/100000)⟩, ⟨34, true, (5583/12500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 0, [10, 81, 79], ⟨345, true, (370507/1000000)⟩⟩, ⟨.polynomial 50, [80, 40, 18], ⟨145, true, (399901/1000000)⟩⟩, ⟨.polynomial 1, [81, 78, 18], ⟨459, true, (61919/200000)⟩⟩, ⟨.polynomial 3, [9, 86, 7, 2, 74], ⟨358, true, (243881/1000000)⟩⟩, ⟨.polynomial 51, [98, 0, 8, 86, 74], ⟨138, true, (282031/1000000)⟩⟩, ⟨.polynomial 4, [61, 87, 94, 4, 34], ⟨235, true, (10437/40000)⟩⟩, ⟨.polynomial 80, [0, 89, 93, 5, 70], ⟨234, true, (14617/125000)⟩⟩, ⟨.polynomial 107, [96, 49, 19, 57, 26], ⟨239, true, (26419/100000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (26419/100000)⟩, ⟨234, true, (14617/125000)⟩, ⟨235, true, (10437/40000)⟩, ⟨138, true, (282031/1000000)⟩, ⟨358, true, (243881/1000000)⟩, ⟨459, true, (61919/200000)⟩, ⟨145, true, (399901/1000000)⟩, ⟨345, true, (370507/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 111, [7, 3, 91, 90, 37], ⟨358, true, (123573/500000)⟩⟩, ⟨.polynomial 94, [2, 62, 10, 92, 38], ⟨248, true, (123959/1000000)⟩⟩, ⟨.polynomial 112, [11, 87, 0, 49, 23], ⟨148, true, (173937/1000000)⟩⟩, ⟨.polynomial 8, [10, 50, 95, 90, 74], ⟨347, true, (186359/1000000)⟩⟩, ⟨.polynomial 108, [18, 9, 64, 11, 81], ⟨359, true, (90107/250000)⟩⟩, ⟨.polynomial 113, [19, 88, 64, 0, 41], ⟨59, true, (16229/100000)⟩⟩, ⟨.polynomial 109, [47, 93, 51, 12, 82], ⟨157, true, (40463/250000)⟩⟩, ⟨.polynomial 104, [52, 12, 55, 94, 83], ⟨579, true, (2493/20000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (2493/20000)⟩, ⟨157, true, (40463/250000)⟩, ⟨59, true, (16229/100000)⟩, ⟨359, true, (90107/250000)⟩, ⟨347, true, (186359/1000000)⟩, ⟨148, true, (173937/1000000)⟩, ⟨248, true, (123959/1000000)⟩, ⟨358, true, (123573/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨579, true, (2493/20000)⟩, ⟨157, true, (40463/250000)⟩, ⟨59, true, (16229/100000)⟩, ⟨359, true, (90107/250000)⟩, ⟨347, true, (186359/1000000)⟩, ⟨148, true, (173937/1000000)⟩, ⟨358, true, (123573/500000)⟩, ⟨239, true, (26419/100000)⟩, ⟨234, true, (14617/125000)⟩, ⟨235, true, (10437/40000)⟩, ⟨138, true, (282031/1000000)⟩, ⟨459, true, (61919/200000)⟩, ⟨145, true, (399901/1000000)⟩, ⟨345, true, (370507/1000000)⟩, ⟨129, true, (354589/1000000)⟩, ⟨124, true, (589799/1000000)⟩, ⟨245, true, (244453/500000)⟩, ⟨45, true, (244639/500000)⟩, ⟨37, true, (120923/250000)⟩, ⟨35, true, (61771/100000)⟩, ⟨34, true, (5583/12500)⟩, ⟨67, true, (146447/1000000)⟩, ⟨127, false, (350661/500000)⟩, ⟨237, true, (89681/500000)⟩, ⟨179, true, (10007/62500)⟩, ⟨147, false, (50729/200000)⟩, ⟨137, false, (502951/1000000)⟩, ⟨256, false, (227/625)⟩, ⟨146, false, (49161/100000)⟩, ⟨356, true, (322241/1000000)⟩, ⟨146, true, (16269/62500)⟩, ⟨169, true, (168589/1000000)⟩, ⟨135, false, (127239/200000)⟩, ⟨134, false, (300409/500000)⟩, ⟨149, false, (117651/250000)⟩, ⟨125, true, (513843/1000000)⟩, ⟨158, true, (341407/1000000)⟩, ⟨147, true, (145213/1000000)⟩, ⟨259, true, (78607/200000)⟩, ⟨379, true, (76643/250000)⟩, ⟨249, true, (9756/15625)⟩, ⟨256, true, (179941/1000000)⟩, ⟨149, true, (58057/250000)⟩, ⟨46, true, (121833/1000000)⟩, ⟨15, true, (5083/40000)⟩, ⟨157, false, (34603/125000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 28, 31, 34, 35, 36, 37, 39, 40, 41, 44, 45, 46, 49, 54, 55, 56, 58, 59, 60, 61, 64, 67, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 17, [77, 12, 44, 67, 32], ⟨14, true, (270153/1000000)⟩⟩, ⟨.polynomial 114, [0, 60, 75, 13, 35], ⟨15, true, (66207/500000)⟩⟩, ⟨.polynomial 56, [74, 44, 16, 69, 54], ⟨139, true, (53797/200000)⟩⟩, ⟨.polynomial 58, [16, 78, 15, 79, 68, 46, 36], ⟨56, true, (215179/1000000)⟩⟩, ⟨.polynomial 59, [17, 77, 65, 80, 70, 0, 54], ⟨46, true, (125687/1000000)⟩⟩, ⟨.polynomial 97, [29, 81, 44, 80, 2, 26, 31], ⟨69, true, (32923/200000)⟩⟩, ⟨.polynomial 63, [19, 75, 18, 77, 73, 47, 38], ⟨246, true, (246827/1000000)⟩⟩, ⟨.polynomial 82, [43, 78, 17, 48, 13, 76, 39], ⟨268, true, (33161/200000)⟩⟩]
def state65 : List Endpoint := [⟨268, true, (33161/200000)⟩, ⟨246, true, (246827/1000000)⟩, ⟨69, true, (32923/200000)⟩, ⟨46, true, (125687/1000000)⟩, ⟨56, true, (215179/1000000)⟩, ⟨139, true, (53797/200000)⟩, ⟨15, true, (66207/500000)⟩, ⟨14, true, (270153/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 23, [20, 76, 67, 1, 19, 77, 35], ⟨149, true, (244873/1000000)⟩⟩, ⟨.polynomial 23, [21, 77, 68, 2, 20, 78, 43], ⟨256, true, (188987/1000000)⟩⟩, ⟨.polynomial 115, [30, 78, 5, 17, 86, 50, 66], ⟨346, true, (235687/1000000)⟩⟩, ⟨.polynomial 83, [24, 25, 23, 18, 78, 49, 62], ⟨135, true, (248351/500000)⟩⟩, ⟨.polynomial 83, [25, 26, 24, 19, 79, 50, 44], ⟨249, true, (332857/500000)⟩⟩, ⟨.polynomial 83, [45, 64, 26, 27, 25, 20, 80], ⟨259, false, (643699/1000000)⟩⟩, ⟨.polynomial 66, [31, 11, 25, 91, 16, 81, 46], ⟨49, true, (231841/500000)⟩⟩, ⟨.polynomial 105, [26, 33, 17, 19, 0, 79, 69], ⟨379, true, (64671/200000)⟩⟩]
def state66 : List Endpoint := [⟨379, true, (64671/200000)⟩, ⟨49, true, (231841/500000)⟩, ⟨259, false, (643699/1000000)⟩, ⟨249, true, (332857/500000)⟩, ⟨135, true, (248351/500000)⟩, ⟨346, true, (235687/1000000)⟩, ⟨256, true, (188987/1000000)⟩, ⟨149, true, (244873/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 25, [35, 53, 14, 20, 93, 78, 48], ⟨47, true, (110283/500000)⟩⟩, ⟨.polynomial 116, [26, 54, 52, 21, 89, 79, 49], ⟨247, true, (12543/50000)⟩⟩, ⟨.polynomial 68, [53, 78, 77, 0, 32, 80, 43], ⟨259, true, (410393/1000000)⟩⟩, ⟨.polynomial 68, [54, 79, 78, 1, 33, 81, 5], ⟨147, true, (10107/62500)⟩⟩, ⟨.polynomial 117, [40, 21, 19, 84, 97, 82, 53], ⟨57, true, (205321/1000000)⟩⟩, ⟨.polynomial 30, [29, 22, 36, 85, 93, 83, 54], ⟨257, true, (165981/1000000)⟩⟩, ⟨.polynomial 106, [37, 22, 13, 0, 36, 84, 73], ⟨157, true, (86281/500000)⟩⟩, ⟨.polynomial 84, [39, 54, 34, 92, 4, 53, 74], ⟨156, true, (255717/1000000)⟩⟩]
def state67 : List Endpoint := [⟨156, true, (255717/1000000)⟩, ⟨157, true, (86281/500000)⟩, ⟨257, true, (165981/1000000)⟩, ⟨57, true, (205321/1000000)⟩, ⟨147, true, (10107/62500)⟩, ⟨259, true, (410393/1000000)⟩, ⟨247, true, (12543/50000)⟩, ⟨47, true, (110283/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨156, true, (255717/1000000)⟩, ⟨157, true, (86281/500000)⟩, ⟨257, true, (165981/1000000)⟩, ⟨57, true, (205321/1000000)⟩, ⟨147, true, (10107/62500)⟩, ⟨259, true, (410393/1000000)⟩, ⟨247, true, (12543/50000)⟩, ⟨47, true, (110283/500000)⟩, ⟨379, true, (64671/200000)⟩, ⟨259, false, (643699/1000000)⟩, ⟨249, true, (332857/500000)⟩, ⟨135, true, (248351/500000)⟩, ⟨346, true, (235687/1000000)⟩, ⟨256, true, (188987/1000000)⟩, ⟨149, true, (244873/1000000)⟩, ⟨268, true, (33161/200000)⟩, ⟨246, true, (246827/1000000)⟩, ⟨69, true, (32923/200000)⟩, ⟨46, true, (125687/1000000)⟩, ⟨56, true, (215179/1000000)⟩, ⟨139, true, (53797/200000)⟩, ⟨15, true, (66207/500000)⟩, ⟨14, true, (270153/1000000)⟩, ⟨579, true, (2493/20000)⟩, ⟨359, true, (90107/250000)⟩, ⟨347, true, (186359/1000000)⟩, ⟨148, true, (173937/1000000)⟩, ⟨234, true, (14617/125000)⟩, ⟨235, true, (10437/40000)⟩, ⟨459, true, (61919/200000)⟩, ⟨129, true, (354589/1000000)⟩, ⟨37, true, (120923/250000)⟩, ⟨127, false, (350661/500000)⟩, ⟨237, true, (89681/500000)⟩, ⟨146, false, (49161/100000)⟩, ⟨356, true, (322241/1000000)⟩, ⟨146, true, (16269/62500)⟩, ⟨157, false, (34603/125000)⟩, ⟨16, false, (103953/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 33, 35, 38, 42, 46, 47, 52, 53, 54, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 102, [65, 18, 12], ⟨34, true, (227187/500000)⟩⟩, ⟨.polynomial 86, [66, 20, 36], ⟨35, true, (31521/50000)⟩⟩, ⟨.polynomial 70, [20, 40, 36], ⟨14, false, (573829/1000000)⟩⟩, ⟨.polynomial 87, [19, 62, 39], ⟨124, true, (600131/1000000)⟩⟩, ⟨.polynomial 88, [17, 63, 4], ⟨125, true, (67213/125000)⟩⟩, ⟨.polynomial 110, [7, 37, 42], ⟨125, false, (162433/200000)⟩⟩, ⟨.polynomial 33, [31, 61, 59], ⟨345, true, (372359/1000000)⟩⟩, ⟨.polynomial 34, [60, 11, 8], ⟨145, true, (213637/500000)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (213637/500000)⟩, ⟨345, true, (372359/1000000)⟩, ⟨125, false, (162433/200000)⟩, ⟨125, true, (67213/125000)⟩, ⟨124, true, (600131/1000000)⟩, ⟨14, false, (573829/1000000)⟩, ⟨35, true, (31521/50000)⟩, ⟨34, true, (227187/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 73, [49, 37, 47], ⟨149, false, (464901/1000000)⟩⟩, ⟨.polynomial 35, [62, 60, 32], ⟨459, true, (6213/20000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (286363/500000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (627641/1000000)⟩⟩, ⟨.polynomial 37, [23], ⟨345, false, (251649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 26, 32, 80, 12, 40, 6], ⟨346, true, (30473/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 27, 33, 81, 77, 44, 64], ⟨169, true, (174577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 30, 77, 82, 37, 11, 41], ⟨146, true, (136179/500000)⟩⟩]
def state69 : List Endpoint := [⟨146, true, (136179/500000)⟩, ⟨169, true, (174577/1000000)⟩, ⟨346, true, (30473/125000)⟩, ⟨345, false, (251649/500000)⟩, ⟨135, false, (627641/1000000)⟩, ⟨134, false, (286363/500000)⟩, ⟨459, true, (6213/20000)⟩, ⟨149, false, (464901/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 74, 33, 83, 14, 44, 40], ⟨356, true, (338327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 75, 34, 84, 48, 50, 25], ⟨367, true, (31669/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [64, 1, 37, 83, 15, 7, 10], ⟨146, false, (233129/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [64, 72, 22, 26, 85, 8, 7], ⟨137, false, (489101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,1, false⟩, [64, 73, 22, 26, 16, 61], ⟨147, false, (121669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [65, 74, 23, 27, 16, 13], ⟨157, true, (177797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [66, 75, 24, 28, 27, 12], ⟨579, true, (131927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [67, 76, 25, 29, 53, 37, 73], ⟨179, true, (20729/125000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (20729/125000)⟩, ⟨579, true, (131927/1000000)⟩, ⟨157, true, (177797/1000000)⟩, ⟨147, false, (121669/500000)⟩, ⟨137, false, (489101/1000000)⟩, ⟨146, false, (233129/500000)⟩, ⟨367, true, (31669/125000)⟩, ⟨356, true, (338327/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [18, 24, 83, 37, 52, 85], ⟨236, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [12, 78, 80, 50, 24, 70], ⟨47, false, (351043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [13, 79, 81, 51, 92, 48, 47], ⟨17, true, (184951/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [68, 5, 31, 80, 72, 48], ⟨57, false, (166059/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 6, 32, 81, 55, 56, 89], ⟨237, true, (189927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [70, 7, 33, 82, 22, 86], ⟨347, true, (99281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [70, 7, 81, 83, 48, 49, 47], ⟨67, true, (153601/1000000)⟩⟩, ⟨.polynomial 43, [96, 49, 17], ⟨34, true, (462471/1000000)⟩⟩]
def state71 : List Endpoint := [⟨34, true, (462471/1000000)⟩, ⟨67, true, (153601/1000000)⟩, ⟨347, true, (99281/500000)⟩, ⟨237, true, (189927/1000000)⟩, ⟨57, false, (166059/500000)⟩, ⟨17, true, (184951/1000000)⟩, ⟨47, false, (351043/1000000)⟩, ⟨236, true, (237/2500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨34, true, (462471/1000000)⟩, ⟨67, true, (153601/1000000)⟩, ⟨347, true, (99281/500000)⟩, ⟨237, true, (189927/1000000)⟩, ⟨57, false, (166059/500000)⟩, ⟨17, true, (184951/1000000)⟩, ⟨47, false, (351043/1000000)⟩, ⟨236, true, (237/2500)⟩, ⟨179, true, (20729/125000)⟩, ⟨579, true, (131927/1000000)⟩, ⟨157, true, (177797/1000000)⟩, ⟨147, false, (121669/500000)⟩, ⟨137, false, (489101/1000000)⟩, ⟨146, false, (233129/500000)⟩, ⟨367, true, (31669/125000)⟩, ⟨146, true, (136179/500000)⟩, ⟨169, true, (174577/1000000)⟩, ⟨346, true, (30473/125000)⟩, ⟨135, false, (627641/1000000)⟩, ⟨134, false, (286363/500000)⟩, ⟨149, false, (464901/1000000)⟩, ⟨125, true, (67213/125000)⟩, ⟨257, true, (165981/1000000)⟩, ⟨147, true, (10107/62500)⟩, ⟨379, true, (64671/200000)⟩, ⟨259, false, (643699/1000000)⟩, ⟨249, true, (332857/500000)⟩, ⟨135, true, (248351/500000)⟩, ⟨256, true, (188987/1000000)⟩, ⟨246, true, (246827/1000000)⟩, ⟨46, true, (125687/1000000)⟩, ⟨139, true, (53797/200000)⟩, ⟨15, true, (66207/500000)⟩, ⟨14, true, (270153/1000000)⟩, ⟨234, true, (14617/125000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 27, 34, 36, 40, 41, 42, 43, 45, 48, 50, 52, 53, 54, 59, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 44, [55, 1, 14], ⟨37, true, (499953/1000000)⟩⟩, ⟨.polynomial 118, [8, 52, 47], ⟨123, true, (351/1250)⟩⟩, ⟨.polynomial 93, [31, 53, 17], ⟨124, true, (122437/200000)⟩⟩, ⟨.polynomial 49, [54, 53, 19], ⟨129, true, (360577/1000000)⟩⟩, ⟨.polynomial 0, [6, 51, 49], ⟨345, true, (192281/500000)⟩⟩, ⟨.polynomial 50, [50, 28, 15], ⟨145, true, (432509/1000000)⟩⟩, ⟨.polynomial 1, [51, 49, 15], ⟨459, true, (317927/1000000)⟩⟩, ⟨.polynomial 4, [41, 34, 5, 2, 26], ⟨235, true, (289959/1000000)⟩⟩]
def state72 : List Endpoint := [⟨235, true, (289959/1000000)⟩, ⟨459, true, (317927/1000000)⟩, ⟨145, true, (432509/1000000)⟩, ⟨345, true, (192281/500000)⟩, ⟨129, true, (360577/1000000)⟩, ⟨124, true, (122437/200000)⟩, ⟨123, true, (351/1250)⟩, ⟨37, true, (499953/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 80, [0, 56, 60, 3, 44], ⟨234, true, (24983/200000)⟩⟩, ⟨.polynomial 107, [7, 33, 12, 40, 21], ⟨239, true, (145047/500000)⟩⟩, ⟨.polynomial 119, [10, 33, 43, 12, 29], ⟨47, true, (112121/500000)⟩⟩, ⟨.polynomial 109, [32, 56, 33, 5, 49], ⟨157, true, (89537/500000)⟩⟩, ⟨.polynomial 17, [68, 6, 44, 61, 30], ⟨14, true, (146183/500000)⟩⟩, ⟨.polynomial 120, [42, 59, 64, 30, 26], ⟨236, true, (97857/1000000)⟩⟩, ⟨.polynomial 121, [13, 59, 3, 61, 18], ⟨347, true, (202789/1000000)⟩⟩, ⟨.polynomial 122, [14, 3, 20, 62, 27], ⟨57, true, (109107/500000)⟩⟩]
def state73 : List Endpoint := [⟨57, true, (109107/500000)⟩, ⟨347, true, (202789/1000000)⟩, ⟨236, true, (97857/1000000)⟩, ⟨14, true, (146183/500000)⟩, ⟨157, true, (89537/500000)⟩, ⟨47, true, (112121/500000)⟩, ⟨239, true, (145047/500000)⟩, ⟨234, true, (24983/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 123, [15, 24, 21, 40, 28], ⟨79, true, (145893/500000)⟩⟩, ⟨.polynomial 124, [1, 60, 0, 62, 23], ⟨579, true, (135111/1000000)⟩⟩, ⟨.polynomial 125, [44, 60, 14, 11, 43], ⟨149, true, (274271/1000000)⟩⟩, ⟨.polynomial 58, [14, 73, 13, 74, 46, 49, 38], ⟨56, true, (3021/12500)⟩⟩, ⟨.polynomial 59, [15, 73, 64, 75, 68, 0, 56], ⟨46, true, (133197/1000000)⟩⟩, ⟨.polynomial 63, [16, 72, 15, 7, 70, 49, 39], ⟨246, true, (66823/250000)⟩⟩, ⟨.polynomial 23, [16, 72, 64, 0, 15, 73, 42], ⟨256, true, (50897/250000)⟩⟩, ⟨.polynomial 115, [23, 73, 2, 13, 78, 49, 63], ⟨346, true, (63691/250000)⟩⟩]
def state74 : List Endpoint := [⟨346, true, (63691/250000)⟩, ⟨256, true, (50897/250000)⟩, ⟨246, true, (66823/250000)⟩, ⟨46, true, (133197/1000000)⟩, ⟨56, true, (3021/12500)⟩, ⟨149, true, (274271/1000000)⟩, ⟨579, true, (135111/1000000)⟩, ⟨79, true, (145893/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨346, true, (63691/250000)⟩, ⟨256, true, (50897/250000)⟩, ⟨46, true, (133197/1000000)⟩, ⟨56, true, (3021/12500)⟩, ⟨149, true, (274271/1000000)⟩, ⟨579, true, (135111/1000000)⟩, ⟨347, true, (202789/1000000)⟩, ⟨14, true, (146183/500000)⟩, ⟨157, true, (89537/500000)⟩, ⟨239, true, (145047/500000)⟩, ⟨234, true, (24983/200000)⟩, ⟨235, true, (289959/1000000)⟩, ⟨145, true, (432509/1000000)⟩, ⟨345, true, (192281/500000)⟩, ⟨129, true, (360577/1000000)⟩, ⟨124, true, (122437/200000)⟩, ⟨123, true, (351/1250)⟩, ⟨147, false, (121669/500000)⟩, ⟨135, false, (627641/1000000)⟩, ⟨134, false, (286363/500000)⟩, ⟨125, true, (67213/125000)⟩, ⟨147, true, (10107/62500)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 35, 42, 43, 45, 47, 59, 61, 62, 63, 65, 66, 67, 69, 71, 73, 79, 81] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 83, [18, 23, 13, 14, 12, 9, 31], ⟨259, false, (285603/500000)⟩⟩, ⟨.polynomial 116, [12, 22, 21, 7, 17, 30, 19], ⟨247, true, (58009/200000)⟩⟩, ⟨.polynomial 68, [1, 19, 22, 30, 16, 31, 0], ⟨159, false, (95599/500000)⟩⟩, ⟨.polynomial 68, [23, 31, 30, 1, 17, 32, 20], ⟨259, true, (454159/1000000)⟩⟩, ⟨.polynomial 68, [24, 32, 31, 2, 18, 33, 3], ⟨147, true, (7739/40000)⟩⟩, ⟨.polynomial 30, [15, 13, 20, 35, 21, 34, 24], ⟨257, true, (184061/1000000)⟩⟩, ⟨.polynomial 106, [21, 11, 10, 0, 20, 35, 29], ⟨157, true, (195537/1000000)⟩⟩, ⟨.polynomial 102, [39, 9, 7], ⟨34, true, (480961/1000000)⟩⟩]
def state75 : List Endpoint := [⟨34, true, (480961/1000000)⟩, ⟨157, true, (195537/1000000)⟩, ⟨257, true, (184061/1000000)⟩, ⟨147, true, (7739/40000)⟩, ⟨259, true, (454159/1000000)⟩, ⟨159, false, (95599/500000)⟩, ⟨247, true, (58009/200000)⟩, ⟨259, false, (285603/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 126, [4, 22, 5], ⟨125, true, (311769/500000)⟩⟩, ⟨.polynomial 33, [15, 39, 38], ⟨345, true, (388789/1000000)⟩⟩, ⟨.polynomial 34, [39, 5, 3], ⟨145, true, (120503/250000)⟩⟩, ⟨.polynomial 36, [0], ⟨134, false, (129497/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [38, 13, 15, 45, 4, 22, 2], ⟨346, true, (265533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [37, 42, 7, 11, 4, 2], ⟨157, true, (43141/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [36, 0, 9, 43, 4, 45], ⟨347, true, (113559/500000)⟩⟩, ⟨.polynomial 43, [47, 17, 2], ⟨34, true, (49173/100000)⟩⟩]
def state76 : List Endpoint := [⟨34, true, (49173/100000)⟩, ⟨347, true, (113559/500000)⟩, ⟨157, true, (43141/200000)⟩, ⟨346, true, (265533/1000000)⟩, ⟨134, false, (129497/250000)⟩, ⟨145, true, (120503/250000)⟩, ⟨345, true, (388789/1000000)⟩, ⟨125, true, (311769/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨34, true, (49173/100000)⟩, ⟨347, true, (113559/500000)⟩, ⟨157, true, (43141/200000)⟩, ⟨134, false, (129497/250000)⟩, ⟨147, true, (7739/40000)⟩, ⟨14, true, (146183/500000)⟩, ⟨45, false, (69/100)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 4, 11, 23, 41, 45, 46] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 0, [1, 8, 7], ⟨345, true, (206559/500000)⟩⟩, ⟨.polynomial 50, [8, 5, 3], ⟨145, true, (25109/50000)⟩⟩, ⟨.polynomial 127, [2, 0, 7, 1, 5], ⟨45, true, (709897/1000000)⟩⟩]
def state77 : List Endpoint := [⟨45, true, (709897/1000000)⟩, ⟨145, true, (25109/50000)⟩, ⟨345, true, (206559/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact false_of_endpoints (index := areaIndex (0,4,5))
    (l := 0) (u := 9) (low := (709897/1000000)) (high := (69/100))
    hstate77 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmmp
