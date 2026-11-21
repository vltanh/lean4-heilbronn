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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRpmppp

/-! The scalar contradiction of the HA/CR route Rpmpppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppppm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-114573087/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-48312130463/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-82976500351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-17471929203/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-33893/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((1151283127/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5304481123/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((23722043677/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-701250870627/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((40581782729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb21 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,8,2) false) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨139, false, (40183385379/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨239, false, (733589/1000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨157, true, (39318029027/200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,6,8) false (586533481519/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((586533481519/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (40183385379/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((40183385379/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((733589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (93547/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93547/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (34327/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((34327/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (8652190891/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((8652190891/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (93547/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((93547/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((733589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (164240721491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((164240721491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((733589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (431855262443/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((431855262443/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (128119118083/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((128119118083/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2562407569/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2562407569/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (13063850701/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((13063850701/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10132735709/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10132735709/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (245436603431/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((245436603431/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2562407569/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2562407569/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (34327/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((34327/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (16006497323/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((16006497323/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (111187449853/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((111187449853/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (260632468103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((260632468103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (21144583867/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((21144583867/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (170340047689/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((170340047689/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (558016952637/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-558016952637/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (39318029027/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-39318029027/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1347809109/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1347809109/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (33103718529/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-33103718529/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (8920896873/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-8920896873/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (5673/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-5673/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (122360848339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-122360848339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (7327547469/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-7327547469/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (595599242693/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-595599242693/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (3993502677/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3993502677/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (1,[37, 139]), (-1,[39, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(1,[135, 68]), (-1,[158, 36]), (-1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 5 1 8
def clause : Clause := [[(-1,[135, 78]), (-1,[158, 37]), (1,[138, 57]), (-1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (1,[357, 28]), (-1,[257, 38]), (-1,[237, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 1 7 9
def clause : Clause := [[(-1,[137, 89]), (1,[179, 38]), (-1,[379, 18]), (-1,[139, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 1 7 8
def clause : Clause := [[(-1,[17, 258]), (1,[178, 25]), (-1,[78, 125]), (-1,[18, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 0 3 7 8
def clause : Clause := [[(-1,[37, 158]), (-1,[378, 15]), (-1,[78, 135]), (1,[38, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (1,[167, 29]), (-1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (1,[168, 29]), (-1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (1,[789, 25]), (-1,[89, 257]), (-1,[79, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 7 0 3 5 8
def clause : Clause := [[(1,[35, 278]), (-1,[358, 27]), (-1,[58, 237]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 2 4 5 7
def clause : Clause := [[(-1,[245, 367]), (-1,[457, 236]), (-1,[257, 346]), (1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 5 0 3 4 8
def clause : Clause := [[(1,[34, 258]), (-1,[348, 25]), (-1,[48, 235]), (-1,[38, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 9 0 3 4 5
def clause : Clause := [[(-1,[34, 569]), (-1,[345, 69]), (-1,[45, 369]), (1,[35, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(1,[35, 789]), (-1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (-1,[129]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(1,[357, 179]), (-1,[137, 579]), (-1,[379, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(1,[57, 138]), (-1,[578, 13]), (-1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (277729/250000)
def clause : Clause := [(terms.index facts).getD []]
end C127

namespace C128
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 7 3 5 8 9
def clause : Clause := [[(-1,[358, 79]), (-1,[589, 37]), (1,[389, 57]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 7 3 5 6 8
def clause : Clause := [[(1,[356, 278]), (-1,[568, 237]), (-1,[368, 257]), (-1,[358, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(1,[35, 178]), (-1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,0,3,5,8⟩
def clause : Clause := [[(-1,[39, 589]), (-1,[59, 389]), (1,[89, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.supportPent (9,5,4,8,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C137

namespace C138
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 7 8 0 2 5 1
def clause : Clause := [[(1,[25, 178]), (-1,[125, 78]), (-1,[15, 278]), (-1,[12, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (-1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (-1,[379]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C103.terms (by
      have h := p.upper_area.2
      norm_num [C103.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (223/500) (38/125) (38/125) (277729/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (223/500) (3993502677/20000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (3993502677/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-3993502677/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    signed_clause hs C137.terms (by
      have h := p.upper_area.1
      norm_num [C137.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 78, 57], ⟨26, false, (59223/250000)⟩⟩, ⟨.polynomial 1, [60, 57, 33], ⟨125, true, (38259/100000)⟩⟩, ⟨.polynomial 2, [94, 77, 93, 88, 20], ⟨29, true, (315757/1000000)⟩⟩, ⟨.polynomial 2, [95, 78, 94, 89, 24], ⟨13, true, (72769/200000)⟩⟩, ⟨.polynomial 3, [92, 76, 90, 85, 17], ⟨36, true, (7121/40000)⟩⟩, ⟨.polynomial 4, [92, 84, 91, 85, 24], ⟨89, true, (7741/25000)⟩⟩, ⟨.polynomial 5, [98, 52, 94, 73, 23], ⟨235, true, (52123/500000)⟩⟩, ⟨.polynomial 6, [99, 50, 3, 73, 23], ⟨123, true, (157237/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (157237/1000000)⟩, ⟨235, true, (52123/500000)⟩, ⟨89, true, (7741/25000)⟩, ⟨36, true, (7121/40000)⟩, ⟨13, true, (72769/200000)⟩, ⟨29, true, (315757/1000000)⟩, ⟨125, true, (38259/100000)⟩, ⟨26, false, (59223/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [100, 49, 3, 74, 24], ⟨236, true, (93281/1000000)⟩⟩, ⟨.polynomial 8, [97, 58, 96, 60, 29], ⟨358, true, (27823/250000)⟩⟩, ⟨.polynomial 9, [6, 49, 96, 55, 12], ⟨37, true, (19127/125000)⟩⟩, ⟨.polynomial 10, [61, 48, 60, 49, 19], ⟨148, true, (23097/200000)⟩⟩, ⟨.polynomial 11, [103, 55, 87, 4, 30], ⟨129, true, (144339/1000000)⟩⟩, ⟨.polynomial 12, [91, 67, 86, 70, 12], ⟨168, true, (146041/1000000)⟩⟩, ⟨.polynomial 13, [101, 51, 94, 63, 19], ⟨48, true, (54651/500000)⟩⟩, ⟨.polynomial 14, [80, 102, 52, 107, 76, 103, 35], ⟨258, true, (68259/500000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (68259/500000)⟩, ⟨48, true, (54651/500000)⟩, ⟨168, true, (146041/1000000)⟩, ⟨129, true, (144339/1000000)⟩, ⟨148, true, (23097/200000)⟩, ⟨37, true, (19127/125000)⟩, ⟨358, true, (27823/250000)⟩, ⟨236, true, (93281/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [47, 11, 60, 97, 6, 94, 22], ⟨68, true, (94913/1000000)⟩⟩, ⟨.polynomial 16, [67, 88, 5, 6, 66, 94, 20], ⟨47, true, (123333/1000000)⟩⟩, ⟨.polynomial 17, [65, 89, 49, 7, 8, 95, 21], ⟨57, true, (172989/1000000)⟩⟩, ⟨.polynomial 18, [12, 90, 78, 106, 87, 99, 41], ⟨357, true, (29169/250000)⟩⟩, ⟨.polynomial 19, [79, 14, 72, 100, 78, 91, 42], ⟨579, true, (153321/1000000)⟩⟩, ⟨.polynomial 20, [66, 15, 60, 97, 64, 92, 38], ⟨179, true, (28931/200000)⟩⟩, ⟨.polynomial 21, [14, 94, 79, 108, 13, 97, 43], ⟨136, true, (158003/1000000)⟩⟩, ⟨.polynomial 22, [87, 95, 80, 106, 86, 98, 44], ⟨146, true, (175221/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (175221/1000000)⟩, ⟨136, true, (158003/1000000)⟩, ⟨179, true, (28931/200000)⟩, ⟨579, true, (153321/1000000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (172989/1000000)⟩, ⟨47, true, (123333/1000000)⟩, ⟨68, true, (94913/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [22, 96, 81, 103, 84, 99, 45], ⟨156, true, (78673/500000)⟩⟩, ⟨.polynomial 24, [7, 83, 95, 90, 108, 84, 49], ⟨479, true, (32309/200000)⟩⟩, ⟨.polynomial 25, [103, 10, 97, 24, 102, 85, 50], ⟨178, true, (144371/1000000)⟩⟩, ⟨.polynomial 26, [111, 14, 99, 91, 110, 84, 50], ⟨469, true, (100367/500000)⟩⟩, ⟨.polynomial 27, [71, 118, 103, 19, 114, 85, 46], ⟨269, true, (77399/500000)⟩⟩, ⟨.polynomial 28, [82, 25, 100, 21, 118, 74, 32], ⟨27, true, (107837/1000000)⟩⟩, ⟨.polynomial 29, [64, 26, 101, 80, 15, 75, 33], ⟨47, true, (123891/1000000)⟩⟩, ⟨.polynomial 30, [112, 74, 103, 78, 110, 8, 49], ⟨569, true, (18659/100000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (18659/100000)⟩, ⟨47, true, (123891/1000000)⟩, ⟨27, true, (107837/1000000)⟩, ⟨269, true, (77399/500000)⟩, ⟨469, true, (100367/500000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨479, true, (32309/200000)⟩, ⟨156, true, (78673/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [106, 75, 102, 9, 104, 77, 50], ⟨679, true, (6141/50000)⟩⟩, ⟨.polynomial 32, [22, 64, 73, 115, 104, 80, 50], ⟨157, true, (40967/200000)⟩⟩, ⟨.polynomial 33, [126, 61, 100, 112, 120, 91, 55], ⟨136, true, (7133/40000)⟩⟩, ⟨.polynomial 34, [127, 13, 101, 112, 32, 80, 51], ⟨127, true, (9303/62500)⟩⟩, ⟨.polynomial 35, [83, 62, 67, 78, 26, 64, 39], ⟨567, true, (120927/1000000)⟩⟩, ⟨.polynomial 36, [7, 18, 96], ⟨25, true, (186913/500000)⟩⟩, ⟨.polynomial 37, [128, 110, 9], ⟨29, true, (170399/500000)⟩⟩, ⟨.polynomial 38, [34, 117, 4], ⟨13, true, (8987/20000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (8987/20000)⟩, ⟨29, true, (170399/500000)⟩, ⟨25, true, (186913/500000)⟩, ⟨567, true, (120927/1000000)⟩, ⟨127, true, (9303/62500)⟩, ⟨136, true, (7133/40000)⟩, ⟨157, true, (40967/200000)⟩, ⟨679, true, (6141/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (8987/20000)⟩, ⟨29, true, (170399/500000)⟩, ⟨25, true, (186913/500000)⟩, ⟨567, true, (120927/1000000)⟩, ⟨127, true, (9303/62500)⟩, ⟨136, true, (7133/40000)⟩, ⟨157, true, (40967/200000)⟩, ⟨679, true, (6141/50000)⟩, ⟨569, true, (18659/100000)⟩, ⟨47, true, (123891/1000000)⟩, ⟨27, true, (107837/1000000)⟩, ⟨269, true, (77399/500000)⟩, ⟨469, true, (100367/500000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨479, true, (32309/200000)⟩, ⟨156, true, (78673/500000)⟩, ⟨146, true, (175221/1000000)⟩, ⟨179, true, (28931/200000)⟩, ⟨579, true, (153321/1000000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (172989/1000000)⟩, ⟨68, true, (94913/1000000)⟩, ⟨168, true, (146041/1000000)⟩, ⟨148, true, (23097/200000)⟩, ⟨37, true, (19127/125000)⟩, ⟨358, true, (27823/250000)⟩, ⟨36, true, (7121/40000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨139, false, (40183385379/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨239, false, (733589/1000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 26, 28, 29, 30, 35, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 82, 85, 87, 88, 89, 90, 91, 92, 93, 95, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 117, 118, 120, 121, 124, 125, 126, 128, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [26, 42, 84], ⟨369, false, (269797/500000)⟩⟩, ⟨.polynomial 40, [25, 84, 63], ⟨38, true, (42377/125000)⟩⟩, ⟨.polynomial 41, [93, 90, 18], ⟨14, true, (361221/1000000)⟩⟩, ⟨.polynomial 42, [94, 87, 15], ⟨49, true, (193367/500000)⟩⟩, ⟨.polynomial 43, [94, 92, 19], ⟨15, true, (171673/500000)⟩⟩, ⟨.polynomial 44, [95, 89, 13], ⟨59, true, (37259/100000)⟩⟩, ⟨.polynomial 45, [94, 27, 28], ⟨18, true, (166977/500000)⟩⟩, ⟨.polynomial 46, [92, 91, 14], ⟨79, true, (15441/50000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (15441/50000)⟩, ⟨18, true, (166977/500000)⟩, ⟨59, true, (37259/100000)⟩, ⟨15, true, (171673/500000)⟩, ⟨49, true, (193367/500000)⟩, ⟨14, true, (361221/1000000)⟩, ⟨38, true, (42377/125000)⟩, ⟨369, false, (269797/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [84, 78, 22], ⟨249, true, (69509/200000)⟩⟩, ⟨.polynomial 48, [83, 13, 15], ⟨125, true, (446683/1000000)⟩⟩, ⟨.polynomial 49, [84, 82, 13], ⟨256, true, (306927/1000000)⟩⟩, ⟨.polynomial 50, [85, 81, 29], ⟨259, true, (339321/1000000)⟩⟩, ⟨.polynomial 51, [16, 83, 25], ⟨128, true, (386219/1000000)⟩⟩, ⟨.polynomial 52, [32, 76, 16], ⟨356, true, (330603/1000000)⟩⟩, ⟨.polynomial 53, [78, 75, 31], ⟨139, true, (66131/200000)⟩⟩, ⟨.polynomial 54, [102, 64], ⟨127, true, (32733/200000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (32733/200000)⟩, ⟨139, true, (66131/200000)⟩, ⟨356, true, (330603/1000000)⟩, ⟨128, true, (386219/1000000)⟩, ⟨259, true, (339321/1000000)⟩, ⟨256, true, (306927/1000000)⟩, ⟨125, true, (446683/1000000)⟩, ⟨249, true, (69509/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 56, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,9, false⟩, [68, 92, 38, 28, 65, 57], ⟨79, false, (53303/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [69, 93, 39, 29, 17, 99, 44], ⟨378, true, (129017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [69, 93, 108, 115, 44, 101, 84], ⟨367, true, (53099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [70, 94, 109, 116, 114, 100, 6], ⟨369, true, (47703/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [71, 95, 110, 117, 114, 100, 82], ⟨456, true, (159697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [72, 96, 111, 118, 20, 100], ⟨146, true, (187073/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (187073/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (47703/125000)⟩, ⟨367, true, (53099/500000)⟩, ⟨378, true, (129017/1000000)⟩, ⟨79, false, (53303/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [73, 97, 112, 119, 20, 15, 81], ⟨469, true, (106787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [74, 98, 113, 120, 20, 15], ⟨156, true, (86869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [75, 99, 114, 121, 20, 14, 80], ⟨569, true, (41731/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [76, 100, 115, 122, 20, 14], ⟨168, true, (19797/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [77, 101, 116, 123, 20, 98, 45], ⟨679, true, (151821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [77, 100, 112, 39, 121, 107, 88], ⟨457, true, (64061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [78, 101, 113, 40, 24, 18, 83], ⟨579, true, (46707/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 36, 119, 57, 120, 56, 86], ⟨568, true, (97617/500000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (97617/500000)⟩, ⟨579, true, (46707/250000)⟩, ⟨457, true, (64061/500000)⟩, ⟨679, true, (151821/1000000)⟩, ⟨168, true, (19797/125000)⟩, ⟨569, true, (41731/200000)⟩, ⟨156, true, (86869/500000)⟩, ⟨469, true, (106787/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [75, 12, 115, 56, 29, 100, 55], ⟨147, true, (227433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [76, 13, 116, 57, 28, 98, 88], ⟨157, true, (320843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [77, 14, 117, 58, 124, 20, 2], ⟨567, true, (80329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [77, 96, 27, 59, 124, 60, 88], ⟨578, true, (60179/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [76, 10, 124, 126, 45, 6, 3], ⟨467, true, (139537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [77, 11, 125, 127, 120, 1, 50], ⟨678, true, (104429/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [77, 11, 122, 128, 40, 39], ⟨26, true, (103747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [78, 12, 123, 129, 84, 70], ⟨356, false, (715501/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, false, (715501/1000000)⟩, ⟨26, true, (103747/1000000)⟩, ⟨678, true, (104429/1000000)⟩, ⟨467, true, (139537/1000000)⟩, ⟨578, true, (60179/500000)⟩, ⟨567, true, (80329/500000)⟩, ⟨157, true, (320843/1000000)⟩, ⟨147, true, (227433/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, false, (715501/1000000)⟩, ⟨26, true, (103747/1000000)⟩, ⟨678, true, (104429/1000000)⟩, ⟨467, true, (139537/1000000)⟩, ⟨567, true, (80329/500000)⟩, ⟨157, true, (320843/1000000)⟩, ⟨147, true, (227433/1000000)⟩, ⟨579, true, (46707/250000)⟩, ⟨457, true, (64061/500000)⟩, ⟨679, true, (151821/1000000)⟩, ⟨168, true, (19797/125000)⟩, ⟨569, true, (41731/200000)⟩, ⟨469, true, (106787/500000)⟩, ⟨146, true, (187073/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (47703/125000)⟩, ⟨367, true, (53099/500000)⟩, ⟨378, true, (129017/1000000)⟩, ⟨79, false, (53303/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨127, true, (32733/200000)⟩, ⟨139, true, (66131/200000)⟩, ⟨256, true, (306927/1000000)⟩, ⟨369, false, (269797/500000)⟩, ⟨13, true, (8987/20000)⟩, ⟨29, true, (170399/500000)⟩, ⟨136, true, (7133/40000)⟩, ⟨269, true, (77399/500000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (172989/1000000)⟩, ⟨68, true, (94913/1000000)⟩, ⟨148, true, (23097/200000)⟩, ⟨36, true, (7121/40000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨139, false, (40183385379/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨239, false, (733589/1000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (106453/200000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 39, 40, 41, 45, 51, 53, 59, 60, 61, 63, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 1,9, false⟩, [46, 11, 87, 92, 19, 20], ⟨169, false, (212851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [47, 12, 88, 93, 46, 61], ⟨689, false, (599427/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [20, 11, 89, 90, 100, 86, 84], ⟨236, true, (31363/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 1,6, false⟩, [47, 70, 77, 87, 79, 30, 62], ⟨167, true, (12977/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [47, 9, 25, 81, 60, 51], ⟨17, false, (120749/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [48, 10, 26, 82, 59, 51, 94], ⟨79, false, (262221/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 11, 27, 83, 91, 79, 78], ⟨347, true, (17839/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [47, 12, 75, 37, 4, 30, 83], ⟨267, true, (25663/200000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (25663/200000)⟩, ⟨347, true, (17839/125000)⟩, ⟨79, false, (262221/500000)⟩, ⟨17, false, (120749/250000)⟩, ⟨167, true, (12977/125000)⟩, ⟨236, true, (31363/250000)⟩, ⟨689, false, (599427/1000000)⟩, ⟨169, false, (212851/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 12, 24, 38, 30, 69, 67], ⟨179, true, (73181/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [46, 0, 76, 77, 107, 106, 35], ⟨27, true, (38937/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,8, true⟩, [47, 1, 77, 78, 81, 43, 73], ⟨478, true, (24063/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, false⟩, [35, 20, 78, 27, 45, 106], ⟨37, true, (167269/1000000)⟩⟩, ⟨.polynomial 57, [100, 28], ⟨39, true, (11032/15625)⟩⟩, ⟨.polynomial 58, [3, 44, 90], ⟨25, true, (421737/1000000)⟩⟩, ⟨.polynomial 0, [15, 104, 90], ⟨12, true, (289747/1000000)⟩⟩, ⟨.polynomial 59, [16, 102, 43], ⟨29, true, (70309/200000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (70309/200000)⟩, ⟨12, true, (289747/1000000)⟩, ⟨25, true, (421737/1000000)⟩, ⟨39, true, (11032/15625)⟩, ⟨37, true, (167269/1000000)⟩, ⟨478, true, (24063/250000)⟩, ⟨27, true, (38937/250000)⟩, ⟨179, true, (73181/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [4, 102, 33], ⟨38, true, (194643/500000)⟩⟩, ⟨.polynomial 61, [110, 107, 30], ⟨14, true, (373073/1000000)⟩⟩, ⟨.polynomial 62, [111, 105, 30], ⟨49, true, (199787/500000)⟩⟩, ⟨.polynomial 63, [111, 106, 30], ⟨59, true, (78931/200000)⟩⟩, ⟨.polynomial 64, [110, 108, 16], ⟨17, true, (36227/125000)⟩⟩, ⟨.polynomial 65, [111, 53, 31], ⟨18, true, (346289/1000000)⟩⟩, ⟨.polynomial 66, [110, 109, 31], ⟨79, true, (337821/1000000)⟩⟩, ⟨.polynomial 67, [102, 15, 26], ⟨246, true, (90213/250000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (90213/250000)⟩, ⟨79, true, (337821/1000000)⟩, ⟨18, true, (346289/1000000)⟩, ⟨17, true, (36227/125000)⟩, ⟨59, true, (78931/200000)⟩, ⟨49, true, (199787/500000)⟩, ⟨14, true, (373073/1000000)⟩, ⟨38, true, (194643/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [101, 45, 29], ⟨125, true, (144377/250000)⟩⟩, ⟨.polynomial 68, [102, 17, 29], ⟨256, true, (381973/1000000)⟩⟩, ⟨.polynomial 69, [103, 100, 33], ⟨259, true, (93207/250000)⟩⟩, ⟨.polynomial 70, [48, 102, 56], ⟨128, true, (100259/250000)⟩⟩, ⟨.polynomial 71, [20, 103, 30], ⟨268, true, (20359/62500)⟩⟩, ⟨.polynomial 72, [22, 97, 35], ⟨134, true, (92629/200000)⟩⟩, ⟨.polynomial 73, [23, 46, 33], ⟨346, true, (388447/1000000)⟩⟩, ⟨.polynomial 74, [99, 48, 60], ⟨138, true, (91597/250000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (91597/250000)⟩, ⟨346, true, (388447/1000000)⟩, ⟨134, true, (92629/200000)⟩, ⟨268, true, (20359/62500)⟩, ⟨128, true, (100259/250000)⟩, ⟨259, true, (93207/250000)⟩, ⟨256, true, (381973/1000000)⟩, ⟨125, true, (144377/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨138, true, (91597/250000)⟩, ⟨346, true, (388447/1000000)⟩, ⟨134, true, (92629/200000)⟩, ⟨268, true, (20359/62500)⟩, ⟨128, true, (100259/250000)⟩, ⟨259, true, (93207/250000)⟩, ⟨256, true, (381973/1000000)⟩, ⟨125, true, (144377/250000)⟩, ⟨246, true, (90213/250000)⟩, ⟨79, true, (337821/1000000)⟩, ⟨18, true, (346289/1000000)⟩, ⟨17, true, (36227/125000)⟩, ⟨59, true, (78931/200000)⟩, ⟨49, true, (199787/500000)⟩, ⟨14, true, (373073/1000000)⟩, ⟨38, true, (194643/500000)⟩, ⟨29, true, (70309/200000)⟩, ⟨12, true, (289747/1000000)⟩, ⟨25, true, (421737/1000000)⟩, ⟨39, true, (11032/15625)⟩, ⟨478, true, (24063/250000)⟩, ⟨27, true, (38937/250000)⟩, ⟨179, true, (73181/500000)⟩, ⟨267, true, (25663/200000)⟩, ⟨347, true, (17839/125000)⟩, ⟨79, false, (262221/500000)⟩, ⟨17, false, (120749/250000)⟩, ⟨236, true, (31363/250000)⟩, ⟨689, false, (599427/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨356, false, (715501/1000000)⟩, ⟨567, true, (80329/500000)⟩, ⟨157, true, (320843/1000000)⟩, ⟨457, true, (64061/500000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (47703/125000)⟩, ⟨367, true, (53099/500000)⟩, ⟨378, true, (129017/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨127, true, (32733/200000)⟩, ⟨369, false, (269797/500000)⟩, ⟨13, true, (8987/20000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 36, 37, 40, 46, 47, 48, 49, 51, 52, 53, 56, 57, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [72, 71, 22], ⟨139, true, (166181/500000)⟩⟩, ⟨.polynomial 76, [19, 89, 17, 94, 53], ⟨26, true, (112263/1000000)⟩⟩, ⟨.polynomial 3, [97, 90, 21, 95, 54], ⟨36, true, (7191/40000)⟩⟩, ⟨.polynomial 4, [18, 15, 22, 95, 61], ⟨89, true, (401759/1000000)⟩⟩, ⟨.polynomial 6, [100, 3, 46, 87, 59], ⟨123, true, (48197/250000)⟩⟩, ⟨.polynomial 8, [100, 80, 20, 81, 64], ⟨358, true, (26167/200000)⟩⟩, ⟨.polynomial 77, [3, 77, 25, 42, 47], ⟨37, true, (84971/500000)⟩⟩, ⟨.polynomial 78, [2, 1, 91, 80, 52], ⟨235, true, (21659/200000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (21659/200000)⟩, ⟨37, true, (84971/500000)⟩, ⟨358, true, (26167/200000)⟩, ⟨123, true, (48197/250000)⟩, ⟨89, true, (401759/1000000)⟩, ⟨36, true, (7191/40000)⟩, ⟨26, true, (112263/1000000)⟩, ⟨139, true, (166181/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [25, 7, 98, 3, 65], ⟨129, true, (44579/250000)⟩⟩, ⟨.polynomial 79, [11, 75, 8, 79, 56], ⟨149, true, (102389/1000000)⟩⟩, ⟨.polynomial 80, [10, 76, 9, 77, 57], ⟨189, true, (68969/500000)⟩⟩, ⟨.polynomial 13, [26, 80, 103, 86, 57], ⟨48, true, (13123/100000)⟩⟩, ⟨.polynomial 81, [87, 79, 12, 81, 58], ⟨148, true, (123281/1000000)⟩⟩, ⟨.polynomial 14, [95, 28, 82, 109, 93, 108, 72], ⟨258, true, (80881/500000)⟩⟩, ⟨.polynomial 82, [96, 105, 84, 12, 95, 107, 64], ⟨46, true, (94599/1000000)⟩⟩, ⟨.polynomial 15, [82, 12, 15, 108, 9, 106, 62], ⟨68, true, (53509/500000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (53509/500000)⟩, ⟨46, true, (94599/1000000)⟩, ⟨258, true, (80881/500000)⟩, ⟨148, true, (123281/1000000)⟩, ⟨48, true, (13123/100000)⟩, ⟨189, true, (68969/500000)⟩, ⟨149, true, (102389/1000000)⟩, ⟨129, true, (44579/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [18, 103, 3, 9, 91, 27, 61], ⟨47, true, (131849/1000000)⟩⟩, ⟨.polynomial 17, [90, 104, 84, 10, 11, 28, 62], ⟨57, true, (47291/250000)⟩⟩, ⟨.polynomial 18, [10, 105, 97, 33, 103, 110, 79], ⟨357, true, (5483/40000)⟩⟩, ⟨.polynomial 20, [91, 15, 90, 29, 18, 106, 75], ⟨179, true, (180129/1000000)⟩⟩, ⟨.polynomial 83, [56, 16, 91, 4, 55, 107, 76], ⟨679, true, (39489/250000)⟩⟩, ⟨.polynomial 22, [102, 109, 99, 34, 29, 111, 81], ⟨146, true, (52271/250000)⟩⟩, ⟨.polynomial 23, [29, 110, 100, 34, 28, 112, 82], ⟨156, true, (113263/500000)⟩⟩, ⟨.polynomial 84, [101, 32, 46, 113, 63, 111, 83], ⟨167, true, (26339/250000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (26339/250000)⟩, ⟨156, true, (113263/500000)⟩, ⟨146, true, (52271/250000)⟩, ⟨679, true, (39489/250000)⟩, ⟨179, true, (180129/1000000)⟩, ⟨357, true, (5483/40000)⟩, ⟨57, true, (47291/250000)⟩, ⟨47, true, (131849/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [102, 20, 27, 114, 28, 112, 84], ⟨168, true, (188787/1000000)⟩⟩, ⟨.polynomial 86, [39, 104, 36, 107, 8, 32, 88], ⟨147, true, (11879/50000)⟩⟩, ⟨.polynomial 24, [9, 31, 35, 108, 39, 105, 89], ⟨479, true, (107393/500000)⟩⟩, ⟨.polynomial 25, [38, 13, 114, 34, 37, 106, 90], ⟨178, true, (38491/200000)⟩⟩, ⟨.polynomial 87, [115, 33, 24, 107, 37, 14, 91], ⟨789, true, (91799/500000)⟩⟩, ⟨.polynomial 26, [14, 20, 117, 110, 42, 107, 91], ⟨469, true, (58849/250000)⟩⟩, ⟨.polynomial 88, [123, 21, 118, 37, 42, 108, 92], ⟨569, true, (126503/500000)⟩⟩, ⟨.polynomial 27, [30, 29, 121, 58, 50, 109, 88], ⟨269, true, (89479/500000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (89479/500000)⟩, ⟨569, true, (126503/500000)⟩, ⟨469, true, (58849/250000)⟩, ⟨789, true, (91799/500000)⟩, ⟨178, true, (38491/200000)⟩, ⟨479, true, (107393/500000)⟩, ⟨147, true, (11879/50000)⟩, ⟨168, true, (188787/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [26, 53, 124, 117, 47, 111, 90], ⟨278, true, (9527/100000)⟩⟩, ⟨.polynomial 29, [53, 75, 120, 35, 21, 105, 78], ⟨47, true, (142793/1000000)⟩⟩, ⟨.polynomial 90, [116, 70, 67, 61, 113, 35, 64], ⟨247, true, (100143/1000000)⟩⟩, ⟨.polynomial 33, [131, 100, 118, 126, 54, 113, 95], ⟨136, true, (180341/1000000)⟩⟩, ⟨.polynomial 91, [30, 124, 128, 71, 51, 5, 94], ⟨689, true, (249337/1000000)⟩⟩, ⟨.polynomial 36, [58, 19, 116], ⟨25, true, (54739/125000)⟩⟩, ⟨.polynomial 92, [36, 129, 116], ⟨12, true, (298263/1000000)⟩⟩, ⟨.polynomial 37, [37, 127, 7], ⟨29, true, (384221/1000000)⟩⟩]
def state18 : List Endpoint := [⟨29, true, (384221/1000000)⟩, ⟨12, true, (298263/1000000)⟩, ⟨25, true, (54739/125000)⟩, ⟨689, true, (249337/1000000)⟩, ⟨136, true, (180341/1000000)⟩, ⟨247, true, (100143/1000000)⟩, ⟨47, true, (142793/1000000)⟩, ⟨278, true, (9527/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨29, true, (384221/1000000)⟩, ⟨12, true, (298263/1000000)⟩, ⟨25, true, (54739/125000)⟩, ⟨689, true, (249337/1000000)⟩, ⟨136, true, (180341/1000000)⟩, ⟨247, true, (100143/1000000)⟩, ⟨47, true, (142793/1000000)⟩, ⟨278, true, (9527/100000)⟩, ⟨269, true, (89479/500000)⟩, ⟨569, true, (126503/500000)⟩, ⟨469, true, (58849/250000)⟩, ⟨789, true, (91799/500000)⟩, ⟨178, true, (38491/200000)⟩, ⟨479, true, (107393/500000)⟩, ⟨147, true, (11879/50000)⟩, ⟨168, true, (188787/1000000)⟩, ⟨167, true, (26339/250000)⟩, ⟨156, true, (113263/500000)⟩, ⟨146, true, (52271/250000)⟩, ⟨679, true, (39489/250000)⟩, ⟨179, true, (180129/1000000)⟩, ⟨357, true, (5483/40000)⟩, ⟨57, true, (47291/250000)⟩, ⟨68, true, (53509/500000)⟩, ⟨46, true, (94599/1000000)⟩, ⟨258, true, (80881/500000)⟩, ⟨148, true, (123281/1000000)⟩, ⟨48, true, (13123/100000)⟩, ⟨189, true, (68969/500000)⟩, ⟨149, true, (102389/1000000)⟩, ⟨37, true, (84971/500000)⟩, ⟨358, true, (26167/200000)⟩, ⟨36, true, (7191/40000)⟩, ⟨26, true, (112263/1000000)⟩, ⟨256, true, (381973/1000000)⟩, ⟨39, true, (11032/15625)⟩, ⟨347, true, (17839/125000)⟩, ⟨79, false, (262221/500000)⟩, ⟨17, false, (120749/250000)⟩, ⟨689, false, (599427/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨567, true, (80329/500000)⟩, ⟨157, true, (320843/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨367, true, (53099/500000)⟩, ⟨378, true, (129017/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 34, 37, 38, 46, 59, 64, 65, 66, 68, 69, 71, 72, 74, 76, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 93, [30, 6, 36], ⟨34, true, (455447/1000000)⟩⟩, ⟨.polynomial 38, [33, 94, 5], ⟨13, true, (113279/250000)⟩⟩, ⟨.polynomial 39, [34, 62, 92], ⟨369, false, (134461/250000)⟩⟩, ⟨.polynomial 40, [33, 92, 48], ⟨38, true, (391959/1000000)⟩⟩, ⟨.polynomial 41, [28, 97, 22], ⟨14, true, (396683/1000000)⟩⟩, ⟨.polynomial 42, [29, 95, 15], ⟨49, true, (84599/200000)⟩⟩, ⟨.polynomial 43, [101, 99, 23], ⟨15, true, (206263/500000)⟩⟩, ⟨.polynomial 44, [102, 97, 16], ⟨59, true, (219503/500000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (219503/500000)⟩, ⟨15, true, (206263/500000)⟩, ⟨49, true, (84599/200000)⟩, ⟨14, true, (396683/1000000)⟩, ⟨38, true, (391959/1000000)⟩, ⟨369, false, (134461/250000)⟩, ⟨13, true, (113279/250000)⟩, ⟨34, true, (455447/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 94, [101, 99, 24], ⟨17, true, (72839/250000)⟩⟩, ⟨.polynomial 45, [102, 32, 24], ⟨18, true, (77761/200000)⟩⟩, ⟨.polynomial 46, [101, 100, 29], ⟨79, true, (85989/250000)⟩⟩, ⟨.polynomial 95, [34, 101, 14], ⟨89, true, (89871/200000)⟩⟩, ⟨.polynomial 47, [17, 93, 25], ⟨249, true, (407929/1000000)⟩⟩, ⟨.polynomial 96, [20, 94, 24], ⟨289, true, (92967/250000)⟩⟩, ⟨.polynomial 97, [50, 91, 28], ⟨134, true, (118323/250000)⟩⟩, ⟨.polynomial 98, [36, 92, 57], ⟨135, true, (275459/500000)⟩⟩]
def state20 : List Endpoint := [⟨135, true, (275459/500000)⟩, ⟨134, true, (118323/250000)⟩, ⟨289, true, (92967/250000)⟩, ⟨249, true, (407929/1000000)⟩, ⟨89, true, (89871/200000)⟩, ⟨79, true, (85989/250000)⟩, ⟨18, true, (77761/200000)⟩, ⟨17, true, (72839/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [37, 60, 57], ⟨356, true, (403931/1000000)⟩⟩, ⟨.polynomial 99, [21, 14, 57], ⟨139, false, (285177/500000)⟩⟩, ⟨.polynomial 53, [95, 94, 38], ⟨139, true, (366129/1000000)⟩⟩, ⟨.polynomial 100, [20, 57], ⟨27, true, (78721/500000)⟩⟩, ⟨.polynomial 54, [11, 87], ⟨127, true, (85457/500000)⟩⟩, ⟨.polynomial 101, [13, 58], ⟨579, true, (213949/1000000)⟩⟩, ⟨.polynomial 102, [31, 61], ⟨589, true, (104757/1000000)⟩⟩, ⟨.polynomial 103, [7], ⟨345, false, (224541/500000)⟩⟩]
def state21 : List Endpoint := [⟨345, false, (224541/500000)⟩, ⟨589, true, (104757/1000000)⟩, ⟨579, true, (213949/1000000)⟩, ⟨127, true, (85457/500000)⟩, ⟨27, true, (78721/500000)⟩, ⟨139, true, (366129/1000000)⟩, ⟨139, false, (285177/500000)⟩, ⟨356, true, (403931/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [92, 107, 46, 4, 23, 112, 104], ⟨347, true, (4781/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [93, 108, 47, 5, 21, 111, 56], ⟨378, true, (141927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [93, 108, 119, 59, 56, 113, 103], ⟨367, true, (687/6250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [94, 109, 120, 60, 62, 112, 8], ⟨369, true, (396043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [95, 110, 121, 61, 22, 15, 57], ⟨469, true, (240087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [96, 111, 122, 62, 123, 54, 101], ⟨568, true, (52529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [97, 112, 123, 63, 19, 111, 50], ⟨679, true, (85659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [98, 113, 124, 64, 19, 17, 59], ⟨689, true, (257867/1000000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (257867/1000000)⟩, ⟨679, true, (85659/500000)⟩, ⟨568, true, (52529/250000)⟩, ⟨469, true, (240087/1000000)⟩, ⟨369, true, (396043/1000000)⟩, ⟨367, true, (687/6250)⟩, ⟨378, true, (141927/1000000)⟩, ⟨347, true, (4781/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [98, 39, 121, 12, 128, 116, 106], ⟨457, true, (128587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [96, 54, 55, 63, 60, 112, 107], ⟨478, true, (49553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [95, 8, 123, 64, 29, 19, 60], ⟨147, true, (251199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [96, 9, 124, 65, 28, 19, 107], ⟨157, true, (343631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [97, 10, 125, 66, 131, 19, 6], ⟨567, true, (180519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,9, true⟩, [97, 9, 127, 69, 102, 122], ⟨269, false, (67371/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [98, 114, 27, 68, 132, 69, 15], ⟨578, true, (134863/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [97, 56, 132, 134, 45, 6, 4], ⟨467, true, (15141/100000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (15141/100000)⟩, ⟨578, true, (134863/1000000)⟩, ⟨269, false, (67371/200000)⟩, ⟨567, true, (180519/1000000)⟩, ⟨157, true, (343631/1000000)⟩, ⟨147, true, (251199/1000000)⟩, ⟨478, true, (49553/500000)⟩, ⟨457, true, (128587/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨467, true, (15141/100000)⟩, ⟨578, true, (134863/1000000)⟩, ⟨269, false, (67371/200000)⟩, ⟨567, true, (180519/1000000)⟩, ⟨157, true, (343631/1000000)⟩, ⟨147, true, (251199/1000000)⟩, ⟨478, true, (49553/500000)⟩, ⟨457, true, (128587/1000000)⟩, ⟨689, true, (257867/1000000)⟩, ⟨679, true, (85659/500000)⟩, ⟨469, true, (240087/1000000)⟩, ⟨369, true, (396043/1000000)⟩, ⟨367, true, (687/6250)⟩, ⟨378, true, (141927/1000000)⟩, ⟨347, true, (4781/31250)⟩, ⟨345, false, (224541/500000)⟩, ⟨589, true, (104757/1000000)⟩, ⟨579, true, (213949/1000000)⟩, ⟨127, true, (85457/500000)⟩, ⟨139, true, (366129/1000000)⟩, ⟨139, false, (285177/500000)⟩, ⟨18, true, (77761/200000)⟩, ⟨59, true, (219503/500000)⟩, ⟨14, true, (396683/1000000)⟩, ⟨13, true, (113279/250000)⟩, ⟨29, true, (384221/1000000)⟩, ⟨12, true, (298263/1000000)⟩, ⟨25, true, (54739/125000)⟩, ⟨247, true, (100143/1000000)⟩, ⟨47, true, (142793/1000000)⟩, ⟨278, true, (9527/100000)⟩, ⟨269, true, (89479/500000)⟩, ⟨569, true, (126503/500000)⟩, ⟨178, true, (38491/200000)⟩, ⟨156, true, (113263/500000)⟩, ⟨179, true, (180129/1000000)⟩, ⟨357, true, (5483/40000)⟩, ⟨57, true, (47291/250000)⟩, ⟨68, true, (53509/500000)⟩, ⟨46, true, (94599/1000000)⟩, ⟨358, true, (26167/200000)⟩, ⟨256, true, (381973/1000000)⟩, ⟨39, true, (11032/15625)⟩, ⟨79, false, (262221/500000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 30, 32, 35, 38, 40, 41, 42, 45, 46, 47, 48, 49, 52, 57, 60, 61, 62, 63, 64, 71, 74, 75, 77, 80, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [58, 34, 92, 94, 88, 1, 33], ⟨678, true, (22703/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [58, 33, 90, 95, 28, 26], ⟨26, true, (23871/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [59, 34, 91, 96, 58, 18], ⟨689, false, (14943/25000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [46, 12, 92, 93, 100, 90, 88], ⟨236, true, (125983/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [59, 8, 22, 87, 69, 61, 95], ⟨79, false, (130523/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [59, 22, 86, 88, 87, 39, 75], ⟨167, true, (109927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [58, 10, 83, 42, 2, 47, 88], ⟨267, true, (68761/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [27, 42, 83, 84, 104, 33, 32], ⟨27, true, (34791/200000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (34791/200000)⟩, ⟨267, true, (68761/500000)⟩, ⟨167, true, (109927/1000000)⟩, ⟨79, false, (130523/250000)⟩, ⟨236, true, (125983/1000000)⟩, ⟨689, false, (14943/25000)⟩, ⟨26, true, (23871/200000)⟩, ⟨678, true, (22703/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [28, 43, 84, 85, 32, 50], ⟨37, true, (189009/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [29, 44, 85, 86, 49, 81, 25], ⟨578, true, (137269/1000000)⟩⟩, ⟨.polynomial 57, [100, 22], ⟨39, true, (70977/100000)⟩⟩, ⟨.polynomial 58, [3, 48, 94], ⟨25, true, (456119/1000000)⟩⟩, ⟨.polynomial 59, [10, 101, 43], ⟨29, true, (391313/1000000)⟩⟩, ⟨.polynomial 104, [4, 42, 27], ⟨34, true, (242397/500000)⟩⟩, ⟨.polynomial 60, [5, 102, 27], ⟨38, true, (6624/15625)⟩⟩, ⟨.polynomial 62, [54, 104, 25], ⟨49, true, (213843/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (213843/500000)⟩, ⟨38, true, (6624/15625)⟩, ⟨34, true, (242397/500000)⟩, ⟨29, true, (391313/1000000)⟩, ⟨25, true, (456119/1000000)⟩, ⟨39, true, (70977/100000)⟩, ⟨578, true, (137269/1000000)⟩, ⟨37, true, (189009/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [108, 106, 10], ⟨17, true, (295927/1000000)⟩⟩, ⟨.polynomial 66, [107, 106, 26], ⟨79, true, (178659/500000)⟩⟩, ⟨.polynomial 105, [56, 107, 26], ⟨89, true, (91577/200000)⟩⟩, ⟨.polynomial 106, [47, 37, 24], ⟨124, true, (32641/62500)⟩⟩, ⟨.polynomial 67, [48, 13, 20], ⟨246, true, (15563/40000)⟩⟩, ⟨.polynomial 1, [104, 39, 25], ⟨125, true, (121509/200000)⟩⟩, ⟨.polynomial 68, [105, 15, 25], ⟨256, true, (411041/1000000)⟩⟩, ⟨.polynomial 69, [106, 104, 40], ⟨259, true, (399949/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (399949/1000000)⟩, ⟨256, true, (411041/1000000)⟩, ⟨125, true, (121509/200000)⟩, ⟨246, true, (15563/40000)⟩, ⟨124, true, (32641/62500)⟩, ⟨89, true, (91577/200000)⟩, ⟨79, true, (178659/500000)⟩, ⟨17, true, (295927/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [42, 54, 57], ⟨128, true, (458639/1000000)⟩⟩, ⟨.polynomial 71, [18, 55, 24], ⟨268, true, (346307/1000000)⟩⟩, ⟨.polynomial 72, [40, 103, 31], ⟨134, true, (497191/1000000)⟩⟩, ⟨.polynomial 73, [41, 39, 27], ⟨346, true, (207161/500000)⟩⟩, ⟨.polynomial 107, [64, 105, 32], ⟨135, true, (286853/500000)⟩⟩, ⟨.polynomial 74, [106, 42, 62], ⟨138, true, (213691/500000)⟩⟩, ⟨.polynomial 76, [18, 119, 17, 124, 87], ⟨26, true, (123027/1000000)⟩⟩, ⟨.polynomial 3, [127, 120, 20, 125, 88], ⟨36, true, (36063/200000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (36063/200000)⟩, ⟨26, true, (123027/1000000)⟩, ⟨138, true, (213691/500000)⟩, ⟨135, true, (286853/500000)⟩, ⟨346, true, (207161/500000)⟩, ⟨134, true, (497191/1000000)⟩, ⟨268, true, (346307/1000000)⟩, ⟨128, true, (458639/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 108, [129, 111, 18, 118, 93], ⟨234, true, (96331/1000000)⟩⟩, ⟨.polynomial 6, [130, 52, 57, 118, 93], ⟨123, true, (197959/1000000)⟩⟩, ⟨.polynomial 8, [130, 113, 19, 114, 98], ⟨358, true, (8561/62500)⟩⟩, ⟨.polynomial 9, [59, 111, 24, 112, 55], ⟨37, true, (11851/62500)⟩⟩, ⟨.polynomial 78, [2, 1, 122, 7, 86], ⟨235, true, (116623/1000000)⟩⟩, ⟨.polynomial 109, [23, 111, 132, 116, 52], ⟨48, true, (70873/500000)⟩⟩, ⟨.polynomial 110, [10, 112, 117, 83, 53], ⟨468, true, (118873/1000000)⟩⟩, ⟨.polynomial 80, [9, 110, 58, 111, 91], ⟨189, true, (154529/1000000)⟩⟩]
def state28 : List Endpoint := [⟨189, true, (154529/1000000)⟩, ⟨468, true, (118873/1000000)⟩, ⟨48, true, (70873/500000)⟩, ⟨235, true, (116623/1000000)⟩, ⟨37, true, (11851/62500)⟩, ⟨358, true, (8561/62500)⟩, ⟨123, true, (197959/1000000)⟩, ⟨234, true, (96331/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨189, true, (154529/1000000)⟩, ⟨468, true, (118873/1000000)⟩, ⟨48, true, (70873/500000)⟩, ⟨235, true, (116623/1000000)⟩, ⟨37, true, (11851/62500)⟩, ⟨358, true, (8561/62500)⟩, ⟨234, true, (96331/1000000)⟩, ⟨36, true, (36063/200000)⟩, ⟨26, true, (123027/1000000)⟩, ⟨138, true, (213691/500000)⟩, ⟨135, true, (286853/500000)⟩, ⟨134, true, (497191/1000000)⟩, ⟨268, true, (346307/1000000)⟩, ⟨128, true, (458639/1000000)⟩, ⟨259, true, (399949/1000000)⟩, ⟨256, true, (411041/1000000)⟩, ⟨125, true, (121509/200000)⟩, ⟨246, true, (15563/40000)⟩, ⟨124, true, (32641/62500)⟩, ⟨89, true, (91577/200000)⟩, ⟨79, true, (178659/500000)⟩, ⟨17, true, (295927/1000000)⟩, ⟨49, true, (213843/500000)⟩, ⟨38, true, (6624/15625)⟩, ⟨34, true, (242397/500000)⟩, ⟨29, true, (391313/1000000)⟩, ⟨25, true, (456119/1000000)⟩, ⟨39, true, (70977/100000)⟩, ⟨578, true, (137269/1000000)⟩, ⟨27, true, (34791/200000)⟩, ⟨267, true, (68761/500000)⟩, ⟨79, false, (130523/250000)⟩, ⟨236, true, (125983/1000000)⟩, ⟨689, false, (14943/25000)⟩, ⟨467, true, (15141/100000)⟩, ⟨269, false, (67371/200000)⟩, ⟨567, true, (180519/1000000)⟩, ⟨157, true, (343631/1000000)⟩, ⟨478, true, (49553/500000)⟩, ⟨457, true, (128587/1000000)⟩, ⟨369, true, (396043/1000000)⟩, ⟨367, true, (687/6250)⟩, ⟨378, true, (141927/1000000)⟩, ⟨347, true, (4781/31250)⟩, ⟨127, true, (85457/500000)⟩, ⟨139, true, (366129/1000000)⟩, ⟨18, true, (77761/200000)⟩, ⟨59, true, (219503/500000)⟩, ⟨14, true, (396683/1000000)⟩, ⟨13, true, (113279/250000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 40, 42, 43, 44, 46, 47, 51, 52, 53, 54, 58, 59, 61, 62, 63, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [84, 77, 9, 79, 57], ⟨148, true, (8463/62500)⟩⟩, ⟨.polynomial 111, [26, 46, 97, 91, 66], ⟨129, true, (208751/1000000)⟩⟩, ⟨.polynomial 112, [29, 80, 49, 85, 66], ⟨359, true, (54501/250000)⟩⟩, ⟨.polynomial 113, [92, 7, 42, 104, 91, 27, 71], ⟨247, true, (106947/1000000)⟩⟩, ⟨.polynomial 82, [93, 101, 84, 12, 22, 103, 65], ⟨46, true, (50041/500000)⟩⟩, ⟨.polynomial 15, [82, 12, 14, 104, 10, 102, 63], ⟨68, true, (114453/1000000)⟩⟩, ⟨.polynomial 16, [17, 99, 5, 10, 90, 27, 62], ⟨47, true, (144109/1000000)⟩⟩, ⟨.polynomial 17, [17, 100, 84, 11, 12, 28, 63], ⟨57, true, (102887/500000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (102887/500000)⟩, ⟨47, true, (144109/1000000)⟩, ⟨68, true, (114453/1000000)⟩, ⟨46, true, (50041/500000)⟩, ⟨247, true, (106947/1000000)⟩, ⟨359, true, (54501/250000)⟩, ⟨129, true, (208751/1000000)⟩, ⟨148, true, (8463/62500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [11, 101, 96, 31, 100, 106, 79], ⟨357, true, (144743/1000000)⟩⟩, ⟨.polynomial 20, [91, 28, 90, 55, 54, 102, 75], ⟨179, true, (40441/200000)⟩⟩, ⟨.polynomial 83, [51, 29, 91, 4, 50, 103, 76], ⟨679, true, (8767/50000)⟩⟩, ⟨.polynomial 22, [29, 105, 98, 33, 28, 107, 81], ⟨146, true, (223997/1000000)⟩⟩, ⟨.polynomial 23, [28, 106, 99, 59, 27, 108, 82], ⟨156, true, (243833/1000000)⟩⟩, ⟨.polynomial 84, [100, 33, 43, 109, 57, 107, 83], ⟨167, true, (11137/100000)⟩⟩, ⟨.polynomial 85, [101, 33, 26, 110, 27, 108, 84], ⟨168, true, (52813/250000)⟩⟩, ⟨.polynomial 114, [99, 41, 17, 18, 38, 104, 84], ⟨258, true, (170693/1000000)⟩⟩]
def state30 : List Endpoint := [⟨258, true, (170693/1000000)⟩, ⟨168, true, (52813/250000)⟩, ⟨167, true, (11137/100000)⟩, ⟨156, true, (243833/1000000)⟩, ⟨146, true, (223997/1000000)⟩, ⟨679, true, (8767/50000)⟩, ⟨179, true, (40441/200000)⟩, ⟨357, true, (144743/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 86, [64, 104, 37, 105, 9, 32, 89], ⟨147, true, (258919/1000000)⟩⟩, ⟨.polynomial 25, [38, 1, 110, 33, 63, 105, 90], ⟨178, true, (207497/1000000)⟩⟩, ⟨.polynomial 115, [17, 21, 27, 107, 102, 34, 77], ⟨258, true, (87021/500000)⟩⟩, ⟨.polynomial 88, [118, 17, 113, 35, 66, 106, 91], ⟨569, true, (276059/1000000)⟩⟩, ⟨.polynomial 27, [65, 28, 116, 52, 47, 107, 87], ⟨269, true, (38329/200000)⟩⟩, ⟨.polynomial 89, [26, 50, 119, 113, 44, 109, 89], ⟨278, true, (20609/200000)⟩⟩, ⟨.polynomial 29, [60, 71, 115, 33, 24, 104, 78], ⟨47, true, (151199/1000000)⟩⟩, ⟨.polynomial 33, [124, 98, 113, 120, 50, 110, 93], ⟨136, true, (180963/1000000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (180963/1000000)⟩, ⟨47, true, (151199/1000000)⟩, ⟨278, true, (20609/200000)⟩, ⟨269, true, (38329/200000)⟩, ⟨569, true, (276059/1000000)⟩, ⟨258, true, (87021/500000)⟩, ⟨178, true, (207497/1000000)⟩, ⟨147, true, (258919/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 116, [48, 4, 109, 118, 124, 64, 92], ⟨469, true, (263467/1000000)⟩⟩, ⟨.polynomial 91, [30, 119, 123, 65, 48, 5, 93], ⟨689, true, (55231/200000)⟩⟩, ⟨.polynomial 117, [23, 119, 73, 68, 53, 54, 94], ⟨789, true, (209759/1000000)⟩⟩, ⟨.polynomial 36, [56, 19, 115], ⟨25, true, (472729/1000000)⟩⟩, ⟨.polynomial 92, [36, 125, 115], ⟨12, true, (309027/1000000)⟩⟩, ⟨.polynomial 37, [37, 123, 8], ⟨29, true, (50959/125000)⟩⟩, ⟨.polynomial 93, [34, 7, 73], ⟨34, true, (493807/1000000)⟩⟩, ⟨.polynomial 118, [35, 23, 22], ⟨35, true, (540133/1000000)⟩⟩]
def state32 : List Endpoint := [⟨35, true, (540133/1000000)⟩, ⟨34, true, (493807/1000000)⟩, ⟨29, true, (50959/125000)⟩, ⟨12, true, (309027/1000000)⟩, ⟨25, true, (472729/1000000)⟩, ⟨789, true, (209759/1000000)⟩, ⟨689, true, (55231/200000)⟩, ⟨469, true, (263467/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨35, true, (540133/1000000)⟩, ⟨34, true, (493807/1000000)⟩, ⟨29, true, (50959/125000)⟩, ⟨12, true, (309027/1000000)⟩, ⟨25, true, (472729/1000000)⟩, ⟨789, true, (209759/1000000)⟩, ⟨689, true, (55231/200000)⟩, ⟨469, true, (263467/1000000)⟩, ⟨136, true, (180963/1000000)⟩, ⟨47, true, (151199/1000000)⟩, ⟨278, true, (20609/200000)⟩, ⟨269, true, (38329/200000)⟩, ⟨569, true, (276059/1000000)⟩, ⟨258, true, (87021/500000)⟩, ⟨178, true, (207497/1000000)⟩, ⟨147, true, (258919/1000000)⟩, ⟨168, true, (52813/250000)⟩, ⟨167, true, (11137/100000)⟩, ⟨156, true, (243833/1000000)⟩, ⟨146, true, (223997/1000000)⟩, ⟨679, true, (8767/50000)⟩, ⟨179, true, (40441/200000)⟩, ⟨357, true, (144743/1000000)⟩, ⟨57, true, (102887/500000)⟩, ⟨68, true, (114453/1000000)⟩, ⟨46, true, (50041/500000)⟩, ⟨247, true, (106947/1000000)⟩, ⟨148, true, (8463/62500)⟩, ⟨189, true, (154529/1000000)⟩, ⟨468, true, (118873/1000000)⟩, ⟨48, true, (70873/500000)⟩, ⟨37, true, (11851/62500)⟩, ⟨358, true, (8561/62500)⟩, ⟨234, true, (96331/1000000)⟩, ⟨36, true, (36063/200000)⟩, ⟨26, true, (123027/1000000)⟩, ⟨259, true, (399949/1000000)⟩, ⟨256, true, (411041/1000000)⟩, ⟨39, true, (70977/100000)⟩, ⟨27, true, (34791/200000)⟩, ⟨267, true, (68761/500000)⟩, ⟨79, false, (130523/250000)⟩, ⟨689, false, (14943/25000)⟩, ⟨467, true, (15141/100000)⟩, ⟨269, false, (67371/200000)⟩, ⟨567, true, (180519/1000000)⟩, ⟨157, true, (343631/1000000)⟩, ⟨367, true, (687/6250)⟩, ⟨378, true, (141927/1000000)⟩, ⟨347, true, (4781/31250)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 39, 40, 46, 47, 59, 61, 62, 63, 65, 66, 67, 68, 69, 73, 74, 75, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [34, 96, 8], ⟨13, true, (227139/500000)⟩⟩, ⟨.polynomial 39, [35, 65, 94], ⟨369, false, (67163/125000)⟩⟩, ⟨.polynomial 40, [33, 94, 50], ⟨38, true, (424543/1000000)⟩⟩, ⟨.polynomial 41, [28, 99, 22], ⟨14, true, (417079/1000000)⟩⟩, ⟨.polynomial 42, [29, 97, 11], ⟨49, true, (456549/1000000)⟩⟩, ⟨.polynomial 43, [103, 101, 23], ⟨15, true, (429833/1000000)⟩⟩, ⟨.polynomial 44, [104, 99, 18], ⟨59, true, (462059/1000000)⟩⟩, ⟨.polynomial 94, [103, 101, 24], ⟨17, true, (29737/100000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (29737/100000)⟩, ⟨59, true, (462059/1000000)⟩, ⟨15, true, (429833/1000000)⟩, ⟨49, true, (456549/1000000)⟩, ⟨14, true, (417079/1000000)⟩, ⟨38, true, (424543/1000000)⟩, ⟨369, false, (67163/125000)⟩, ⟨13, true, (227139/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [104, 32, 24], ⟨18, true, (83741/200000)⟩⟩, ⟨.polynomial 46, [103, 102, 29], ⟨79, true, (18067/50000)⟩⟩, ⟨.polynomial 95, [34, 103, 16], ⟨89, true, (60451/125000)⟩⟩, ⟨.polynomial 119, [37, 51, 54], ⟨246, true, (395879/1000000)⟩⟩, ⟨.polynomial 120, [98, 56, 62], ⟨129, false, (228353/500000)⟩⟩, ⟨.polynomial 96, [23, 98, 18], ⟨289, true, (101451/250000)⟩⟩, ⟨.polynomial 97, [63, 95, 29], ⟨134, true, (504911/1000000)⟩⟩, ⟨.polynomial 98, [37, 96, 61], ⟨135, true, (290687/500000)⟩⟩]
def state34 : List Endpoint := [⟨135, true, (290687/500000)⟩, ⟨134, true, (504911/1000000)⟩, ⟨289, true, (101451/250000)⟩, ⟨129, false, (228353/500000)⟩, ⟨246, true, (395879/1000000)⟩, ⟨89, true, (60451/125000)⟩, ⟨79, true, (18067/50000)⟩, ⟨18, true, (83741/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [38, 63, 61], ⟨356, true, (217591/500000)⟩⟩, ⟨.polynomial 99, [25, 15, 67], ⟨139, false, (71149/125000)⟩⟩, ⟨.polynomial 53, [99, 98, 39], ⟨139, true, (77641/200000)⟩⟩, ⟨.polynomial 54, [11, 90], ⟨127, true, (87221/500000)⟩⟩, ⟨.polynomial 102, [32, 62], ⟨589, true, (57381/500000)⟩⟩, ⟨.polynomial 103, [5], ⟨345, false, (209313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [94, 109, 45, 61, 23, 55, 106], ⟨347, true, (161373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [95, 110, 46, 62, 20, 113, 55], ⟨378, true, (37193/250000)⟩⟩]
def state35 : List Endpoint := [⟨378, true, (37193/250000)⟩, ⟨347, true, (161373/1000000)⟩, ⟨345, false, (209313/500000)⟩, ⟨589, true, (57381/500000)⟩, ⟨127, true, (87221/500000)⟩, ⟨139, true, (77641/200000)⟩, ⟨139, false, (71149/125000)⟩, ⟨356, true, (217591/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [95, 110, 120, 59, 55, 115, 105], ⟨367, true, (114247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [96, 111, 121, 60, 63, 114, 6], ⟨369, true, (202751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [97, 112, 122, 61, 123, 39, 102], ⟨568, true, (109231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [98, 113, 123, 62, 17, 112, 48], ⟨679, true, (183781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [99, 114, 124, 63, 17, 14, 56], ⟨689, true, (282157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [99, 39, 121, 68, 128, 117, 107], ⟨457, true, (65089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [100, 40, 122, 69, 55, 18, 59], ⟨467, true, (79563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [101, 41, 123, 70, 24, 67, 10], ⟨579, true, (234297/1000000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (234297/1000000)⟩, ⟨467, true, (79563/500000)⟩, ⟨457, true, (65089/500000)⟩, ⟨689, true, (282157/1000000)⟩, ⟨679, true, (183781/1000000)⟩, ⟨568, true, (109231/500000)⟩, ⟨369, true, (202751/500000)⟩, ⟨367, true, (114247/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [101, 43, 125, 67, 104, 91], ⟨256, false, (119169/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [100, 55, 56, 64, 63, 116, 111], ⟨478, true, (101221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [99, 10, 126, 65, 30, 19, 61], ⟨147, true, (34017/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [100, 11, 127, 66, 29, 19, 111], ⟨157, true, (14211/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [101, 12, 128, 67, 134, 19, 9], ⟨567, true, (192697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [101, 117, 27, 68, 134, 69, 16], ⟨578, true, (142557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [100, 50, 131, 136, 42, 40], ⟨26, true, (63907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [101, 51, 132, 137, 39, 77], ⟨36, true, (181457/1000000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (181457/1000000)⟩, ⟨26, true, (63907/500000)⟩, ⟨578, true, (142557/1000000)⟩, ⟨567, true, (192697/1000000)⟩, ⟨157, true, (14211/40000)⟩, ⟨147, true, (34017/125000)⟩, ⟨478, true, (101221/1000000)⟩, ⟨256, false, (119169/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨36, true, (181457/1000000)⟩, ⟨26, true, (63907/500000)⟩, ⟨578, true, (142557/1000000)⟩, ⟨567, true, (192697/1000000)⟩, ⟨157, true, (14211/40000)⟩, ⟨147, true, (34017/125000)⟩, ⟨478, true, (101221/1000000)⟩, ⟨256, false, (119169/200000)⟩, ⟨579, true, (234297/1000000)⟩, ⟨467, true, (79563/500000)⟩, ⟨457, true, (65089/500000)⟩, ⟨689, true, (282157/1000000)⟩, ⟨679, true, (183781/1000000)⟩, ⟨369, true, (202751/500000)⟩, ⟨367, true, (114247/1000000)⟩, ⟨378, true, (37193/250000)⟩, ⟨347, true, (161373/1000000)⟩, ⟨345, false, (209313/500000)⟩, ⟨589, true, (57381/500000)⟩, ⟨127, true, (87221/500000)⟩, ⟨139, true, (77641/200000)⟩, ⟨139, false, (71149/125000)⟩, ⟨129, false, (228353/500000)⟩, ⟨18, true, (83741/200000)⟩, ⟨59, true, (462059/1000000)⟩, ⟨49, true, (456549/1000000)⟩, ⟨14, true, (417079/1000000)⟩, ⟨13, true, (227139/500000)⟩, ⟨29, true, (50959/125000)⟩, ⟨12, true, (309027/1000000)⟩, ⟨789, true, (209759/1000000)⟩, ⟨136, true, (180963/1000000)⟩, ⟨47, true, (151199/1000000)⟩, ⟨278, true, (20609/200000)⟩, ⟨269, true, (38329/200000)⟩, ⟨569, true, (276059/1000000)⟩, ⟨178, true, (207497/1000000)⟩, ⟨156, true, (243833/1000000)⟩, ⟨179, true, (40441/200000)⟩, ⟨357, true, (144743/1000000)⟩, ⟨57, true, (102887/500000)⟩, ⟨68, true, (114453/1000000)⟩, ⟨46, true, (50041/500000)⟩, ⟨247, true, (106947/1000000)⟩, ⟨358, true, (8561/62500)⟩, ⟨256, true, (411041/1000000)⟩, ⟨39, true, (70977/100000)⟩, ⟨267, true, (68761/500000)⟩, ⟨79, false, (130523/250000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 31, 33, 35, 36, 39, 42, 43, 45, 48, 49, 50, 51, 52, 54, 58, 61, 62, 63, 64, 65, 66, 72, 77, 78, 80, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [61, 35, 92, 97, 91, 2, 30], ⟨678, true, (23429/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [62, 36, 93, 98, 61, 19], ⟨689, false, (149067/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [50, 14, 94, 95, 101, 92, 90], ⟨236, true, (31533/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [62, 7, 22, 89, 71, 64, 97], ⟨79, false, (130223/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [63, 8, 23, 90, 26, 56], ⟨179, false, (11277/31250)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [12, 8, 52, 91, 77, 103, 47], ⟨47, false, (22253/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [64, 14, 90, 92, 91, 43, 79], ⟨167, true, (112121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [63, 11, 87, 46, 4, 52, 92], ⟨267, true, (70591/500000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (70591/500000)⟩, ⟨167, true, (112121/1000000)⟩, ⟨47, false, (22253/62500)⟩, ⟨179, false, (11277/31250)⟩, ⟨79, false, (130223/250000)⟩, ⟨236, true, (31533/250000)⟩, ⟨689, false, (149067/250000)⟩, ⟨678, true, (23429/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [29, 46, 87, 88, 107, 37, 36], ⟨27, true, (17971/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [30, 47, 88, 89, 36, 55], ⟨37, true, (190193/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [31, 48, 89, 90, 54, 85, 28], ⟨578, true, (29069/200000)⟩⟩, ⟨.polynomial 57, [104, 25], ⟨39, true, (714097/1000000)⟩⟩, ⟨.polynomial 58, [3, 52, 98], ⟨25, true, (119621/250000)⟩⟩, ⟨.polynomial 59, [14, 105, 47], ⟨29, true, (412459/1000000)⟩⟩, ⟨.polynomial 104, [4, 46, 30], ⟨34, true, (100553/200000)⟩⟩, ⟨.polynomial 121, [5, 55, 54], ⟨35, true, (54071/100000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (54071/100000)⟩, ⟨34, true, (100553/200000)⟩, ⟨29, true, (412459/1000000)⟩, ⟨25, true, (119621/250000)⟩, ⟨39, true, (714097/1000000)⟩, ⟨578, true, (29069/200000)⟩, ⟨37, true, (190193/1000000)⟩, ⟨27, true, (17971/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 122, [16, 111, 47], ⟨13, true, (22771/50000)⟩⟩, ⟨.polynomial 60, [7, 108, 32], ⟨38, true, (86393/200000)⟩⟩, ⟨.polynomial 64, [113, 111, 11], ⟨17, true, (298121/1000000)⟩⟩, ⟨.polynomial 66, [112, 111, 31], ⟨79, true, (369781/1000000)⟩⟩, ⟨.polynomial 105, [61, 112, 31], ⟨89, true, (48961/100000)⟩⟩, ⟨.polynomial 106, [64, 40, 26], ⟨124, true, (22141/40000)⟩⟩, ⟨.polynomial 67, [65, 14, 31], ⟨246, true, (81451/200000)⟩⟩, ⟨.polynomial 1, [109, 42, 27], ⟨125, true, (622717/1000000)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (622717/1000000)⟩, ⟨246, true, (81451/200000)⟩, ⟨124, true, (22141/40000)⟩, ⟨89, true, (48961/100000)⟩, ⟨79, true, (369781/1000000)⟩, ⟨17, true, (298121/1000000)⟩, ⟨38, true, (86393/200000)⟩, ⟨13, true, (22771/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [110, 16, 27], ⟨256, true, (426879/1000000)⟩⟩, ⟨.polynomial 69, [111, 109, 33], ⟨259, true, (420297/1000000)⟩⟩, ⟨.polynomial 70, [45, 59, 62], ⟨128, true, (60623/125000)⟩⟩, ⟨.polynomial 71, [19, 60, 26], ⟨268, true, (90343/250000)⟩⟩, ⟨.polynomial 72, [44, 108, 33], ⟨134, true, (526509/1000000)⟩⟩, ⟨.polynomial 73, [45, 43, 38], ⟨346, true, (217373/500000)⟩⟩, ⟨.polynomial 107, [69, 110, 34], ⟨135, true, (296509/500000)⟩⟩, ⟨.polynomial 74, [111, 46, 67], ⟨138, true, (449269/1000000)⟩⟩]
def state41 : List Endpoint := [⟨138, true, (449269/1000000)⟩, ⟨135, true, (296509/500000)⟩, ⟨346, true, (217373/500000)⟩, ⟨134, true, (526509/1000000)⟩, ⟨268, true, (90343/250000)⟩, ⟨128, true, (60623/125000)⟩, ⟨259, true, (420297/1000000)⟩, ⟨256, true, (426879/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨138, true, (449269/1000000)⟩, ⟨135, true, (296509/500000)⟩, ⟨346, true, (217373/500000)⟩, ⟨134, true, (526509/1000000)⟩, ⟨268, true, (90343/250000)⟩, ⟨128, true, (60623/125000)⟩, ⟨259, true, (420297/1000000)⟩, ⟨256, true, (426879/1000000)⟩, ⟨125, true, (622717/1000000)⟩, ⟨246, true, (81451/200000)⟩, ⟨124, true, (22141/40000)⟩, ⟨89, true, (48961/100000)⟩, ⟨79, true, (369781/1000000)⟩, ⟨17, true, (298121/1000000)⟩, ⟨38, true, (86393/200000)⟩, ⟨13, true, (22771/50000)⟩, ⟨35, true, (54071/100000)⟩, ⟨34, true, (100553/200000)⟩, ⟨29, true, (412459/1000000)⟩, ⟨25, true, (119621/250000)⟩, ⟨39, true, (714097/1000000)⟩, ⟨578, true, (29069/200000)⟩, ⟨27, true, (17971/100000)⟩, ⟨267, true, (70591/500000)⟩, ⟨47, false, (22253/62500)⟩, ⟨179, false, (11277/31250)⟩, ⟨79, false, (130223/250000)⟩, ⟨236, true, (31533/250000)⟩, ⟨689, false, (149067/250000)⟩, ⟨567, true, (192697/1000000)⟩, ⟨157, true, (14211/40000)⟩, ⟨478, true, (101221/1000000)⟩, ⟨579, true, (234297/1000000)⟩, ⟨457, true, (65089/500000)⟩, ⟨369, true, (202751/500000)⟩, ⟨367, true, (114247/1000000)⟩, ⟨378, true, (37193/250000)⟩, ⟨347, true, (161373/1000000)⟩, ⟨345, false, (209313/500000)⟩, ⟨127, true, (87221/500000)⟩, ⟨139, true, (77641/200000)⟩, ⟨139, false, (71149/125000)⟩, ⟨18, true, (83741/200000)⟩, ⟨59, true, (462059/1000000)⟩, ⟨49, true, (456549/1000000)⟩, ⟨14, true, (417079/1000000)⟩, ⟨57, true, (102887/500000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 35, 36, 38, 40, 42, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 76, [19, 90, 18, 95, 59], ⟨26, true, (2021/15625)⟩⟩, ⟨.polynomial 3, [17, 91, 21, 96, 60], ⟨36, true, (182169/1000000)⟩⟩, ⟨.polynomial 108, [99, 82, 19, 89, 64], ⟨234, true, (99327/1000000)⟩⟩, ⟨.polynomial 6, [100, 43, 18, 89, 64], ⟨123, true, (50321/250000)⟩⟩, ⟨.polynomial 8, [20, 84, 18, 85, 69], ⟨358, true, (6969/50000)⟩⟩, ⟨.polynomial 9, [20, 82, 25, 83, 46], ⟨37, true, (95543/500000)⟩⟩, ⟨.polynomial 78, [2, 1, 93, 7, 59], ⟨235, true, (120587/1000000)⟩⟩, ⟨.polynomial 109, [24, 82, 103, 87, 45], ⟨48, true, (3121/20000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (3121/20000)⟩, ⟨235, true, (120587/1000000)⟩, ⟨37, true, (95543/500000)⟩, ⟨358, true, (6969/50000)⟩, ⟨123, true, (50321/250000)⟩, ⟨234, true, (99327/1000000)⟩, ⟨36, true, (182169/1000000)⟩, ⟨26, true, (2021/15625)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 10, [11, 83, 88, 84, 46], ⟨148, true, (146909/1000000)⟩⟩, ⟨.polynomial 110, [11, 84, 89, 57, 47], ⟨468, true, (66029/500000)⟩⟩, ⟨.polynomial 80, [10, 82, 50, 83, 64], ⟨189, true, (6537/40000)⟩⟩, ⟨.polynomial 123, [89, 43, 88, 41, 36], ⟨357, true, (151941/1000000)⟩⟩, ⟨.polynomial 111, [30, 52, 104, 98, 73], ⟨129, true, (45907/200000)⟩⟩, ⟨.polynomial 112, [33, 87, 56, 92, 73], ⟨359, true, (225787/1000000)⟩⟩, ⟨.polynomial 113, [99, 8, 47, 111, 98, 31, 78], ⟨247, true, (109381/1000000)⟩⟩, ⟨.polynomial 82, [100, 108, 91, 14, 25, 110, 72], ⟨46, true, (5233/50000)⟩⟩]
def state43 : List Endpoint := [⟨46, true, (5233/50000)⟩, ⟨247, true, (109381/1000000)⟩, ⟨359, true, (225787/1000000)⟩, ⟨129, true, (45907/200000)⟩, ⟨357, true, (151941/1000000)⟩, ⟨189, true, (6537/40000)⟩, ⟨468, true, (66029/500000)⟩, ⟨148, true, (146909/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [89, 14, 16, 111, 11, 109, 70], ⟨68, true, (117633/1000000)⟩⟩, ⟨.polynomial 124, [98, 106, 92, 11, 97, 63, 41], ⟨358, true, (4397/31250)⟩⟩, ⟨.polynomial 16, [21, 107, 9, 12, 98, 31, 71], ⟨47, true, (15183/100000)⟩⟩, ⟨.polynomial 20, [97, 30, 96, 61, 59, 108, 81], ⟨179, true, (1351/6250)⟩⟩, ⟨.polynomial 83, [55, 31, 97, 3, 54, 109, 82], ⟨679, true, (187497/1000000)⟩⟩, ⟨.polynomial 22, [31, 111, 104, 65, 30, 113, 87], ⟨146, true, (237097/1000000)⟩⟩, ⟨.polynomial 23, [30, 112, 105, 65, 29, 114, 88], ⟨156, true, (252877/1000000)⟩⟩, ⟨.polynomial 84, [106, 35, 46, 115, 62, 113, 89], ⟨167, true, (57329/500000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (57329/500000)⟩, ⟨156, true, (252877/1000000)⟩, ⟨146, true, (237097/1000000)⟩, ⟨679, true, (187497/1000000)⟩, ⟨179, true, (1351/6250)⟩, ⟨47, true, (15183/100000)⟩, ⟨358, true, (4397/31250)⟩, ⟨68, true, (117633/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 85, [107, 35, 28, 116, 29, 114, 90], ⟨168, true, (223487/1000000)⟩⟩, ⟨.polynomial 114, [105, 44, 17, 18, 39, 110, 90], ⟨258, true, (177987/1000000)⟩⟩, ⟨.polynomial 86, [71, 110, 39, 111, 7, 34, 95], ⟨147, true, (68097/250000)⟩⟩, ⟨.polynomial 25, [40, 1, 116, 35, 69, 111, 96], ⟨178, true, (108633/500000)⟩⟩, ⟨.polynomial 115, [19, 21, 28, 113, 108, 36, 83], ⟨258, true, (18253/100000)⟩⟩, ⟨.polynomial 88, [124, 16, 119, 37, 72, 112, 97], ⟨569, true, (72259/250000)⟩⟩, ⟨.polynomial 27, [70, 29, 122, 57, 50, 113, 93], ⟨269, true, (200363/1000000)⟩⟩, ⟨.polynomial 89, [13, 53, 125, 119, 45, 115, 95], ⟨278, true, (21123/200000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (21123/200000)⟩, ⟨269, true, (200363/1000000)⟩, ⟨569, true, (72259/250000)⟩, ⟨258, true, (18253/100000)⟩, ⟨178, true, (108633/500000)⟩, ⟨147, true, (68097/250000)⟩, ⟨258, true, (177987/1000000)⟩, ⟨168, true, (223487/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [63, 47, 121, 35, 24, 110, 85], ⟨47, true, (31761/200000)⟩⟩, ⟨.polynomial 125, [54, 48, 122, 34, 127, 111, 86], ⟨57, true, (212349/1000000)⟩⟩, ⟨.polynomial 33, [131, 105, 120, 127, 54, 117, 100], ⟨136, true, (181687/1000000)⟩⟩, ⟨.polynomial 116, [52, 5, 116, 125, 131, 69, 99], ⟨469, true, (69763/250000)⟩⟩, ⟨.polynomial 91, [18, 126, 130, 70, 50, 6, 100], ⟨689, true, (144329/500000)⟩⟩, ⟨.polynomial 117, [23, 126, 80, 73, 57, 58, 101], ⟨789, true, (225513/1000000)⟩⟩, ⟨.polynomial 36, [60, 4, 122], ⟨25, true, (485059/1000000)⟩⟩, ⟨.polynomial 92, [38, 132, 122], ⟨12, true, (19709/62500)⟩⟩]
def state46 : List Endpoint := [⟨12, true, (19709/62500)⟩, ⟨25, true, (485059/1000000)⟩, ⟨789, true, (225513/1000000)⟩, ⟨689, true, (144329/500000)⟩, ⟨469, true, (69763/250000)⟩, ⟨136, true, (181687/1000000)⟩, ⟨57, true, (212349/1000000)⟩, ⟨47, true, (31761/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨12, true, (19709/62500)⟩, ⟨25, true, (485059/1000000)⟩, ⟨789, true, (225513/1000000)⟩, ⟨689, true, (144329/500000)⟩, ⟨469, true, (69763/250000)⟩, ⟨136, true, (181687/1000000)⟩, ⟨57, true, (212349/1000000)⟩, ⟨47, true, (31761/200000)⟩, ⟨278, true, (21123/200000)⟩, ⟨269, true, (200363/1000000)⟩, ⟨569, true, (72259/250000)⟩, ⟨258, true, (18253/100000)⟩, ⟨178, true, (108633/500000)⟩, ⟨147, true, (68097/250000)⟩, ⟨168, true, (223487/1000000)⟩, ⟨167, true, (57329/500000)⟩, ⟨156, true, (252877/1000000)⟩, ⟨146, true, (237097/1000000)⟩, ⟨679, true, (187497/1000000)⟩, ⟨179, true, (1351/6250)⟩, ⟨358, true, (4397/31250)⟩, ⟨68, true, (117633/1000000)⟩, ⟨46, true, (5233/50000)⟩, ⟨247, true, (109381/1000000)⟩, ⟨357, true, (151941/1000000)⟩, ⟨189, true, (6537/40000)⟩, ⟨468, true, (66029/500000)⟩, ⟨148, true, (146909/1000000)⟩, ⟨48, true, (3121/20000)⟩, ⟨37, true, (95543/500000)⟩, ⟨234, true, (99327/1000000)⟩, ⟨36, true, (182169/1000000)⟩, ⟨26, true, (2021/15625)⟩, ⟨346, true, (217373/500000)⟩, ⟨259, true, (420297/1000000)⟩, ⟨256, true, (426879/1000000)⟩, ⟨39, true, (714097/1000000)⟩, ⟨27, true, (17971/100000)⟩, ⟨267, true, (70591/500000)⟩, ⟨79, false, (130223/250000)⟩, ⟨689, false, (149067/250000)⟩, ⟨567, true, (192697/1000000)⟩, ⟨157, true, (14211/40000)⟩, ⟨367, true, (114247/1000000)⟩, ⟨378, true, (37193/250000)⟩, ⟨347, true, (161373/1000000)⟩, ⟨139, true, (77641/200000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 37, 38, 39, 42, 46, 47, 60, 62, 63, 66, 68, 69, 70, 75, 76, 77, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [32, 89, 9], ⟨29, true, (422707/1000000)⟩⟩, ⟨.polynomial 37, [33, 67, 90], ⟨269, false, (166797/500000)⟩⟩, ⟨.polynomial 93, [31, 9, 47], ⟨34, true, (15977/31250)⟩⟩, ⟨.polynomial 118, [32, 9, 27], ⟨35, true, (34711/62500)⟩⟩, ⟨.polynomial 38, [35, 96, 9], ⟨13, true, (57107/125000)⟩⟩, ⟨.polynomial 39, [36, 66, 94], ⟨369, false, (10709/20000)⟩⟩, ⟨.polynomial 40, [35, 94, 50], ⟨38, true, (216429/500000)⟩⟩, ⟨.polynomial 41, [29, 99, 24], ⟨14, true, (434757/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (434757/1000000)⟩, ⟨38, true, (216429/500000)⟩, ⟨369, false, (10709/20000)⟩, ⟨13, true, (57107/125000)⟩, ⟨35, true, (34711/62500)⟩, ⟨34, true, (15977/31250)⟩, ⟨269, false, (166797/500000)⟩, ⟨29, true, (422707/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [30, 97, 12], ⟨49, true, (59589/125000)⟩⟩, ⟨.polynomial 43, [103, 101, 25], ⟨15, true, (438877/1000000)⟩⟩, ⟨.polynomial 44, [104, 99, 20], ⟨59, true, (118759/250000)⟩⟩, ⟨.polynomial 94, [103, 101, 26], ⟨17, true, (150329/500000)⟩⟩, ⟨.polynomial 45, [104, 33, 26], ⟨18, true, (10853/25000)⟩⟩, ⟨.polynomial 46, [103, 102, 31], ⟨79, true, (373497/1000000)⟩⟩, ⟨.polynomial 95, [35, 103, 17], ⟨89, true, (499291/1000000)⟩⟩, ⟨.polynomial 120, [97, 13, 62], ⟨129, false, (90689/200000)⟩⟩]
def state48 : List Endpoint := [⟨129, false, (90689/200000)⟩, ⟨89, true, (499291/1000000)⟩, ⟨79, true, (373497/1000000)⟩, ⟨18, true, (10853/25000)⟩, ⟨17, true, (150329/500000)⟩, ⟨59, true, (118759/250000)⟩, ⟨15, true, (438877/1000000)⟩, ⟨49, true, (59589/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [24, 97, 18], ⟨289, true, (6627/15625)⟩⟩, ⟨.polynomial 97, [62, 94, 30], ⟨134, true, (526761/1000000)⟩⟩, ⟨.polynomial 98, [42, 95, 60], ⟨135, true, (75027/125000)⟩⟩, ⟨.polynomial 126, [73, 65, 69], ⟨359, false, (71897/100000)⟩⟩, ⟨.polynomial 52, [44, 63, 61], ⟨356, true, (91777/200000)⟩⟩, ⟨.polynomial 99, [26, 15, 68], ⟨139, false, (283307/500000)⟩⟩, ⟨.polynomial 53, [99, 98, 41], ⟨139, true, (5027/12500)⟩⟩, ⟨.polynomial 54, [11, 91], ⟨127, true, (17637/100000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (17637/100000)⟩, ⟨139, true, (5027/12500)⟩, ⟨139, false, (283307/500000)⟩, ⟨356, true, (91777/200000)⟩, ⟨359, false, (71897/100000)⟩, ⟨135, true, (75027/125000)⟩, ⟨134, true, (526761/1000000)⟩, ⟨289, true, (6627/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 102, [34, 64], ⟨589, true, (120567/1000000)⟩⟩, ⟨.polynomial 103, [6], ⟨345, false, (49973/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [95, 109, 32, 63, 23, 56, 106], ⟨347, true, (165917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [96, 110, 33, 64, 20, 113, 47], ⟨378, true, (151231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [96, 110, 120, 60, 57, 115, 105], ⟨367, true, (11457/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [97, 111, 121, 61, 65, 114, 6], ⟨369, true, (412353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [98, 112, 122, 62, 123, 41, 102], ⟨568, true, (55919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [99, 113, 123, 63, 17, 112, 50], ⟨679, true, (96177/500000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (96177/500000)⟩, ⟨568, true, (55919/250000)⟩, ⟨369, true, (412353/1000000)⟩, ⟨367, true, (11457/100000)⟩, ⟨378, true, (151231/1000000)⟩, ⟨347, true, (165917/1000000)⟩, ⟨345, false, (49973/125000)⟩, ⟨589, true, (120567/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [100, 114, 124, 64, 17, 15, 57], ⟨689, true, (294619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [100, 41, 121, 70, 128, 117, 107], ⟨457, true, (8169/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [101, 42, 122, 71, 23, 68, 9], ⟨579, true, (122931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [101, 44, 124, 67, 104, 91], ⟨256, false, (595161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [100, 60, 42, 65, 64, 115, 110], ⟨478, true, (104163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [99, 9, 125, 66, 29, 19, 64], ⟨147, true, (288279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [100, 10, 126, 67, 60, 71, 64], ⟨467, true, (84539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [101, 11, 127, 68, 29, 20, 111], ⟨157, true, (72329/200000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (72329/200000)⟩, ⟨467, true, (84539/500000)⟩, ⟨147, true, (288279/1000000)⟩, ⟨478, true, (104163/1000000)⟩, ⟨256, false, (595161/1000000)⟩, ⟨579, true, (122931/500000)⟩, ⟨457, true, (8169/62500)⟩, ⟨689, true, (294619/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨157, true, (72329/200000)⟩, ⟨467, true, (84539/500000)⟩, ⟨147, true, (288279/1000000)⟩, ⟨478, true, (104163/1000000)⟩, ⟨256, false, (595161/1000000)⟩, ⟨579, true, (122931/500000)⟩, ⟨457, true, (8169/62500)⟩, ⟨689, true, (294619/1000000)⟩, ⟨679, true, (96177/500000)⟩, ⟨568, true, (55919/250000)⟩, ⟨369, true, (412353/1000000)⟩, ⟨367, true, (11457/100000)⟩, ⟨378, true, (151231/1000000)⟩, ⟨347, true, (165917/1000000)⟩, ⟨345, false, (49973/125000)⟩, ⟨589, true, (120567/1000000)⟩, ⟨127, true, (17637/100000)⟩, ⟨139, true, (5027/12500)⟩, ⟨139, false, (283307/500000)⟩, ⟨356, true, (91777/200000)⟩, ⟨359, false, (71897/100000)⟩, ⟨129, false, (90689/200000)⟩, ⟨79, true, (373497/1000000)⟩, ⟨18, true, (10853/25000)⟩, ⟨17, true, (150329/500000)⟩, ⟨59, true, (118759/250000)⟩, ⟨15, true, (438877/1000000)⟩, ⟨49, true, (59589/125000)⟩, ⟨13, true, (57107/125000)⟩, ⟨35, true, (34711/62500)⟩, ⟨29, true, (422707/1000000)⟩, ⟨12, true, (19709/62500)⟩, ⟨25, true, (485059/1000000)⟩, ⟨789, true, (225513/1000000)⟩, ⟨136, true, (181687/1000000)⟩, ⟨57, true, (212349/1000000)⟩, ⟨47, true, (31761/200000)⟩, ⟨278, true, (21123/200000)⟩, ⟨269, true, (200363/1000000)⟩, ⟨569, true, (72259/250000)⟩, ⟨178, true, (108633/500000)⟩, ⟨179, true, (1351/6250)⟩, ⟨358, true, (4397/31250)⟩, ⟨68, true, (117633/1000000)⟩, ⟨46, true, (5233/50000)⟩, ⟨247, true, (109381/1000000)⟩, ⟨357, true, (151941/1000000)⟩, ⟨37, true, (95543/500000)⟩, ⟨36, true, (182169/1000000)⟩, ⟨256, true, (426879/1000000)⟩, ⟨39, true, (714097/1000000)⟩, ⟨267, true, (70591/500000)⟩, ⟨79, false, (130223/250000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31, 35, 36, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 52, 59, 60, 61, 62, 63, 64, 69, 71, 75, 76, 78, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [68, 12, 94, 47, 100, 19, 9], ⟨567, true, (99383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 1,9, true⟩, [68, 11, 96, 49, 98, 18], ⟨169, true, (46723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [69, 84, 24, 49, 101, 44, 17], ⟨578, true, (2298/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [68, 42, 98, 103, 35, 33], ⟨26, true, (131787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 43, 99, 104, 33, 54], ⟨36, true, (92149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [70, 44, 100, 105, 75, 25], ⟨356, false, (356689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [71, 45, 101, 106, 100, 3, 39], ⟨678, true, (120087/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [72, 46, 102, 107, 71, 22], ⟨689, false, (23817/40000)⟩⟩]
def state52 : List Endpoint := [⟨689, false, (23817/40000)⟩, ⟨678, true, (120087/1000000)⟩, ⟨356, false, (356689/500000)⟩, ⟨36, true, (92149/500000)⟩, ⟨26, true, (131787/1000000)⟩, ⟨578, true, (2298/15625)⟩, ⟨169, true, (46723/500000)⟩, ⟨567, true, (99383/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [60, 16, 103, 104, 110, 101, 99], ⟨236, true, (1972/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [72, 9, 25, 98, 81, 74, 106], ⟨79, false, (104047/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [73, 10, 26, 99, 31, 66], ⟨179, false, (71637/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [15, 10, 62, 100, 87, 112, 55], ⟨47, false, (349541/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,5, false⟩, [16, 11, 63, 101, 87, 112], ⟨57, false, (403969/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [73, 13, 96, 59, 4, 62, 101], ⟨267, true, (17897/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [32, 55, 96, 97, 116, 45, 44], ⟨27, true, (183609/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [33, 56, 97, 98, 43, 65], ⟨37, true, (192191/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (192191/1000000)⟩, ⟨27, true, (183609/1000000)⟩, ⟨267, true, (17897/125000)⟩, ⟨57, false, (403969/1000000)⟩, ⟨47, false, (349541/1000000)⟩, ⟨179, false, (71637/200000)⟩, ⟨79, false, (104047/200000)⟩, ⟨236, true, (1972/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [34, 57, 98, 99, 58, 94, 31], ⟨578, true, (150091/1000000)⟩⟩, ⟨.polynomial 127, [46, 85], ⟨58, true, (276511/1000000)⟩⟩, ⟨.polynomial 57, [114, 29], ⟨39, true, (35721/50000)⟩⟩, ⟨.polynomial 58, [4, 54, 108], ⟨25, true, (244479/500000)⟩⟩, ⟨.polynomial 59, [16, 115, 58], ⟨29, true, (8503/20000)⟩⟩, ⟨.polynomial 104, [5, 57, 34], ⟨34, true, (516913/1000000)⟩⟩, ⟨.polynomial 121, [6, 57, 68], ⟨35, true, (556481/1000000)⟩⟩, ⟨.polynomial 122, [18, 121, 57], ⟨13, true, (91797/200000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (91797/200000)⟩, ⟨35, true, (556481/1000000)⟩, ⟨34, true, (516913/1000000)⟩, ⟨29, true, (8503/20000)⟩, ⟨25, true, (244479/500000)⟩, ⟨39, true, (35721/50000)⟩, ⟨58, true, (276511/1000000)⟩, ⟨578, true, (150091/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [8, 118, 36], ⟨38, true, (218211/500000)⟩⟩, ⟨.polynomial 66, [121, 120, 33], ⟨79, true, (189177/500000)⟩⟩, ⟨.polynomial 105, [69, 121, 33], ⟨89, true, (126313/250000)⟩⟩, ⟨.polynomial 106, [72, 43, 29], ⟨124, true, (57403/100000)⟩⟩, ⟨.polynomial 67, [73, 14, 29], ⟨246, true, (84327/200000)⟩⟩, ⟨.polynomial 1, [118, 45, 29], ⟨125, true, (126203/200000)⟩⟩, ⟨.polynomial 68, [119, 16, 29], ⟨256, true, (217471/500000)⟩⟩, ⟨.polynomial 69, [120, 118, 36], ⟨259, true, (215931/500000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (215931/500000)⟩, ⟨256, true, (217471/500000)⟩, ⟨125, true, (126203/200000)⟩, ⟨246, true, (84327/200000)⟩, ⟨124, true, (57403/100000)⟩, ⟨89, true, (126313/250000)⟩, ⟨79, true, (189177/500000)⟩, ⟨38, true, (218211/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨259, true, (215931/500000)⟩, ⟨256, true, (217471/500000)⟩, ⟨125, true, (126203/200000)⟩, ⟨246, true, (84327/200000)⟩, ⟨124, true, (57403/100000)⟩, ⟨89, true, (126313/250000)⟩, ⟨79, true, (189177/500000)⟩, ⟨38, true, (218211/500000)⟩, ⟨13, true, (91797/200000)⟩, ⟨35, true, (556481/1000000)⟩, ⟨34, true, (516913/1000000)⟩, ⟨29, true, (8503/20000)⟩, ⟨25, true, (244479/500000)⟩, ⟨39, true, (35721/50000)⟩, ⟨58, true, (276511/1000000)⟩, ⟨578, true, (150091/1000000)⟩, ⟨27, true, (183609/1000000)⟩, ⟨267, true, (17897/125000)⟩, ⟨57, false, (403969/1000000)⟩, ⟨47, false, (349541/1000000)⟩, ⟨179, false, (71637/200000)⟩, ⟨79, false, (104047/200000)⟩, ⟨236, true, (1972/15625)⟩, ⟨689, false, (23817/40000)⟩, ⟨678, true, (120087/1000000)⟩, ⟨356, false, (356689/500000)⟩, ⟨169, true, (46723/500000)⟩, ⟨567, true, (99383/500000)⟩, ⟨157, true, (72329/200000)⟩, ⟨467, true, (84539/500000)⟩, ⟨147, true, (288279/1000000)⟩, ⟨478, true, (104163/1000000)⟩, ⟨579, true, (122931/500000)⟩, ⟨457, true, (8169/62500)⟩, ⟨568, true, (55919/250000)⟩, ⟨369, true, (412353/1000000)⟩, ⟨367, true, (11457/100000)⟩, ⟨378, true, (151231/1000000)⟩, ⟨347, true, (165917/1000000)⟩, ⟨345, false, (49973/125000)⟩, ⟨589, true, (120567/1000000)⟩, ⟨127, true, (17637/100000)⟩, ⟨139, true, (5027/12500)⟩, ⟨139, false, (283307/500000)⟩, ⟨18, true, (10853/25000)⟩, ⟨17, true, (150329/500000)⟩, ⟨59, true, (118759/250000)⟩, ⟨15, true, (438877/1000000)⟩, ⟨49, true, (59589/125000)⟩, ⟨57, true, (212349/1000000)⟩, ⟨278, true, (21123/200000)⟩, ⟨178, true, (108633/500000)⟩, ⟨357, true, (151941/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨49, false, (13063850701/15625000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (33103718529/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 55, 56, 57, 58, 59, 67, 69, 72, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [41, 50, 51], ⟨128, true, (499251/1000000)⟩⟩, ⟨.polynomial 71, [18, 51, 25], ⟨268, true, (184439/500000)⟩⟩, ⟨.polynomial 72, [40, 85, 32], ⟨134, true, (136799/250000)⟩⟩, ⟨.polynomial 73, [41, 39, 32], ⟨346, true, (89913/200000)⟩⟩, ⟨.polynomial 107, [56, 87, 32], ⟨135, true, (303293/500000)⟩⟩, ⟨.polynomial 74, [88, 42, 56], ⟨138, true, (461497/1000000)⟩⟩, ⟨.polynomial 128, [42, 43, 30], ⟨368, true, (12059/31250)⟩⟩, ⟨.polynomial 76, [19, 102, 18, 106, 72], ⟨26, true, (132707/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (132707/1000000)⟩, ⟨368, true, (12059/31250)⟩, ⟨138, true, (461497/1000000)⟩, ⟨135, true, (303293/500000)⟩, ⟨346, true, (89913/200000)⟩, ⟨134, true, (136799/250000)⟩, ⟨268, true, (184439/500000)⟩, ⟨128, true, (499251/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 3, [17, 103, 21, 107, 73], ⟨36, true, (92253/500000)⟩⟩, ⟨.polynomial 108, [110, 94, 19, 101, 77], ⟨234, true, (50843/500000)⟩⟩, ⟨.polynomial 6, [111, 52, 18, 101, 77], ⟨123, true, (12757/62500)⟩⟩, ⟨.polynomial 8, [20, 96, 18, 97, 82], ⟨358, true, (71001/500000)⟩⟩, ⟨.polynomial 9, [20, 94, 25, 95, 55], ⟨37, true, (96297/500000)⟩⟩, ⟨.polynomial 78, [2, 1, 105, 8, 72], ⟨235, true, (123763/1000000)⟩⟩, ⟨.polynomial 109, [24, 94, 114, 99, 53], ⟨48, true, (20837/125000)⟩⟩, ⟨.polynomial 10, [12, 95, 100, 96, 54], ⟨148, true, (31729/200000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (31729/200000)⟩, ⟨48, true, (20837/125000)⟩, ⟨235, true, (123763/1000000)⟩, ⟨37, true, (96297/500000)⟩, ⟨358, true, (71001/500000)⟩, ⟨123, true, (12757/62500)⟩, ⟨234, true, (50843/500000)⟩, ⟨36, true, (92253/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 110, [12, 96, 101, 70, 55], ⟨468, true, (141729/1000000)⟩⟩, ⟨.polynomial 80, [11, 94, 59, 95, 77], ⟨189, true, (1351/8000)⟩⟩, ⟨.polynomial 123, [101, 50, 100, 46, 38], ⟨357, true, (78867/500000)⟩⟩, ⟨.polynomial 111, [30, 61, 116, 110, 86], ⟨129, true, (60733/250000)⟩⟩, ⟨.polynomial 112, [33, 99, 66, 104, 86], ⟨359, true, (114967/500000)⟩⟩, ⟨.polynomial 113, [111, 8, 54, 122, 110, 31, 91], ⟨247, true, (111293/1000000)⟩⟩, ⟨.polynomial 82, [112, 120, 103, 14, 26, 121, 85], ⟨46, true, (53767/500000)⟩⟩, ⟨.polynomial 15, [101, 14, 17, 122, 11, 121, 83], ⟨68, true, (119933/1000000)⟩⟩]
def state58 : List Endpoint := [⟨68, true, (119933/1000000)⟩, ⟨46, true, (53767/500000)⟩, ⟨247, true, (111293/1000000)⟩, ⟨359, true, (114967/500000)⟩, ⟨129, true, (60733/250000)⟩, ⟨357, true, (78867/500000)⟩, ⟨189, true, (1351/8000)⟩, ⟨468, true, (141729/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 124, [110, 118, 104, 11, 109, 73, 43], ⟨358, true, (72737/500000)⟩⟩, ⟨.polynomial 129, [0, 31, 65, 12, 4, 119, 43], ⟨389, true, (30833/125000)⟩⟩, ⟨.polynomial 20, [109, 31, 108, 70, 68, 120, 94], ⟨179, true, (13979/62500)⟩⟩, ⟨.polynomial 83, [63, 32, 109, 3, 62, 121, 95], ⟨679, true, (192519/1000000)⟩⟩, ⟨.polynomial 22, [32, 123, 116, 76, 31, 125, 100], ⟨146, true, (123153/500000)⟩⟩, ⟨.polynomial 23, [31, 124, 117, 75, 30, 126, 101], ⟨156, true, (51557/200000)⟩⟩, ⟨.polynomial 84, [118, 36, 47, 127, 71, 125, 102], ⟨167, true, (29187/250000)⟩⟩, ⟨.polynomial 85, [119, 36, 29, 128, 30, 126, 103], ⟨168, true, (114873/500000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (114873/500000)⟩, ⟨167, true, (29187/250000)⟩, ⟨156, true, (51557/200000)⟩, ⟨146, true, (123153/500000)⟩, ⟨679, true, (192519/1000000)⟩, ⟨179, true, (13979/62500)⟩, ⟨389, true, (30833/125000)⟩, ⟨358, true, (72737/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 115, [16, 18, 26, 122, 117, 34, 93], ⟨258, true, (188229/1000000)⟩⟩, ⟨.polynomial 26, [10, 13, 128, 37, 81, 121, 107], ⟨469, true, (146423/500000)⟩⟩, ⟨.polynomial 88, [133, 14, 129, 36, 80, 122, 108], ⟨569, true, (14833/50000)⟩⟩, ⟨.polynomial 27, [77, 27, 132, 57, 48, 123, 104], ⟨269, true, (4107/20000)⟩⟩, ⟨.polynomial 130, [70, 129, 29, 125, 11, 53, 61], ⟨278, true, (108663/1000000)⟩⟩, ⟨.polynomial 29, [68, 45, 131, 34, 22, 120, 96], ⟨47, true, (165509/1000000)⟩⟩, ⟨.polynomial 125, [53, 46, 132, 33, 52, 121, 97], ⟨57, true, (43773/200000)⟩⟩, ⟨.polynomial 33, [140, 65, 130, 137, 52, 127, 111], ⟨136, true, (22727/125000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (22727/125000)⟩, ⟨57, true, (43773/200000)⟩, ⟨47, true, (165509/1000000)⟩, ⟨278, true, (108663/1000000)⟩, ⟨269, true, (4107/20000)⟩, ⟨569, true, (14833/50000)⟩, ⟨469, true, (146423/500000)⟩, ⟨258, true, (188229/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨136, true, (22727/125000)⟩, ⟨57, true, (43773/200000)⟩, ⟨47, true, (165509/1000000)⟩, ⟨278, true, (108663/1000000)⟩, ⟨269, true, (4107/20000)⟩, ⟨569, true, (14833/50000)⟩, ⟨469, true, (146423/500000)⟩, ⟨258, true, (188229/1000000)⟩, ⟨168, true, (114873/500000)⟩, ⟨167, true, (29187/250000)⟩, ⟨156, true, (51557/200000)⟩, ⟨146, true, (123153/500000)⟩, ⟨679, true, (192519/1000000)⟩, ⟨179, true, (13979/62500)⟩, ⟨389, true, (30833/125000)⟩, ⟨358, true, (72737/500000)⟩, ⟨68, true, (119933/1000000)⟩, ⟨46, true, (53767/500000)⟩, ⟨247, true, (111293/1000000)⟩, ⟨359, true, (114967/500000)⟩, ⟨357, true, (78867/500000)⟩, ⟨189, true, (1351/8000)⟩, ⟨468, true, (141729/1000000)⟩, ⟨148, true, (31729/200000)⟩, ⟨48, true, (20837/125000)⟩, ⟨37, true, (96297/500000)⟩, ⟨234, true, (50843/500000)⟩, ⟨36, true, (92253/500000)⟩, ⟨26, true, (132707/1000000)⟩, ⟨135, true, (303293/500000)⟩, ⟨346, true, (89913/200000)⟩, ⟨134, true, (136799/250000)⟩, ⟨259, true, (215931/500000)⟩, ⟨256, true, (217471/500000)⟩, ⟨38, true, (218211/500000)⟩, ⟨13, true, (91797/200000)⟩, ⟨29, true, (8503/20000)⟩, ⟨39, true, (35721/50000)⟩, ⟨58, true, (276511/1000000)⟩, ⟨578, true, (150091/1000000)⟩, ⟨27, true, (183609/1000000)⟩, ⟨267, true, (17897/125000)⟩, ⟨79, false, (104047/200000)⟩, ⟨689, false, (23817/40000)⟩, ⟨567, true, (99383/500000)⟩, ⟨157, true, (72329/200000)⟩, ⟨369, true, (412353/1000000)⟩, ⟨367, true, (11457/100000)⟩, ⟨378, true, (151231/1000000)⟩, ⟨347, true, (165917/1000000)⟩, ⟨139, true, (5027/12500)⟩, ⟨17, true, (150329/500000)⟩, ⟨59, true, (118759/250000)⟩, ⟨15, true, (438877/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 31, 32, 35, 36, 37, 40, 41, 47, 48, 51, 53, 54, 55, 56, 57, 61, 63, 67, 68, 75, 76, 77, 78, 82, 85, 86, 87, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 34, [99, 13, 89, 51, 36, 82, 67], ⟨127, true, (177917/1000000)⟩⟩, ⟨.polynomial 91, [16, 94, 39, 47, 35, 6, 71], ⟨689, true, (299493/1000000)⟩⟩, ⟨.polynomial 131, [31, 94, 55, 50, 37, 41, 72], ⟨178, true, (4467/20000)⟩⟩, ⟨.polynomial 117, [22, 95, 55, 51, 40, 42, 73], ⟨789, true, (233579/1000000)⟩⟩, ⟨.polynomial 36, [44, 5, 91], ⟨25, true, (247737/500000)⟩⟩, ⟨.polynomial 92, [33, 101, 91], ⟨12, true, (318707/1000000)⟩⟩, ⟨.polynomial 37, [34, 99, 10], ⟨29, true, (431057/1000000)⟩⟩, ⟨.polynomial 37, [35, 78, 100], ⟨269, false, (330231/1000000)⟩⟩]
def state61 : List Endpoint := [⟨269, false, (330231/1000000)⟩, ⟨29, true, (431057/1000000)⟩, ⟨12, true, (318707/1000000)⟩, ⟨25, true, (247737/500000)⟩, ⟨789, true, (233579/1000000)⟩, ⟨178, true, (4467/20000)⟩, ⟨689, true, (299493/1000000)⟩, ⟨127, true, (177917/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 93, [33, 10, 57], ⟨34, true, (26201/50000)⟩⟩, ⟨.polynomial 118, [34, 10, 29], ⟨35, true, (569193/1000000)⟩⟩, ⟨.polynomial 38, [37, 106, 10], ⟨13, true, (229661/500000)⟩⟩, ⟨.polynomial 39, [38, 78, 104], ⟨369, false, (533113/1000000)⟩⟩, ⟨.polynomial 40, [37, 104, 60], ⟨38, true, (17473/40000)⟩⟩, ⟨.polynomial 41, [30, 109, 24], ⟨14, true, (11171/25000)⟩⟩, ⟨.polynomial 42, [31, 107, 20], ⟨49, true, (24669/50000)⟩⟩, ⟨.polynomial 43, [112, 111, 25], ⟨15, true, (88757/200000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (88757/200000)⟩, ⟨49, true, (24669/50000)⟩, ⟨14, true, (11171/25000)⟩, ⟨38, true, (17473/40000)⟩, ⟨369, false, (533113/1000000)⟩, ⟨13, true, (229661/500000)⟩, ⟨35, true, (569193/1000000)⟩, ⟨34, true, (26201/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 44, [113, 109, 21], ⟨59, true, (24133/50000)⟩⟩, ⟨.polynomial 94, [113, 111, 26], ⟨17, true, (75687/250000)⟩⟩, ⟨.polynomial 45, [114, 34, 26], ⟨18, true, (442679/1000000)⟩⟩, ⟨.polynomial 46, [113, 112, 31], ⟨79, true, (378519/1000000)⟩⟩, ⟨.polynomial 95, [36, 113, 18], ⟨89, true, (256213/500000)⟩⟩, ⟨.polynomial 120, [107, 13, 75], ⟨129, false, (225041/500000)⟩⟩, ⟨.polynomial 51, [21, 25, 19], ⟨128, true, (50993/100000)⟩⟩, ⟨.polynomial 96, [26, 108, 19], ⟨289, true, (217621/500000)⟩⟩]
def state63 : List Endpoint := [⟨289, true, (217621/500000)⟩, ⟨128, true, (50993/100000)⟩, ⟨129, false, (225041/500000)⟩, ⟨89, true, (256213/500000)⟩, ⟨79, true, (378519/1000000)⟩, ⟨18, true, (442679/1000000)⟩, ⟨17, true, (75687/250000)⟩, ⟨59, true, (24133/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 98, [44, 106, 69], ⟨135, true, (612379/1000000)⟩⟩, ⟨.polynomial 126, [86, 75, 82], ⟨359, false, (141003/200000)⟩⟩, ⟨.polynomial 52, [46, 73, 70], ⟨356, true, (47107/100000)⟩⟩, ⟨.polynomial 99, [27, 15, 81], ⟨139, false, (141037/250000)⟩⟩, ⟨.polynomial 53, [110, 109, 41], ⟨139, true, (6401/15625)⟩⟩, ⟨.polynomial 102, [34, 72], ⟨589, true, (15499/125000)⟩⟩, ⟨.polynomial 103, [5], ⟨345, false, (387621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [105, 118, 32, 71, 22, 57, 115], ⟨347, true, (16929/100000)⟩⟩]
def state64 : List Endpoint := [⟨347, true, (16929/100000)⟩, ⟨345, false, (387621/1000000)⟩, ⟨589, true, (15499/125000)⟩, ⟨139, true, (6401/15625)⟩, ⟨139, false, (141037/250000)⟩, ⟨356, true, (47107/100000)⟩, ⟨359, false, (141003/200000)⟩, ⟨135, true, (612379/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [106, 119, 33, 72, 19, 122, 47], ⟨378, true, (19163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [106, 119, 129, 61, 58, 124, 115], ⟨367, true, (57451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [107, 120, 130, 62, 71, 123, 5], ⟨369, true, (207879/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [108, 121, 131, 63, 73, 42, 112], ⟨568, true, (228171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [109, 122, 132, 64, 16, 121, 49], ⟨679, true, (196793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [110, 123, 133, 65, 16, 13, 58], ⟨689, true, (75751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [110, 41, 130, 78, 136, 126, 117], ⟨457, true, (2052/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [111, 42, 131, 79, 22, 71, 9], ⟨579, true, (253687/1000000)⟩⟩]
def state65 : List Endpoint := [⟨579, true, (253687/1000000)⟩, ⟨457, true, (2052/15625)⟩, ⟨689, true, (75751/250000)⟩, ⟨679, true, (196793/1000000)⟩, ⟨568, true, (228171/1000000)⟩, ⟨369, true, (207879/500000)⟩, ⟨367, true, (57451/500000)⟩, ⟨378, true, (19163/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨579, true, (253687/1000000)⟩, ⟨457, true, (2052/15625)⟩, ⟨689, true, (75751/250000)⟩, ⟨679, true, (196793/1000000)⟩, ⟨568, true, (228171/1000000)⟩, ⟨369, true, (207879/500000)⟩, ⟨367, true, (57451/500000)⟩, ⟨378, true, (19163/125000)⟩, ⟨347, true, (16929/100000)⟩, ⟨345, false, (387621/1000000)⟩, ⟨589, true, (15499/125000)⟩, ⟨139, true, (6401/15625)⟩, ⟨139, false, (141037/250000)⟩, ⟨356, true, (47107/100000)⟩, ⟨359, false, (141003/200000)⟩, ⟨135, true, (612379/1000000)⟩, ⟨128, true, (50993/100000)⟩, ⟨129, false, (225041/500000)⟩, ⟨79, true, (378519/1000000)⟩, ⟨18, true, (442679/1000000)⟩, ⟨17, true, (75687/250000)⟩, ⟨59, true, (24133/50000)⟩, ⟨15, true, (88757/200000)⟩, ⟨49, true, (24669/50000)⟩, ⟨14, true, (11171/25000)⟩, ⟨13, true, (229661/500000)⟩, ⟨35, true, (569193/1000000)⟩, ⟨29, true, (431057/1000000)⟩, ⟨12, true, (318707/1000000)⟩, ⟨25, true, (247737/500000)⟩, ⟨789, true, (233579/1000000)⟩, ⟨178, true, (4467/20000)⟩, ⟨127, true, (177917/1000000)⟩, ⟨136, true, (22727/125000)⟩, ⟨57, true, (43773/200000)⟩, ⟨47, true, (165509/1000000)⟩, ⟨278, true, (108663/1000000)⟩, ⟨269, true, (4107/20000)⟩, ⟨569, true, (14833/50000)⟩, ⟨179, true, (13979/62500)⟩, ⟨389, true, (30833/125000)⟩, ⟨358, true, (72737/500000)⟩, ⟨68, true, (119933/1000000)⟩, ⟨46, true, (53767/500000)⟩, ⟨247, true, (111293/1000000)⟩, ⟨357, true, (78867/500000)⟩, ⟨468, true, (141729/1000000)⟩, ⟨148, true, (31729/200000)⟩, ⟨48, true, (20837/125000)⟩, ⟨37, true, (96297/500000)⟩, ⟨36, true, (92253/500000)⟩, ⟨26, true, (132707/1000000)⟩, ⟨346, true, (89913/200000)⟩, ⟨134, true, (136799/250000)⟩, ⟨256, true, (217471/500000)⟩, ⟨39, true, (35721/50000)⟩, ⟨58, true, (276511/1000000)⟩, ⟨267, true, (17897/125000)⟩, ⟨79, false, (104047/200000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 67, 68, 70, 71, 73, 77, 78, 81, 82, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [76, 37, 98, 51, 79, 68], ⟨256, false, (59477/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 46, 35, 50, 49, 89, 85], ⟨478, true, (21309/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [75, 9, 99, 51, 26, 55, 49], ⟨147, true, (30263/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [76, 10, 100, 52, 46, 55, 49], ⟨467, true, (44091/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [77, 11, 101, 53, 26, 19, 86], ⟨157, true, (36571/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [78, 12, 102, 54, 107, 18, 9], ⟨567, true, (202703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 1,9, true⟩, [78, 11, 104, 56, 106, 17], ⟨169, true, (47349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [79, 93, 25, 56, 63, 48, 17], ⟨578, true, (151521/1000000)⟩⟩]
def state66 : List Endpoint := [⟨578, true, (151521/1000000)⟩, ⟨169, true, (47349/500000)⟩, ⟨567, true, (202703/1000000)⟩, ⟨157, true, (36571/100000)⟩, ⟨467, true, (44091/250000)⟩, ⟨147, true, (30263/100000)⟩, ⟨478, true, (21309/200000)⟩, ⟨256, false, (59477/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [79, 46, 106, 110, 37, 35], ⟨26, true, (134511/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [80, 47, 107, 111, 35, 64], ⟨36, true, (186351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [81, 48, 108, 112, 85, 24], ⟨356, false, (711353/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [82, 49, 109, 113, 108, 3, 41], ⟨678, true, (7619/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [83, 50, 110, 114, 82, 22], ⟨689, false, (37183/62500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [71, 16, 111, 112, 117, 109, 107], ⟨236, true, (101/800)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [83, 9, 46, 106, 90, 85, 114], ⟨79, false, (64977/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [84, 10, 47, 107, 32, 77], ⟨179, false, (177773/500000)⟩⟩]
def state67 : List Endpoint := [⟨179, false, (177773/500000)⟩, ⟨79, false, (64977/125000)⟩, ⟨236, true, (101/800)⟩, ⟨689, false, (37183/62500)⟩, ⟨678, true, (7619/62500)⟩, ⟨356, false, (711353/1000000)⟩, ⟨36, true, (186351/1000000)⟩, ⟨26, true, (134511/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [15, 10, 73, 108, 96, 119, 59], ⟨47, false, (1081/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [83, 12, 104, 62, 3, 71, 108], ⟨267, true, (5769/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [30, 57, 104, 105, 122, 46, 45], ⟨27, true, (11621/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [31, 58, 105, 106, 44, 74], ⟨37, true, (193491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [32, 59, 106, 107, 61, 102, 30], ⟨578, true, (76941/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 8,9, true⟩, [85, 9, 28, 27, 84, 8], ⟨789, false, (256989/500000)⟩⟩, ⟨.polynomial 127, [48, 95], ⟨58, true, (283391/1000000)⟩⟩, ⟨.polynomial 57, [122, 29], ⟨39, true, (11168/15625)⟩⟩]
def state68 : List Endpoint := [⟨39, true, (11168/15625)⟩, ⟨58, true, (283391/1000000)⟩, ⟨789, false, (256989/500000)⟩, ⟨578, true, (76941/500000)⟩, ⟨37, true, (193491/1000000)⟩, ⟨27, true, (11621/62500)⟩, ⟨267, true, (5769/40000)⟩, ⟨47, false, (1081/3125)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 58, [5, 58, 116], ⟨25, true, (497801/1000000)⟩⟩, ⟨.polynomial 59, [16, 123, 62], ⟨29, true, (432861/1000000)⟩⟩, ⟨.polynomial 104, [6, 61, 34], ⟨34, true, (52829/100000)⟩⟩, ⟨.polynomial 121, [7, 61, 72], ⟨35, true, (57009/100000)⟩⟩, ⟨.polynomial 122, [18, 129, 61], ⟨13, true, (461167/1000000)⟩⟩, ⟨.polynomial 60, [9, 126, 36], ⟨38, true, (87959/200000)⟩⟩, ⟨.polynomial 66, [129, 128, 33], ⟨79, true, (382793/1000000)⟩⟩, ⟨.polynomial 105, [73, 129, 33], ⟨89, true, (515937/1000000)⟩⟩]
def state69 : List Endpoint := [⟨89, true, (515937/1000000)⟩, ⟨79, true, (382793/1000000)⟩, ⟨38, true, (87959/200000)⟩, ⟨13, true, (461167/1000000)⟩, ⟨35, true, (57009/100000)⟩, ⟨34, true, (52829/100000)⟩, ⟨29, true, (432861/1000000)⟩, ⟨25, true, (497801/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨89, true, (515937/1000000)⟩, ⟨79, true, (382793/1000000)⟩, ⟨38, true, (87959/200000)⟩, ⟨13, true, (461167/1000000)⟩, ⟨35, true, (57009/100000)⟩, ⟨34, true, (52829/100000)⟩, ⟨29, true, (432861/1000000)⟩, ⟨25, true, (497801/1000000)⟩, ⟨39, true, (11168/15625)⟩, ⟨58, true, (283391/1000000)⟩, ⟨789, false, (256989/500000)⟩, ⟨578, true, (76941/500000)⟩, ⟨27, true, (11621/62500)⟩, ⟨267, true, (5769/40000)⟩, ⟨47, false, (1081/3125)⟩, ⟨179, false, (177773/500000)⟩, ⟨79, false, (64977/125000)⟩, ⟨236, true, (101/800)⟩, ⟨678, true, (7619/62500)⟩, ⟨356, false, (711353/1000000)⟩, ⟨169, true, (47349/500000)⟩, ⟨567, true, (202703/1000000)⟩, ⟨157, true, (36571/100000)⟩, ⟨467, true, (44091/250000)⟩, ⟨147, true, (30263/100000)⟩, ⟨478, true, (21309/200000)⟩, ⟨579, true, (253687/1000000)⟩, ⟨457, true, (2052/15625)⟩, ⟨568, true, (228171/1000000)⟩, ⟨369, true, (207879/500000)⟩, ⟨367, true, (57451/500000)⟩, ⟨378, true, (19163/125000)⟩, ⟨347, true, (16929/100000)⟩, ⟨345, false, (387621/1000000)⟩, ⟨589, true, (15499/125000)⟩, ⟨139, true, (6401/15625)⟩, ⟨139, false, (141037/250000)⟩, ⟨128, true, (50993/100000)⟩, ⟨18, true, (442679/1000000)⟩, ⟨17, true, (75687/250000)⟩, ⟨59, true, (24133/50000)⟩, ⟨15, true, (88757/200000)⟩, ⟨49, true, (24669/50000)⟩, ⟨178, true, (4467/20000)⟩, ⟨127, true, (177917/1000000)⟩, ⟨57, true, (43773/200000)⟩, ⟨278, true, (108663/1000000)⟩, ⟨389, true, (30833/125000)⟩, ⟨358, true, (72737/500000)⟩, ⟨247, true, (111293/1000000)⟩, ⟨357, true, (78867/500000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 48, 51, 52, 53, 54, 55, 63, 64, 66, 68, 72, 73, 76, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 106, [49, 44, 24], ⟨124, true, (3699/6250)⟩⟩, ⟨.polynomial 67, [50, 14, 24], ⟨246, true, (215941/500000)⟩⟩, ⟨.polynomial 1, [86, 46, 24], ⟨125, true, (636627/1000000)⟩⟩, ⟨.polynomial 68, [87, 16, 24], ⟨256, true, (54991/125000)⟩⟩, ⟨.polynomial 69, [88, 86, 30], ⟨259, true, (439687/1000000)⟩⟩, ⟨.polynomial 71, [18, 51, 23], ⟨268, true, (46849/125000)⟩⟩, ⟨.polynomial 72, [38, 85, 30], ⟨134, true, (14123/25000)⟩⟩, ⟨.polynomial 73, [39, 37, 30], ⟨346, true, (115139/250000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (115139/250000)⟩, ⟨134, true, (14123/25000)⟩, ⟨268, true, (46849/125000)⟩, ⟨259, true, (439687/1000000)⟩, ⟨256, true, (54991/125000)⟩, ⟨125, true, (636627/1000000)⟩, ⟨246, true, (215941/500000)⟩, ⟨124, true, (3699/6250)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 107, [58, 87, 30], ⟨135, true, (154111/250000)⟩⟩, ⟨.polynomial 74, [88, 40, 52], ⟨138, true, (234827/500000)⟩⟩, ⟨.polynomial 128, [40, 41, 28], ⟨368, true, (39011/100000)⟩⟩, ⟨.polynomial 76, [18, 101, 17, 105, 74], ⟨26, true, (135111/1000000)⟩⟩, ⟨.polynomial 3, [16, 102, 20, 106, 75], ⟨36, true, (18653/100000)⟩⟩, ⟨.polynomial 6, [109, 48, 16, 99, 77], ⟨123, true, (51431/250000)⟩⟩, ⟨.polynomial 9, [17, 92, 22, 93, 50], ⟨37, true, (3877/20000)⟩⟩, ⟨.polynomial 132, [1, 95, 102, 8, 72], ⟨234, true, (103869/1000000)⟩⟩]
def state71 : List Endpoint := [⟨234, true, (103869/1000000)⟩, ⟨37, true, (3877/20000)⟩, ⟨123, true, (51431/250000)⟩, ⟨36, true, (18653/100000)⟩, ⟨26, true, (135111/1000000)⟩, ⟨368, true, (39011/100000)⟩, ⟨138, true, (234827/500000)⟩, ⟨135, true, (154111/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 78, [2, 64, 103, 7, 73], ⟨235, true, (126459/1000000)⟩⟩, ⟨.polynomial 109, [22, 93, 112, 97, 50], ⟨48, true, (174657/1000000)⟩⟩, ⟨.polynomial 10, [11, 94, 98, 95, 51], ⟨148, true, (1343/8000)⟩⟩, ⟨.polynomial 110, [11, 95, 99, 71, 52], ⟨468, true, (74407/500000)⟩⟩, ⟨.polynomial 80, [10, 93, 55, 94, 78], ⟨189, true, (171977/1000000)⟩⟩, ⟨.polynomial 123, [100, 47, 99, 43, 36], ⟨357, true, (32403/200000)⟩⟩, ⟨.polynomial 111, [28, 57, 114, 108, 86], ⟨129, true, (62691/250000)⟩⟩, ⟨.polynomial 133, [31, 57, 63, 70, 85], ⟨359, true, (240449/1000000)⟩⟩]
def state72 : List Endpoint := [⟨359, true, (240449/1000000)⟩, ⟨129, true, (62691/250000)⟩, ⟨357, true, (32403/200000)⟩, ⟨189, true, (171977/1000000)⟩, ⟨468, true, (74407/500000)⟩, ⟨148, true, (1343/8000)⟩, ⟨48, true, (174657/1000000)⟩, ⟨235, true, (126459/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [109, 117, 101, 12, 23, 118, 85], ⟨46, true, (21989/200000)⟩⟩, ⟨.polynomial 15, [99, 12, 15, 119, 73, 118, 83], ⟨68, true, (1903/15625)⟩⟩, ⟨.polynomial 124, [107, 115, 102, 11, 106, 71, 40], ⟨358, true, (149087/1000000)⟩⟩, ⟨.polynomial 20, [106, 27, 105, 65, 62, 116, 92], ⟨179, true, (57031/250000)⟩⟩, ⟨.polynomial 22, [27, 118, 111, 70, 26, 120, 96], ⟨146, true, (63447/250000)⟩⟩, ⟨.polynomial 23, [26, 119, 112, 69, 25, 121, 97], ⟨156, true, (260833/1000000)⟩⟩, ⟨.polynomial 84, [113, 31, 43, 122, 74, 120, 98], ⟨167, true, (4717/40000)⟩⟩, ⟨.polynomial 85, [114, 31, 25, 123, 68, 121, 99], ⟨168, true, (234309/1000000)⟩⟩]
def state73 : List Endpoint := [⟨168, true, (234309/1000000)⟩, ⟨167, true, (4717/40000)⟩, ⟨156, true, (260833/1000000)⟩, ⟨146, true, (63447/250000)⟩, ⟨179, true, (57031/250000)⟩, ⟨358, true, (149087/1000000)⟩, ⟨68, true, (1903/15625)⟩, ⟨46, true, (21989/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 115, [13, 15, 22, 117, 112, 29, 91], ⟨258, true, (192403/1000000)⟩⟩, ⟨.polynomial 26, [8, 10, 123, 32, 75, 116, 103], ⟨469, true, (6077/20000)⟩⟩, ⟨.polynomial 88, [128, 11, 124, 31, 74, 117, 104], ⟨569, true, (150647/500000)⟩⟩, ⟨.polynomial 27, [70, 23, 127, 52, 43, 118, 101], ⟨269, true, (13031/62500)⟩⟩, ⟨.polynomial 130, [64, 124, 25, 120, 9, 49, 55], ⟨278, true, (111059/1000000)⟩⟩, ⟨.polynomial 29, [62, 40, 126, 30, 19, 116, 94], ⟨47, true, (42723/250000)⟩⟩, ⟨.polynomial 125, [49, 41, 127, 29, 47, 117, 95], ⟨57, true, (22413/100000)⟩⟩, ⟨.polynomial 90, [124, 69, 66, 56, 123, 31, 58], ⟨247, true, (113109/1000000)⟩⟩]
def state74 : List Endpoint := [⟨247, true, (113109/1000000)⟩, ⟨57, true, (22413/100000)⟩, ⟨47, true, (42723/250000)⟩, ⟨278, true, (111059/1000000)⟩, ⟨269, true, (13031/62500)⟩, ⟨569, true, (150647/500000)⟩, ⟨469, true, (6077/20000)⟩, ⟨258, true, (192403/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨247, true, (113109/1000000)⟩, ⟨57, true, (22413/100000)⟩, ⟨47, true, (42723/250000)⟩, ⟨278, true, (111059/1000000)⟩, ⟨269, true, (13031/62500)⟩, ⟨569, true, (150647/500000)⟩, ⟨469, true, (6077/20000)⟩, ⟨258, true, (192403/1000000)⟩, ⟨168, true, (234309/1000000)⟩, ⟨167, true, (4717/40000)⟩, ⟨156, true, (260833/1000000)⟩, ⟨146, true, (63447/250000)⟩, ⟨179, true, (57031/250000)⟩, ⟨358, true, (149087/1000000)⟩, ⟨68, true, (1903/15625)⟩, ⟨46, true, (21989/200000)⟩, ⟨359, true, (240449/1000000)⟩, ⟨357, true, (32403/200000)⟩, ⟨189, true, (171977/1000000)⟩, ⟨468, true, (74407/500000)⟩, ⟨148, true, (1343/8000)⟩, ⟨48, true, (174657/1000000)⟩, ⟨234, true, (103869/1000000)⟩, ⟨37, true, (3877/20000)⟩, ⟨36, true, (18653/100000)⟩, ⟨26, true, (135111/1000000)⟩, ⟨135, true, (154111/250000)⟩, ⟨346, true, (115139/250000)⟩, ⟨134, true, (14123/25000)⟩, ⟨259, true, (439687/1000000)⟩, ⟨256, true, (54991/125000)⟩, ⟨79, true, (382793/1000000)⟩, ⟨38, true, (87959/200000)⟩, ⟨13, true, (461167/1000000)⟩, ⟨29, true, (432861/1000000)⟩, ⟨39, true, (11168/15625)⟩, ⟨58, true, (283391/1000000)⟩, ⟨789, false, (256989/500000)⟩, ⟨578, true, (76941/500000)⟩, ⟨27, true, (11621/62500)⟩, ⟨267, true, (5769/40000)⟩, ⟨79, false, (64977/125000)⟩, ⟨169, true, (47349/500000)⟩, ⟨567, true, (202703/1000000)⟩, ⟨157, true, (36571/100000)⟩, ⟨579, true, (253687/1000000)⟩, ⟨369, true, (207879/500000)⟩, ⟨367, true, (57451/500000)⟩, ⟨378, true, (19163/125000)⟩, ⟨347, true, (16929/100000)⟩, ⟨139, true, (6401/15625)⟩, ⟨17, true, (75687/250000)⟩, ⟨59, true, (24133/50000)⟩, ⟨15, true, (88757/200000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 31, 32, 33, 35, 36, 41, 42, 43, 46, 48, 49, 50, 51, 52, 53, 56, 60, 61, 62, 66, 69, 70, 71, 72, 75, 79, 80, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 33, [98, 42, 88, 95, 35, 85, 71], ⟨136, true, (182081/1000000)⟩⟩, ⟨.polynomial 34, [99, 13, 89, 52, 35, 82, 68], ⟨127, true, (180033/1000000)⟩⟩, ⟨.polynomial 91, [15, 94, 38, 48, 34, 7, 72], ⟨689, true, (19241/62500)⟩⟩, ⟨.polynomial 131, [29, 94, 56, 51, 36, 41, 73], ⟨178, true, (114387/500000)⟩⟩, ⟨.polynomial 117, [20, 95, 56, 52, 39, 42, 74], ⟨789, true, (240443/1000000)⟩⟩, ⟨.polynomial 36, [44, 6, 91], ⟨25, true, (251533/500000)⟩⟩, ⟨.polynomial 92, [31, 101, 91], ⟨12, true, (321111/1000000)⟩⟩, ⟨.polynomial 37, [32, 99, 11], ⟨29, true, (436607/1000000)⟩⟩]
def state75 : List Endpoint := [⟨29, true, (436607/1000000)⟩, ⟨12, true, (321111/1000000)⟩, ⟨25, true, (251533/500000)⟩, ⟨789, true, (240443/1000000)⟩, ⟨178, true, (114387/500000)⟩, ⟨689, true, (19241/62500)⟩, ⟨127, true, (180033/1000000)⟩, ⟨136, true, (182081/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 37, [33, 79, 100], ⟨269, false, (327827/1000000)⟩⟩, ⟨.polynomial 93, [32, 11, 58], ⟨34, true, (33377/62500)⟩⟩, ⟨.polynomial 118, [33, 11, 27], ⟨35, true, (115999/200000)⟩⟩, ⟨.polynomial 134, [0, 78, 63], ⟨359, true, (63009/250000)⟩⟩, ⟨.polynomial 38, [36, 107, 11], ⟨13, true, (461611/1000000)⟩⟩, ⟨.polynomial 39, [37, 80, 105], ⟨369, false, (531089/1000000)⟩⟩, ⟨.polynomial 40, [37, 105, 62], ⟨38, true, (220077/500000)⟩⟩, ⟨.polynomial 41, [30, 110, 26], ⟨14, true, (456733/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (456733/1000000)⟩, ⟨38, true, (220077/500000)⟩, ⟨369, false, (531089/1000000)⟩, ⟨13, true, (461611/1000000)⟩, ⟨359, true, (63009/250000)⟩, ⟨35, true, (115999/200000)⟩, ⟨34, true, (33377/62500)⟩, ⟨269, false, (327827/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 42, [31, 108, 22], ⟨49, true, (101359/200000)⟩⟩, ⟨.polynomial 43, [113, 112, 27], ⟨15, true, (446833/1000000)⟩⟩, ⟨.polynomial 44, [114, 110, 23], ⟨59, true, (243647/500000)⟩⟩, ⟨.polynomial 94, [114, 112, 28], ⟨17, true, (12157/40000)⟩⟩, ⟨.polynomial 45, [115, 34, 28], ⟨18, true, (449101/1000000)⟩⟩, ⟨.polynomial 95, [35, 113, 18], ⟨89, true, (65331/125000)⟩⟩, ⟨.polynomial 120, [107, 13, 76], ⟨129, false, (223839/500000)⟩⟩, ⟨.polynomial 51, [21, 26, 19], ⟨128, true, (259933/500000)⟩⟩]
def state77 : List Endpoint := [⟨128, true, (259933/500000)⟩, ⟨129, false, (223839/500000)⟩, ⟨89, true, (65331/125000)⟩, ⟨18, true, (449101/1000000)⟩, ⟨17, true, (12157/40000)⟩, ⟨59, true, (243647/500000)⟩, ⟨15, true, (446833/1000000)⟩, ⟨49, true, (101359/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 96, [27, 108, 19], ⟨289, true, (222251/500000)⟩⟩, ⟨.polynomial 98, [42, 106, 69], ⟨135, true, (24829/40000)⟩⟩, ⟨.polynomial 126, [87, 76, 83], ⟨359, false, (697511/1000000)⟩⟩, ⟨.polynomial 52, [44, 74, 70], ⟨356, true, (23981/50000)⟩⟩, ⟨.polynomial 99, [27, 14, 82], ⟨139, false, (561859/1000000)⟩⟩, ⟨.polynomial 53, [110, 109, 41], ⟨139, true, (103531/250000)⟩⟩, ⟨.polynomial 135, [75, 67], ⟨589, true, (31557/250000)⟩⟩, ⟨.polynomial 103, [5], ⟨345, false, (15171/40000)⟩⟩]
def state78 : List Endpoint := [⟨345, false, (15171/40000)⟩, ⟨589, true, (31557/250000)⟩, ⟨139, true, (103531/250000)⟩, ⟨139, false, (561859/1000000)⟩, ⟨356, true, (23981/50000)⟩, ⟨359, false, (697511/1000000)⟩, ⟨135, true, (24829/40000)⟩, ⟨289, true, (222251/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [106, 118, 33, 71, 22, 54, 115], ⟨347, true, (6883/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [107, 119, 34, 72, 18, 122, 46], ⟨378, true, (19363/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [107, 119, 129, 59, 57, 124, 115], ⟨367, true, (57589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [108, 120, 130, 60, 70, 123, 5], ⟨369, true, (417999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [109, 121, 131, 61, 72, 43, 112], ⟨568, true, (115989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [110, 122, 132, 62, 68, 121, 49], ⟨679, true, (1999/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [111, 123, 133, 63, 16, 13, 56], ⟨689, true, (154513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [111, 42, 130, 78, 136, 126, 117], ⟨457, true, (65909/500000)⟩⟩]
def state79 : List Endpoint := [⟨457, true, (65909/500000)⟩, ⟨689, true, (154513/500000)⟩, ⟨679, true, (1999/10000)⟩, ⟨568, true, (115989/500000)⟩, ⟨369, true, (417999/1000000)⟩, ⟨367, true, (57589/500000)⟩, ⟨378, true, (19363/125000)⟩, ⟨347, true, (6883/40000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨457, true, (65909/500000)⟩, ⟨689, true, (154513/500000)⟩, ⟨679, true, (1999/10000)⟩, ⟨568, true, (115989/500000)⟩, ⟨369, true, (417999/1000000)⟩, ⟨367, true, (57589/500000)⟩, ⟨378, true, (19363/125000)⟩, ⟨347, true, (6883/40000)⟩, ⟨345, false, (15171/40000)⟩, ⟨589, true, (31557/250000)⟩, ⟨139, true, (103531/250000)⟩, ⟨139, false, (561859/1000000)⟩, ⟨356, true, (23981/50000)⟩, ⟨359, false, (697511/1000000)⟩, ⟨135, true, (24829/40000)⟩, ⟨128, true, (259933/500000)⟩, ⟨129, false, (223839/500000)⟩, ⟨18, true, (449101/1000000)⟩, ⟨17, true, (12157/40000)⟩, ⟨59, true, (243647/500000)⟩, ⟨15, true, (446833/1000000)⟩, ⟨49, true, (101359/200000)⟩, ⟨14, true, (456733/1000000)⟩, ⟨13, true, (461611/1000000)⟩, ⟨359, true, (63009/250000)⟩, ⟨35, true, (115999/200000)⟩, ⟨29, true, (436607/1000000)⟩, ⟨12, true, (321111/1000000)⟩, ⟨25, true, (251533/500000)⟩, ⟨789, true, (240443/1000000)⟩, ⟨178, true, (114387/500000)⟩, ⟨127, true, (180033/1000000)⟩, ⟨136, true, (182081/1000000)⟩, ⟨247, true, (113109/1000000)⟩, ⟨57, true, (22413/100000)⟩, ⟨47, true, (42723/250000)⟩, ⟨278, true, (111059/1000000)⟩, ⟨269, true, (13031/62500)⟩, ⟨569, true, (150647/500000)⟩, ⟨179, true, (57031/250000)⟩, ⟨358, true, (149087/1000000)⟩, ⟨68, true, (1903/15625)⟩, ⟨46, true, (21989/200000)⟩, ⟨357, true, (32403/200000)⟩, ⟨468, true, (74407/500000)⟩, ⟨148, true, (1343/8000)⟩, ⟨48, true, (174657/1000000)⟩, ⟨37, true, (3877/20000)⟩, ⟨36, true, (18653/100000)⟩, ⟨26, true, (135111/1000000)⟩, ⟨346, true, (115139/250000)⟩, ⟨134, true, (14123/25000)⟩, ⟨259, true, (439687/1000000)⟩, ⟨256, true, (54991/125000)⟩, ⟨79, true, (382793/1000000)⟩, ⟨39, true, (11168/15625)⟩, ⟨58, true, (283391/1000000)⟩, ⟨27, true, (11621/62500)⟩, ⟨267, true, (5769/40000)⟩, ⟨79, false, (64977/125000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 52, 53, 54, 55, 57, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 75, 76, 79, 80, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [78, 36, 97, 57, 19, 52, 9], ⟨579, true, (6477/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [78, 38, 99, 50, 81, 70], ⟨256, false, (148631/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [78, 45, 36, 49, 48, 90, 86], ⟨478, true, (1694/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [77, 9, 100, 50, 25, 54, 48], ⟨147, true, (314287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [78, 10, 101, 51, 46, 54, 48], ⟨467, true, (181907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [79, 11, 102, 52, 25, 19, 87], ⟨157, true, (368493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [80, 12, 103, 53, 108, 18, 9], ⟨567, true, (51439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 1,9, true⟩, [80, 11, 105, 55, 107, 17], ⟨169, true, (95467/1000000)⟩⟩]
def state80 : List Endpoint := [⟨169, true, (95467/1000000)⟩, ⟨567, true, (51439/250000)⟩, ⟨157, true, (368493/1000000)⟩, ⟨467, true, (181907/1000000)⟩, ⟨147, true, (314287/1000000)⟩, ⟨478, true, (1694/15625)⟩, ⟨256, false, (148631/250000)⟩, ⟨579, true, (6477/25000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [81, 94, 62, 55, 64, 48, 17], ⟨578, true, (155053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [81, 47, 107, 111, 37, 35], ⟨26, true, (136419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [82, 48, 108, 112, 35, 65], ⟨36, true, (187967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [83, 49, 109, 113, 87, 24], ⟨356, false, (710263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [84, 50, 110, 114, 109, 3, 41], ⟨678, true, (61707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [85, 51, 111, 115, 84, 22], ⟨689, false, (594603/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [73, 16, 112, 113, 118, 110, 108], ⟨236, true, (126277/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [85, 9, 46, 107, 92, 87, 115], ⟨79, false, (519529/1000000)⟩⟩]
def state81 : List Endpoint := [⟨79, false, (519529/1000000)⟩, ⟨236, true, (126277/1000000)⟩, ⟨689, false, (594603/1000000)⟩, ⟨678, true, (61707/500000)⟩, ⟨356, false, (710263/1000000)⟩, ⟨36, true, (187967/1000000)⟩, ⟨26, true, (136419/1000000)⟩, ⟨578, true, (155053/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [86, 10, 47, 108, 32, 79], ⟨179, false, (353423/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [15, 10, 75, 109, 98, 120, 59], ⟨47, false, (343849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [85, 12, 105, 61, 3, 71, 109], ⟨267, true, (28977/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [30, 58, 105, 106, 123, 46, 45], ⟨27, true, (187631/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [31, 59, 106, 107, 43, 75], ⟨37, true, (194713/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [32, 60, 107, 108, 61, 103, 30], ⟨578, true, (156599/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 8,9, true⟩, [87, 9, 28, 27, 86, 8], ⟨789, false, (513241/1000000)⟩⟩, ⟨.polynomial 57, [122, 28], ⟨39, true, (178757/250000)⟩⟩]
def state82 : List Endpoint := [⟨39, true, (178757/250000)⟩, ⟨789, false, (513241/1000000)⟩, ⟨578, true, (156599/1000000)⟩, ⟨37, true, (194713/1000000)⟩, ⟨27, true, (187631/1000000)⟩, ⟨267, true, (28977/200000)⟩, ⟨47, false, (343849/1000000)⟩, ⟨179, false, (353423/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨39, true, (178757/250000)⟩, ⟨789, false, (513241/1000000)⟩, ⟨578, true, (156599/1000000)⟩, ⟨37, true, (194713/1000000)⟩, ⟨27, true, (187631/1000000)⟩, ⟨267, true, (28977/200000)⟩, ⟨47, false, (343849/1000000)⟩, ⟨179, false, (353423/1000000)⟩, ⟨79, false, (519529/1000000)⟩, ⟨236, true, (126277/1000000)⟩, ⟨678, true, (61707/500000)⟩, ⟨356, false, (710263/1000000)⟩, ⟨36, true, (187967/1000000)⟩, ⟨26, true, (136419/1000000)⟩, ⟨169, true, (95467/1000000)⟩, ⟨567, true, (51439/250000)⟩, ⟨157, true, (368493/1000000)⟩, ⟨467, true, (181907/1000000)⟩, ⟨147, true, (314287/1000000)⟩, ⟨478, true, (1694/15625)⟩, ⟨579, true, (6477/25000)⟩, ⟨457, true, (65909/500000)⟩, ⟨689, true, (154513/500000)⟩, ⟨679, true, (1999/10000)⟩, ⟨568, true, (115989/500000)⟩, ⟨369, true, (417999/1000000)⟩, ⟨367, true, (57589/500000)⟩, ⟨378, true, (19363/125000)⟩, ⟨347, true, (6883/40000)⟩, ⟨345, false, (15171/40000)⟩, ⟨139, true, (103531/250000)⟩, ⟨139, false, (561859/1000000)⟩, ⟨128, true, (259933/500000)⟩, ⟨18, true, (449101/1000000)⟩, ⟨17, true, (12157/40000)⟩, ⟨59, true, (243647/500000)⟩, ⟨15, true, (446833/1000000)⟩, ⟨49, true, (101359/200000)⟩, ⟨359, true, (63009/250000)⟩, ⟨178, true, (114387/500000)⟩, ⟨127, true, (180033/1000000)⟩, ⟨136, true, (182081/1000000)⟩, ⟨247, true, (113109/1000000)⟩, ⟨57, true, (22413/100000)⟩, ⟨47, true, (42723/250000)⟩, ⟨278, true, (111059/1000000)⟩, ⟨269, true, (13031/62500)⟩, ⟨358, true, (149087/1000000)⟩, ⟨68, true, (1903/15625)⟩, ⟨357, true, (32403/200000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 39, 41, 42, 43, 44, 45, 48, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 58, [4, 43, 82], ⟨25, true, (504761/1000000)⟩⟩, ⟨.polynomial 59, [14, 89, 47], ⟨29, true, (87583/200000)⟩⟩, ⟨.polynomial 104, [5, 46, 30], ⟨34, true, (6721/12500)⟩⟩, ⟨.polynomial 121, [6, 46, 52], ⟨35, true, (290429/500000)⟩⟩, ⟨.polynomial 122, [16, 95, 45], ⟨13, true, (57881/125000)⟩⟩, ⟨.polynomial 60, [8, 92, 32], ⟨38, true, (442617/1000000)⟩⟩, ⟨.polynomial 66, [95, 94, 29], ⟨79, true, (3859/10000)⟩⟩, ⟨.polynomial 105, [55, 95, 29], ⟨89, true, (261909/500000)⟩⟩]
def state83 : List Endpoint := [⟨89, true, (261909/500000)⟩, ⟨79, true, (3859/10000)⟩, ⟨38, true, (442617/1000000)⟩, ⟨13, true, (57881/125000)⟩, ⟨35, true, (290429/500000)⟩, ⟨34, true, (6721/12500)⟩, ⟨29, true, (87583/200000)⟩, ⟨25, true, (504761/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 106, [50, 48, 26], ⟨124, true, (607429/1000000)⟩⟩, ⟨.polynomial 67, [51, 14, 26], ⟨246, true, (439901/1000000)⟩⟩, ⟨.polynomial 1, [92, 50, 26], ⟨125, true, (320763/500000)⟩⟩, ⟨.polynomial 68, [93, 16, 26], ⟨256, true, (443641/1000000)⟩⟩, ⟨.polynomial 69, [94, 92, 32], ⟨259, true, (11127/25000)⟩⟩, ⟨.polynomial 71, [18, 58, 23], ⟨268, true, (189679/500000)⟩⟩, ⟨.polynomial 72, [42, 91, 32], ⟨134, true, (289681/500000)⟩⟩, ⟨.polynomial 73, [43, 41, 32], ⟨346, true, (11729/25000)⟩⟩]
def state84 : List Endpoint := [⟨346, true, (11729/25000)⟩, ⟨134, true, (289681/500000)⟩, ⟨268, true, (189679/500000)⟩, ⟨259, true, (11127/25000)⟩, ⟨256, true, (443641/1000000)⟩, ⟨125, true, (320763/500000)⟩, ⟨246, true, (439901/1000000)⟩, ⟨124, true, (607429/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 107, [65, 93, 32], ⟨135, true, (155877/250000)⟩⟩, ⟨.polynomial 74, [94, 44, 56], ⟨138, true, (238339/500000)⟩⟩, ⟨.polynomial 128, [44, 45, 28], ⟨368, true, (49187/125000)⟩⟩, ⟨.polynomial 76, [18, 107, 17, 111, 81], ⟨26, true, (27371/200000)⟩⟩, ⟨.polynomial 3, [16, 108, 20, 112, 82], ⟨36, true, (188133/1000000)⟩⟩, ⟨.polynomial 6, [115, 51, 16, 105, 84], ⟨123, true, (206883/1000000)⟩⟩, ⟨.polynomial 9, [17, 98, 22, 99, 53], ⟨37, true, (194997/1000000)⟩⟩, ⟨.polynomial 132, [1, 101, 108, 8, 79], ⟨234, true, (26493/250000)⟩⟩]
def state85 : List Endpoint := [⟨234, true, (26493/250000)⟩, ⟨37, true, (194997/1000000)⟩, ⟨123, true, (206883/1000000)⟩, ⟨36, true, (188133/1000000)⟩, ⟨26, true, (27371/200000)⟩, ⟨368, true, (49187/125000)⟩, ⟨138, true, (238339/500000)⟩, ⟨135, true, (155877/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 78, [2, 71, 109, 7, 80], ⟨235, true, (64369/500000)⟩⟩, ⟨.polynomial 109, [22, 99, 118, 103, 54], ⟨48, true, (90401/500000)⟩⟩, ⟨.polynomial 10, [11, 100, 104, 101, 55], ⟨148, true, (175111/1000000)⟩⟩, ⟨.polynomial 110, [11, 101, 105, 78, 56], ⟨468, true, (77099/500000)⟩⟩, ⟨.polynomial 123, [105, 48, 104, 44, 35], ⟨357, true, (8257/50000)⟩⟩, ⟨.polynomial 111, [27, 59, 119, 113, 92], ⟨129, true, (15983/62500)⟩⟩, ⟨.polynomial 82, [113, 121, 105, 10, 21, 122, 90], ⟨46, true, (111997/1000000)⟩⟩, ⟨.polynomial 15, [103, 10, 13, 123, 78, 122, 88], ⟨68, true, (61709/500000)⟩⟩]
def state86 : List Endpoint := [⟨68, true, (61709/500000)⟩, ⟨46, true, (111997/1000000)⟩, ⟨129, true, (15983/62500)⟩, ⟨357, true, (8257/50000)⟩, ⟨468, true, (77099/500000)⟩, ⟨148, true, (175111/1000000)⟩, ⟨48, true, (90401/500000)⟩, ⟨235, true, (64369/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 124, [111, 119, 106, 9, 110, 75, 38], ⟨358, true, (151719/1000000)⟩⟩, ⟨.polynomial 20, [110, 25, 109, 66, 63, 120, 97], ⟨179, true, (57813/250000)⟩⟩, ⟨.polynomial 22, [25, 122, 115, 71, 24, 124, 101], ⟨146, true, (259981/1000000)⟩⟩, ⟨.polynomial 23, [24, 123, 116, 70, 23, 125, 102], ⟨156, true, (263049/1000000)⟩⟩, ⟨.polynomial 84, [117, 29, 41, 126, 76, 124, 103], ⟨167, true, (118909/1000000)⟩⟩, ⟨.polynomial 85, [118, 29, 23, 127, 69, 125, 104], ⟨168, true, (238053/1000000)⟩⟩, ⟨.polynomial 115, [11, 13, 20, 121, 116, 27, 96], ⟨258, true, (39187/200000)⟩⟩, ⟨.polynomial 26, [8, 9, 127, 30, 76, 120, 108], ⟨469, true, (312759/1000000)⟩⟩]
def state87 : List Endpoint := [⟨469, true, (312759/1000000)⟩, ⟨258, true, (39187/200000)⟩, ⟨168, true, (238053/1000000)⟩, ⟨167, true, (118909/1000000)⟩, ⟨156, true, (263049/1000000)⟩, ⟨146, true, (259981/1000000)⟩, ⟨179, true, (57813/250000)⟩, ⟨358, true, (151719/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨469, true, (312759/1000000)⟩, ⟨258, true, (39187/200000)⟩, ⟨168, true, (238053/1000000)⟩, ⟨167, true, (118909/1000000)⟩, ⟨156, true, (263049/1000000)⟩, ⟨146, true, (259981/1000000)⟩, ⟨179, true, (57813/250000)⟩, ⟨358, true, (151719/1000000)⟩, ⟨68, true, (61709/500000)⟩, ⟨46, true, (111997/1000000)⟩, ⟨129, true, (15983/62500)⟩, ⟨357, true, (8257/50000)⟩, ⟨468, true, (77099/500000)⟩, ⟨148, true, (175111/1000000)⟩, ⟨48, true, (90401/500000)⟩, ⟨234, true, (26493/250000)⟩, ⟨37, true, (194997/1000000)⟩, ⟨36, true, (188133/1000000)⟩, ⟨26, true, (27371/200000)⟩, ⟨368, true, (49187/125000)⟩, ⟨138, true, (238339/500000)⟩, ⟨135, true, (155877/250000)⟩, ⟨346, true, (11729/25000)⟩, ⟨134, true, (289681/500000)⟩, ⟨259, true, (11127/25000)⟩, ⟨256, true, (443641/1000000)⟩, ⟨125, true, (320763/500000)⟩, ⟨79, true, (3859/10000)⟩, ⟨38, true, (442617/1000000)⟩, ⟨13, true, (57881/125000)⟩, ⟨29, true, (87583/200000)⟩, ⟨39, true, (178757/250000)⟩, ⟨789, false, (513241/1000000)⟩, ⟨578, true, (156599/1000000)⟩, ⟨27, true, (187631/1000000)⟩, ⟨267, true, (28977/200000)⟩, ⟨79, false, (519529/1000000)⟩, ⟨236, true, (126277/1000000)⟩, ⟨356, false, (710263/1000000)⟩, ⟨169, true, (95467/1000000)⟩, ⟨567, true, (51439/250000)⟩, ⟨157, true, (368493/1000000)⟩, ⟨478, true, (1694/15625)⟩, ⟨579, true, (6477/25000)⟩, ⟨457, true, (65909/500000)⟩, ⟨568, true, (115989/500000)⟩, ⟨369, true, (417999/1000000)⟩, ⟨367, true, (57589/500000)⟩, ⟨378, true, (19363/125000)⟩, ⟨347, true, (6883/40000)⟩, ⟨139, true, (103531/250000)⟩, ⟨17, true, (12157/40000)⟩, ⟨59, true, (243647/500000)⟩, ⟨15, true, (446833/1000000)⟩, ⟨359, true, (63009/250000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 34, 35, 38, 40, 41, 42, 44, 45, 48, 49, 51, 54, 55, 56, 59, 60, 61, 64, 65, 66, 67, 68, 70, 74, 75, 76, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 88, [97, 10, 93, 26, 52, 86, 74], ⟨569, true, (152241/500000)⟩⟩, ⟨.polynomial 27, [51, 19, 96, 38, 32, 87, 71], ⟨269, true, (13163/62500)⟩⟩, ⟨.polynomial 130, [47, 93, 21, 89, 9, 37, 40], ⟨278, true, (56423/500000)⟩⟩, ⟨.polynomial 136, [101, 23, 82, 32, 17, 24, 66], ⟨58, true, (290071/1000000)⟩⟩, ⟨.polynomial 29, [46, 33, 96, 27, 18, 86, 65], ⟨47, true, (175213/1000000)⟩⟩, ⟨.polynomial 125, [38, 34, 97, 26, 1, 87, 66], ⟨57, true, (9129/40000)⟩⟩, ⟨.polynomial 90, [94, 53, 50, 43, 93, 28, 44], ⟨247, true, (28643/250000)⟩⟩, ⟨.polynomial 33, [106, 46, 96, 103, 38, 93, 79], ⟨136, true, (11391/62500)⟩⟩]
def state88 : List Endpoint := [⟨136, true, (11391/62500)⟩, ⟨247, true, (28643/250000)⟩, ⟨57, true, (9129/40000)⟩, ⟨47, true, (175213/1000000)⟩, ⟨58, true, (290071/1000000)⟩, ⟨278, true, (56423/500000)⟩, ⟨269, true, (13163/62500)⟩, ⟨569, true, (152241/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 34, [107, 14, 97, 59, 38, 90, 76], ⟨127, true, (2834/15625)⟩⟩, ⟨.polynomial 91, [16, 102, 5, 55, 37, 8, 80], ⟨689, true, (31477/100000)⟩⟩, ⟨.polynomial 131, [31, 102, 63, 58, 39, 43, 81], ⟨178, true, (2909/12500)⟩⟩, ⟨.polynomial 117, [65, 103, 63, 59, 42, 44, 82], ⟨789, true, (245749/1000000)⟩⟩, ⟨.polynomial 36, [46, 6, 99], ⟨25, true, (63607/125000)⟩⟩, ⟨.polynomial 92, [31, 109, 99], ⟨12, true, (64571/200000)⟩⟩, ⟨.polynomial 37, [32, 107, 12], ⟨29, true, (440463/1000000)⟩⟩, ⟨.polynomial 37, [33, 87, 108], ⟨269, false, (326083/1000000)⟩⟩]
def state89 : List Endpoint := [⟨269, false, (326083/1000000)⟩, ⟨29, true, (440463/1000000)⟩, ⟨12, true, (64571/200000)⟩, ⟨25, true, (63607/125000)⟩, ⟨789, true, (245749/1000000)⟩, ⟨178, true, (2909/12500)⟩, ⟨689, true, (31477/100000)⟩, ⟨127, true, (2834/15625)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 93, [32, 11, 65], ⟨34, true, (108457/200000)⟩⟩, ⟨.polynomial 118, [33, 11, 28], ⟨35, true, (294181/500000)⟩⟩, ⟨.polynomial 134, [0, 86, 70], ⟨359, true, (265037/1000000)⟩⟩, ⟨.polynomial 38, [36, 115, 11], ⟨13, true, (463389/1000000)⟩⟩, ⟨.polynomial 39, [37, 88, 113], ⟨369, false, (264743/500000)⟩⟩, ⟨.polynomial 40, [37, 113, 69], ⟨38, true, (442901/1000000)⟩⟩, ⟨.polynomial 41, [31, 118, 27], ⟨14, true, (232489/500000)⟩⟩, ⟨.polynomial 42, [32, 116, 23], ⟨49, true, (129439/250000)⟩⟩]
def state90 : List Endpoint := [⟨49, true, (129439/250000)⟩, ⟨14, true, (232489/500000)⟩, ⟨38, true, (442901/1000000)⟩, ⟨369, false, (264743/500000)⟩, ⟨13, true, (463389/1000000)⟩, ⟨359, true, (265037/1000000)⟩, ⟨35, true, (294181/500000)⟩, ⟨34, true, (108457/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 43, [121, 120, 28], ⟨15, true, (449049/1000000)⟩⟩, ⟨.polynomial 44, [122, 118, 24], ⟨59, true, (245241/500000)⟩⟩, ⟨.polynomial 94, [122, 120, 29], ⟨17, true, (304909/1000000)⟩⟩, ⟨.polynomial 45, [123, 35, 29], ⟨18, true, (454471/1000000)⟩⟩, ⟨.polynomial 95, [36, 121, 18], ⟨89, true, (132797/250000)⟩⟩, ⟨.polynomial 120, [115, 13, 84], ⟨129, false, (222967/500000)⟩⟩, ⟨.polynomial 51, [21, 27, 19], ⟨128, true, (263471/500000)⟩⟩, ⟨.polynomial 98, [42, 113, 72], ⟨135, true, (626633/1000000)⟩⟩]
def state91 : List Endpoint := [⟨135, true, (626633/1000000)⟩, ⟨128, true, (263471/500000)⟩, ⟨129, false, (222967/500000)⟩, ⟨89, true, (132797/250000)⟩, ⟨18, true, (454471/1000000)⟩, ⟨17, true, (304909/1000000)⟩, ⟨59, true, (245241/500000)⟩, ⟨15, true, (449049/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 126, [94, 82, 90], ⟨359, false, (693051/1000000)⟩⟩, ⟨.polynomial 52, [44, 80, 73], ⟨356, true, (243037/500000)⟩⟩, ⟨.polynomial 99, [26, 13, 89], ⟨139, false, (560081/1000000)⟩⟩, ⟨.polynomial 53, [117, 116, 41], ⟨139, true, (104313/250000)⟩⟩, ⟨.polynomial 135, [79, 68], ⟨589, true, (129099/1000000)⟩⟩, ⟨.polynomial 137, [60], ⟨145, false, (210319/500000)⟩⟩, ⟨.polynomial 103, [6], ⟨345, false, (373367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [114, 126, 33, 73, 22, 54, 123], ⟨347, true, (2727/15625)⟩⟩]
def state92 : List Endpoint := [⟨347, true, (2727/15625)⟩, ⟨345, false, (373367/1000000)⟩, ⟨145, false, (210319/500000)⟩, ⟨589, true, (129099/1000000)⟩, ⟨139, true, (104313/250000)⟩, ⟨139, false, (560081/1000000)⟩, ⟨356, true, (243037/500000)⟩, ⟨359, false, (693051/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨347, true, (2727/15625)⟩, ⟨345, false, (373367/1000000)⟩, ⟨145, false, (210319/500000)⟩, ⟨589, true, (129099/1000000)⟩, ⟨139, true, (104313/250000)⟩, ⟨139, false, (560081/1000000)⟩, ⟨356, true, (243037/500000)⟩, ⟨359, false, (693051/1000000)⟩, ⟨135, true, (626633/1000000)⟩, ⟨128, true, (263471/500000)⟩, ⟨129, false, (222967/500000)⟩, ⟨89, true, (132797/250000)⟩, ⟨18, true, (454471/1000000)⟩, ⟨17, true, (304909/1000000)⟩, ⟨59, true, (245241/500000)⟩, ⟨15, true, (449049/1000000)⟩, ⟨49, true, (129439/250000)⟩, ⟨14, true, (232489/500000)⟩, ⟨38, true, (442901/1000000)⟩, ⟨369, false, (264743/500000)⟩, ⟨13, true, (463389/1000000)⟩, ⟨359, true, (265037/1000000)⟩, ⟨35, true, (294181/500000)⟩, ⟨29, true, (440463/1000000)⟩, ⟨12, true, (64571/200000)⟩, ⟨25, true, (63607/125000)⟩, ⟨789, true, (245749/1000000)⟩, ⟨178, true, (2909/12500)⟩, ⟨127, true, (2834/15625)⟩, ⟨136, true, (11391/62500)⟩, ⟨247, true, (28643/250000)⟩, ⟨57, true, (9129/40000)⟩, ⟨47, true, (175213/1000000)⟩, ⟨58, true, (290071/1000000)⟩, ⟨278, true, (56423/500000)⟩, ⟨269, true, (13163/62500)⟩, ⟨569, true, (152241/500000)⟩, ⟨258, true, (39187/200000)⟩, ⟨179, true, (57813/250000)⟩, ⟨358, true, (151719/1000000)⟩, ⟨46, true, (111997/1000000)⟩, ⟨357, true, (8257/50000)⟩, ⟨468, true, (77099/500000)⟩, ⟨148, true, (175111/1000000)⟩, ⟨48, true, (90401/500000)⟩, ⟨37, true, (194997/1000000)⟩, ⟨36, true, (188133/1000000)⟩, ⟨26, true, (27371/200000)⟩, ⟨346, true, (11729/25000)⟩, ⟨134, true, (289681/500000)⟩, ⟨259, true, (11127/25000)⟩, ⟨256, true, (443641/1000000)⟩, ⟨79, true, (3859/10000)⟩, ⟨39, true, (178757/250000)⟩, ⟨27, true, (187631/1000000)⟩, ⟨267, true, (28977/200000)⟩, ⟨79, false, (519529/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 46, 47, 49, 51, 52, 53, 54, 56, 57, 58, 62, 63, 64, 65, 67, 71, 74, 75, 76, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [77, 89, 31, 54, 18, 92, 39], ⟨378, true, (156127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [77, 89, 99, 48, 46, 94, 85], ⟨367, true, (11543/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [78, 90, 100, 49, 55, 93, 6], ⟨369, true, (419629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [79, 91, 101, 50, 36, 40, 82], ⟨568, true, (14707/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [80, 92, 102, 51, 56, 91, 42], ⟨679, true, (202153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [80, 39, 99, 59, 105, 95, 86], ⟨457, true, (16523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [81, 40, 100, 60, 20, 56, 9], ⟨579, true, (263707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [81, 42, 102, 54, 84, 73], ⟨256, false, (297179/500000)⟩⟩]
def state93 : List Endpoint := [⟨256, false, (297179/500000)⟩, ⟨579, true, (263707/1000000)⟩, ⟨457, true, (16523/125000)⟩, ⟨679, true, (202153/1000000)⟩, ⟨568, true, (14707/62500)⟩, ⟨369, true, (419629/1000000)⟩, ⟨367, true, (11543/100000)⟩, ⟨378, true, (156127/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 49, 39, 53, 52, 93, 89], ⟨478, true, (21979/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [80, 8, 103, 54, 26, 58, 52], ⟨147, true, (8091/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [81, 9, 104, 55, 50, 58, 52], ⟨467, true, (23287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [82, 10, 105, 56, 26, 19, 90], ⟨157, true, (185261/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [83, 11, 106, 57, 111, 18, 8], ⟨567, true, (208283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 1,9, true⟩, [83, 10, 108, 59, 110, 17], ⟨169, true, (24003/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 97, 66, 59, 47, 53, 17], ⟨578, true, (31667/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [84, 51, 110, 114, 40, 38], ⟨26, true, (137819/1000000)⟩⟩]
def state94 : List Endpoint := [⟨26, true, (137819/1000000)⟩, ⟨578, true, (31667/200000)⟩, ⟨169, true, (24003/250000)⟩, ⟨567, true, (208283/1000000)⟩, ⟨157, true, (185261/500000)⟩, ⟨467, true, (23287/125000)⟩, ⟨147, true, (8091/25000)⟩, ⟨478, true, (21979/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [85, 52, 111, 115, 38, 69], ⟨36, true, (94611/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [86, 53, 112, 116, 90, 24], ⟨356, false, (44351/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [87, 54, 113, 117, 112, 3, 44], ⟨678, true, (6233/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [88, 55, 114, 118, 87, 22], ⟨689, false, (297093/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [76, 15, 115, 116, 121, 113, 111], ⟨236, true, (25259/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [88, 9, 49, 110, 95, 90, 118], ⟨79, false, (12983/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [89, 10, 50, 111, 32, 82], ⟨179, false, (351937/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [15, 10, 78, 112, 101, 123, 63], ⟨47, false, (68491/200000)⟩⟩]
def state95 : List Endpoint := [⟨47, false, (68491/200000)⟩, ⟨179, false, (351937/1000000)⟩, ⟨79, false, (12983/25000)⟩, ⟨236, true, (25259/200000)⟩, ⟨689, false, (297093/500000)⟩, ⟨678, true, (6233/50000)⟩, ⟨356, false, (44351/62500)⟩, ⟨36, true, (94611/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [88, 12, 108, 65, 3, 75, 112], ⟨267, true, (72687/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [89, 13, 109, 66, 26, 27], ⟨457, false, (70929/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [31, 64, 109, 110, 127, 50, 49], ⟨27, true, (94431/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [32, 65, 110, 111, 47, 80], ⟨37, true, (195673/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [33, 66, 111, 112, 67, 107, 31], ⟨578, true, (79559/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 8,9, true⟩, [91, 10, 28, 27, 90, 9], ⟨789, false, (256287/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [49, 25, 113, 28, 103, 129, 44], ⟨57, false, (397097/1000000)⟩⟩, ⟨.polynomial 57, [127, 29], ⟨39, true, (8941/12500)⟩⟩]
def state96 : List Endpoint := [⟨39, true, (8941/12500)⟩, ⟨57, false, (397097/1000000)⟩, ⟨789, false, (256287/500000)⟩, ⟨578, true, (79559/500000)⟩, ⟨37, true, (195673/1000000)⟩, ⟨27, true, (94431/500000)⟩, ⟨457, false, (70929/200000)⟩, ⟨267, true, (72687/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨39, true, (8941/12500)⟩, ⟨57, false, (397097/1000000)⟩, ⟨789, false, (256287/500000)⟩, ⟨578, true, (79559/500000)⟩, ⟨37, true, (195673/1000000)⟩, ⟨27, true, (94431/500000)⟩, ⟨457, false, (70929/200000)⟩, ⟨267, true, (72687/500000)⟩, ⟨47, false, (68491/200000)⟩, ⟨179, false, (351937/1000000)⟩, ⟨79, false, (12983/25000)⟩, ⟨236, true, (25259/200000)⟩, ⟨678, true, (6233/50000)⟩, ⟨356, false, (44351/62500)⟩, ⟨36, true, (94611/500000)⟩, ⟨26, true, (137819/1000000)⟩, ⟨169, true, (24003/250000)⟩, ⟨567, true, (208283/1000000)⟩, ⟨157, true, (185261/500000)⟩, ⟨467, true, (23287/125000)⟩, ⟨147, true, (8091/25000)⟩, ⟨478, true, (21979/200000)⟩, ⟨579, true, (263707/1000000)⟩, ⟨457, true, (16523/125000)⟩, ⟨679, true, (202153/1000000)⟩, ⟨568, true, (14707/62500)⟩, ⟨369, true, (419629/1000000)⟩, ⟨367, true, (11543/100000)⟩, ⟨378, true, (156127/1000000)⟩, ⟨347, true, (2727/15625)⟩, ⟨345, false, (373367/1000000)⟩, ⟨139, true, (104313/250000)⟩, ⟨139, false, (560081/1000000)⟩, ⟨128, true, (263471/500000)⟩, ⟨89, true, (132797/250000)⟩, ⟨18, true, (454471/1000000)⟩, ⟨17, true, (304909/1000000)⟩, ⟨59, true, (245241/500000)⟩, ⟨15, true, (449049/1000000)⟩, ⟨49, true, (129439/250000)⟩, ⟨359, true, (265037/1000000)⟩, ⟨178, true, (2909/12500)⟩, ⟨127, true, (2834/15625)⟩, ⟨136, true, (11391/62500)⟩, ⟨247, true, (28643/250000)⟩, ⟨57, true, (9129/40000)⟩, ⟨47, true, (175213/1000000)⟩, ⟨278, true, (56423/500000)⟩, ⟨269, true, (13163/62500)⟩, ⟨358, true, (151719/1000000)⟩, ⟨357, true, (8257/50000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 41, 43, 44, 45, 46, 47, 48, 53, 59, 60, 61, 62, 63, 64, 66, 67, 71, 73, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 58, [5, 45, 82], ⟨25, true, (510087/1000000)⟩⟩, ⟨.polynomial 0, [16, 92, 82], ⟨12, true, (323819/1000000)⟩⟩, ⟨.polynomial 59, [17, 90, 50], ⟨29, true, (441427/1000000)⟩⟩, ⟨.polynomial 104, [7, 49, 32], ⟨34, true, (272707/500000)⟩⟩, ⟨.polynomial 121, [8, 49, 54], ⟨35, true, (294519/500000)⟩⟩, ⟨.polynomial 122, [19, 96, 48], ⟨13, true, (232239/500000)⟩⟩, ⟨.polynomial 60, [10, 93, 34], ⟨38, true, (278/625)⟩⟩, ⟨.polynomial 66, [96, 95, 31], ⟨79, true, (388153/1000000)⟩⟩]
def state97 : List Endpoint := [⟨79, true, (388153/1000000)⟩, ⟨38, true, (278/625)⟩, ⟨13, true, (232239/500000)⟩, ⟨35, true, (294519/500000)⟩, ⟨34, true, (272707/500000)⟩, ⟨29, true, (441427/1000000)⟩, ⟨12, true, (323819/1000000)⟩, ⟨25, true, (510087/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 106, [52, 50, 28], ⟨124, true, (154897/250000)⟩⟩, ⟨.polynomial 67, [53, 16, 28], ⟨246, true, (223121/500000)⟩⟩, ⟨.polynomial 1, [92, 52, 28], ⟨125, true, (322449/500000)⟩⟩, ⟨.polynomial 68, [93, 18, 28], ⟨256, true, (446657/1000000)⟩⟩, ⟨.polynomial 69, [94, 92, 34], ⟨259, true, (449707/1000000)⟩⟩, ⟨.polynomial 71, [20, 60, 25], ⟨268, true, (2393/6250)⟩⟩, ⟨.polynomial 72, [43, 91, 34], ⟨134, true, (9237/15625)⟩⟩, ⟨.polynomial 73, [44, 42, 34], ⟨346, true, (238127/500000)⟩⟩]
def state98 : List Endpoint := [⟨346, true, (238127/500000)⟩, ⟨134, true, (9237/15625)⟩, ⟨268, true, (2393/6250)⟩, ⟨259, true, (449707/1000000)⟩, ⟨256, true, (446657/1000000)⟩, ⟨125, true, (322449/500000)⟩, ⟨246, true, (223121/500000)⟩, ⟨124, true, (154897/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 107, [66, 93, 34], ⟨135, true, (314331/500000)⟩⟩, ⟨.polynomial 74, [94, 45, 58], ⟨138, true, (481847/1000000)⟩⟩, ⟨.polynomial 128, [45, 46, 30], ⟨368, true, (396217/1000000)⟩⟩, ⟨.polynomial 76, [18, 107, 16, 111, 81], ⟨26, true, (69069/500000)⟩⟩, ⟨.polynomial 3, [15, 108, 20, 112, 82], ⟨36, true, (189357/1000000)⟩⟩, ⟨.polynomial 6, [115, 52, 15, 105, 84], ⟨123, true, (103867/500000)⟩⟩, ⟨.polynomial 9, [16, 98, 22, 99, 54], ⟨37, true, (39179/200000)⟩⟩, ⟨.polynomial 132, [1, 101, 108, 8, 79], ⟨234, true, (53839/500000)⟩⟩]
def state99 : List Endpoint := [⟨234, true, (53839/500000)⟩, ⟨37, true, (39179/200000)⟩, ⟨123, true, (103867/500000)⟩, ⟨36, true, (189357/1000000)⟩, ⟨26, true, (69069/500000)⟩, ⟨368, true, (396217/1000000)⟩, ⟨138, true, (481847/1000000)⟩, ⟨135, true, (314331/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 78, [2, 73, 109, 7, 80], ⟨235, true, (130409/1000000)⟩⟩, ⟨.polynomial 109, [21, 99, 118, 103, 55], ⟨48, true, (18559/100000)⟩⟩, ⟨.polynomial 10, [11, 100, 104, 101, 56], ⟨148, true, (90411/500000)⟩⟩, ⟨.polynomial 110, [11, 101, 105, 79, 57], ⟨468, true, (31681/200000)⟩⟩, ⟨.polynomial 123, [105, 50, 104, 46, 37], ⟨357, true, (41899/250000)⟩⟩, ⟨.polynomial 111, [26, 60, 119, 113, 92], ⟨129, true, (10369/40000)⟩⟩, ⟨.polynomial 82, [113, 121, 105, 10, 21, 122, 90], ⟨46, true, (22717/200000)⟩⟩, ⟨.polynomial 15, [103, 10, 13, 123, 80, 122, 88], ⟨68, true, (62313/500000)⟩⟩]
def state100 : List Endpoint := [⟨68, true, (62313/500000)⟩, ⟨46, true, (22717/200000)⟩, ⟨129, true, (10369/40000)⟩, ⟨357, true, (41899/250000)⟩, ⟨468, true, (31681/200000)⟩, ⟨148, true, (90411/500000)⟩, ⟨48, true, (18559/100000)⟩, ⟨235, true, (130409/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 124, [111, 119, 106, 9, 110, 77, 40], ⟨358, true, (38423/250000)⟩⟩, ⟨.polynomial 20, [110, 67, 109, 68, 64, 120, 97], ⟨179, true, (233897/1000000)⟩⟩, ⟨.polynomial 22, [25, 122, 115, 73, 24, 124, 101], ⟨146, true, (26491/100000)⟩⟩, ⟨.polynomial 23, [24, 123, 116, 72, 23, 125, 102], ⟨156, true, (264651/1000000)⟩⟩, ⟨.polynomial 84, [117, 28, 43, 126, 78, 124, 103], ⟨167, true, (14949/125000)⟩⟩, ⟨.polynomial 85, [118, 71, 23, 127, 70, 125, 104], ⟨168, true, (241059/1000000)⟩⟩, ⟨.polynomial 115, [11, 13, 20, 121, 116, 27, 96], ⟨258, true, (198591/1000000)⟩⟩, ⟨.polynomial 26, [8, 9, 127, 30, 78, 120, 108], ⟨469, true, (319743/1000000)⟩⟩]
def state101 : List Endpoint := [⟨469, true, (319743/1000000)⟩, ⟨258, true, (198591/1000000)⟩, ⟨168, true, (241059/1000000)⟩, ⟨167, true, (14949/125000)⟩, ⟨156, true, (264651/1000000)⟩, ⟨146, true, (26491/100000)⟩, ⟨179, true, (233897/1000000)⟩, ⟨358, true, (38423/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨469, true, (319743/1000000)⟩, ⟨258, true, (198591/1000000)⟩, ⟨168, true, (241059/1000000)⟩, ⟨167, true, (14949/125000)⟩, ⟨156, true, (264651/1000000)⟩, ⟨146, true, (26491/100000)⟩, ⟨179, true, (233897/1000000)⟩, ⟨358, true, (38423/250000)⟩, ⟨68, true, (62313/500000)⟩, ⟨46, true, (22717/200000)⟩, ⟨129, true, (10369/40000)⟩, ⟨357, true, (41899/250000)⟩, ⟨468, true, (31681/200000)⟩, ⟨148, true, (90411/500000)⟩, ⟨48, true, (18559/100000)⟩, ⟨234, true, (53839/500000)⟩, ⟨37, true, (39179/200000)⟩, ⟨123, true, (103867/500000)⟩, ⟨36, true, (189357/1000000)⟩, ⟨26, true, (69069/500000)⟩, ⟨368, true, (396217/1000000)⟩, ⟨138, true, (481847/1000000)⟩, ⟨135, true, (314331/500000)⟩, ⟨346, true, (238127/500000)⟩, ⟨134, true, (9237/15625)⟩, ⟨259, true, (449707/1000000)⟩, ⟨256, true, (446657/1000000)⟩, ⟨125, true, (322449/500000)⟩, ⟨79, true, (388153/1000000)⟩, ⟨38, true, (278/625)⟩, ⟨13, true, (232239/500000)⟩, ⟨29, true, (441427/1000000)⟩, ⟨12, true, (323819/1000000)⟩, ⟨39, true, (8941/12500)⟩, ⟨57, false, (397097/1000000)⟩, ⟨789, false, (256287/500000)⟩, ⟨578, true, (79559/500000)⟩, ⟨27, true, (94431/500000)⟩, ⟨457, false, (70929/200000)⟩, ⟨267, true, (72687/500000)⟩, ⟨79, false, (12983/25000)⟩, ⟨236, true, (25259/200000)⟩, ⟨356, false, (44351/62500)⟩, ⟨169, true, (24003/250000)⟩, ⟨567, true, (208283/1000000)⟩, ⟨157, true, (185261/500000)⟩, ⟨478, true, (21979/200000)⟩, ⟨579, true, (263707/1000000)⟩, ⟨457, true, (16523/125000)⟩, ⟨568, true, (14707/62500)⟩, ⟨369, true, (419629/1000000)⟩, ⟨367, true, (11543/100000)⟩, ⟨378, true, (156127/1000000)⟩, ⟨347, true, (2727/15625)⟩, ⟨139, true, (104313/250000)⟩, ⟨17, true, (304909/1000000)⟩, ⟨59, true, (245241/500000)⟩, ⟨15, true, (449049/1000000)⟩, ⟨359, true, (265037/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 37, 38, 40, 41, 42, 43, 45, 46, 47, 50, 51, 53, 56, 57, 58, 61, 62, 63, 65, 66, 67, 68, 69, 71, 76, 77, 78, 80, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 88, [99, 10, 95, 27, 56, 88, 76], ⟨569, true, (306693/1000000)⟩⟩, ⟨.polynomial 27, [55, 20, 98, 42, 34, 89, 73], ⟨269, true, (212151/1000000)⟩⟩, ⟨.polynomial 130, [51, 95, 22, 91, 9, 41, 44], ⟨278, true, (114251/1000000)⟩⟩, ⟨.polynomial 136, [103, 24, 84, 33, 17, 25, 68], ⟨58, true, (147987/500000)⟩⟩, ⟨.polynomial 29, [50, 34, 98, 28, 18, 88, 67], ⟨47, true, (17867/100000)⟩⟩, ⟨.polynomial 125, [41, 35, 99, 27, 1, 89, 68], ⟨57, true, (28967/125000)⟩⟩, ⟨.polynomial 138, [96, 90, 54, 23, 95, 30, 70], ⟨247, true, (115913/1000000)⟩⟩, ⟨.polynomial 33, [108, 50, 98, 105, 40, 95, 81], ⟨136, true, (182389/1000000)⟩⟩]
def state102 : List Endpoint := [⟨136, true, (182389/1000000)⟩, ⟨247, true, (115913/1000000)⟩, ⟨57, true, (28967/125000)⟩, ⟨47, true, (17867/100000)⟩, ⟨58, true, (147987/500000)⟩, ⟨278, true, (114251/1000000)⟩, ⟨269, true, (212151/1000000)⟩, ⟨569, true, (306693/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 34, [109, 14, 99, 63, 39, 92, 78], ⟨127, true, (91211/500000)⟩⟩, ⟨.polynomial 91, [16, 104, 5, 59, 38, 8, 82], ⟨689, true, (160171/500000)⟩⟩, ⟨.polynomial 139, [37, 104, 67, 7, 42, 46, 87], ⟨178, true, (235949/1000000)⟩⟩, ⟨.polynomial 117, [69, 105, 67, 63, 44, 47, 84], ⟨789, true, (125289/500000)⟩⟩, ⟨.polynomial 36, [49, 6, 101], ⟨25, true, (256799/500000)⟩⟩, ⟨.polynomial 92, [32, 111, 101], ⟨12, true, (162069/500000)⟩⟩, ⟨.polynomial 37, [33, 109, 12], ⟨29, true, (443289/1000000)⟩⟩, ⟨.polynomial 37, [34, 89, 110], ⟨269, false, (203/625)⟩⟩]
def state103 : List Endpoint := [⟨269, false, (203/625)⟩, ⟨29, true, (443289/1000000)⟩, ⟨12, true, (162069/500000)⟩, ⟨25, true, (256799/500000)⟩, ⟨789, true, (125289/500000)⟩, ⟨178, true, (235949/1000000)⟩, ⟨689, true, (160171/500000)⟩, ⟨127, true, (91211/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 93, [32, 11, 69], ⟨34, true, (549093/1000000)⟩⟩, ⟨.polynomial 118, [33, 11, 28], ⟨35, true, (595227/1000000)⟩⟩, ⟨.polynomial 134, [0, 88, 74], ⟨359, true, (27509/100000)⟩⟩, ⟨.polynomial 38, [37, 117, 11], ⟨13, true, (232373/500000)⟩⟩, ⟨.polynomial 39, [38, 90, 115], ⟨369, false, (264131/500000)⟩⟩, ⟨.polynomial 40, [37, 115, 73], ⟨38, true, (222511/500000)⟩⟩, ⟨.polynomial 40, [38, 93, 116], ⟨378, false, (67229/250000)⟩⟩, ⟨.polynomial 140, [18, 57, 61], ⟨45, false, (35817/62500)⟩⟩]
def state104 : List Endpoint := [⟨45, false, (35817/62500)⟩, ⟨378, false, (67229/250000)⟩, ⟨38, true, (222511/500000)⟩, ⟨369, false, (264131/500000)⟩, ⟨13, true, (232373/500000)⟩, ⟨359, true, (27509/100000)⟩, ⟨35, true, (595227/1000000)⟩, ⟨34, true, (549093/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 41, [33, 122, 29], ⟨14, true, (94299/200000)⟩⟩, ⟨.polynomial 42, [34, 120, 25], ⟨49, true, (65791/125000)⟩⟩, ⟨.polynomial 43, [125, 124, 30], ⟨15, true, (450651/1000000)⟩⟩, ⟨.polynomial 44, [126, 122, 26], ⟨59, true, (492693/1000000)⟩⟩, ⟨.polynomial 94, [126, 124, 31], ⟨17, true, (38199/125000)⟩⟩, ⟨.polynomial 45, [127, 37, 31], ⟨18, true, (91737/200000)⟩⟩, ⟨.polynomial 95, [38, 125, 20], ⟨89, true, (33623/62500)⟩⟩, ⟨.polynomial 120, [119, 15, 90], ⟨129, false, (444651/1000000)⟩⟩]
def state105 : List Endpoint := [⟨129, false, (444651/1000000)⟩, ⟨89, true, (33623/62500)⟩, ⟨18, true, (91737/200000)⟩, ⟨17, true, (38199/125000)⟩, ⟨59, true, (492693/1000000)⟩, ⟨15, true, (450651/1000000)⟩, ⟨49, true, (65791/125000)⟩, ⟨14, true, (94299/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨129, false, (444651/1000000)⟩, ⟨89, true, (33623/62500)⟩, ⟨18, true, (91737/200000)⟩, ⟨17, true, (38199/125000)⟩, ⟨59, true, (492693/1000000)⟩, ⟨15, true, (450651/1000000)⟩, ⟨49, true, (65791/125000)⟩, ⟨14, true, (94299/200000)⟩, ⟨45, false, (35817/62500)⟩, ⟨378, false, (67229/250000)⟩, ⟨38, true, (222511/500000)⟩, ⟨369, false, (264131/500000)⟩, ⟨13, true, (232373/500000)⟩, ⟨359, true, (27509/100000)⟩, ⟨35, true, (595227/1000000)⟩, ⟨34, true, (549093/1000000)⟩, ⟨29, true, (443289/1000000)⟩, ⟨12, true, (162069/500000)⟩, ⟨25, true, (256799/500000)⟩, ⟨789, true, (125289/500000)⟩, ⟨178, true, (235949/1000000)⟩, ⟨127, true, (91211/500000)⟩, ⟨136, true, (182389/1000000)⟩, ⟨247, true, (115913/1000000)⟩, ⟨57, true, (28967/125000)⟩, ⟨47, true, (17867/100000)⟩, ⟨58, true, (147987/500000)⟩, ⟨278, true, (114251/1000000)⟩, ⟨269, true, (212151/1000000)⟩, ⟨569, true, (306693/1000000)⟩, ⟨258, true, (198591/1000000)⟩, ⟨179, true, (233897/1000000)⟩, ⟨358, true, (38423/250000)⟩, ⟨46, true, (22717/200000)⟩, ⟨357, true, (41899/250000)⟩, ⟨468, true, (31681/200000)⟩, ⟨148, true, (90411/500000)⟩, ⟨48, true, (18559/100000)⟩, ⟨234, true, (53839/500000)⟩, ⟨37, true, (39179/200000)⟩, ⟨36, true, (189357/1000000)⟩, ⟨26, true, (69069/500000)⟩, ⟨346, true, (238127/500000)⟩, ⟨134, true, (9237/15625)⟩, ⟨259, true, (449707/1000000)⟩, ⟨256, true, (446657/1000000)⟩, ⟨79, true, (388153/1000000)⟩, ⟨39, true, (8941/12500)⟩, ⟨789, false, (256287/500000)⟩, ⟨27, true, (94431/500000)⟩, ⟨267, true, (72687/500000)⟩, ⟨79, false, (12983/25000)⟩, ⟨567, true, (208283/1000000)⟩, ⟨157, true, (185261/500000)⟩, ⟨579, true, (263707/1000000)⟩, ⟨367, true, (11543/100000)⟩, ⟨139, true, (104313/250000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨89, false, (431855262443/500000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 38, 39, 41, 43, 44, 45, 46, 47, 48, 50, 51, 55, 56, 57, 58, 60, 65, 67, 69, 71, 72, 76, 77, 79, 83, 86, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 98, [34, 82, 53], ⟨135, true, (315559/500000)⟩⟩, ⟨.polynomial 126, [63, 57, 60], ⟨359, false, (689923/1000000)⟩⟩, ⟨.polynomial 52, [36, 57, 54], ⟨356, true, (491309/1000000)⟩⟩, ⟨.polynomial 99, [25, 14, 60], ⟨139, false, (139681/250000)⟩⟩, ⟨.polynomial 53, [86, 85, 35], ⟨139, true, (419897/1000000)⟩⟩, ⟨.polynomial 141, [14, 86, 53], ⟨389, false, (68849/100000)⟩⟩, ⟨.polynomial 135, [60, 54], ⟨589, true, (16447/125000)⟩⟩, ⟨.polynomial 103, [6], ⟨345, false, (184441/500000)⟩⟩]
def state106 : List Endpoint := [⟨345, false, (184441/500000)⟩, ⟨589, true, (16447/125000)⟩, ⟨389, false, (68849/100000)⟩, ⟨139, true, (419897/1000000)⟩, ⟨139, false, (139681/250000)⟩, ⟨356, true, (491309/1000000)⟩, ⟨359, false, (689923/1000000)⟩, ⟨135, true, (315559/500000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [83, 95, 32, 57, 23, 46, 92], ⟨347, true, (176519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [84, 96, 33, 58, 19, 99, 41], ⟨378, true, (78529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [84, 96, 106, 51, 49, 101, 92], ⟨367, true, (28907/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [85, 97, 107, 52, 58, 100, 6], ⟨369, true, (52621/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [86, 98, 108, 53, 38, 42, 89], ⟨568, true, (23799/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [87, 99, 109, 54, 59, 98, 44], ⟨679, true, (50983/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [87, 41, 106, 63, 18, 58, 7], ⟨579, true, (66871/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [87, 43, 108, 56, 90, 79], ⟨256, false, (594237/1000000)⟩⟩]
def state107 : List Endpoint := [⟨256, false, (594237/1000000)⟩, ⟨579, true, (66871/250000)⟩, ⟨679, true, (50983/250000)⟩, ⟨568, true, (23799/100000)⟩, ⟨369, true, (52621/125000)⟩, ⟨367, true, (28907/250000)⟩, ⟨378, true, (78529/500000)⟩, ⟨347, true, (176519/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [87, 50, 40, 55, 53, 99, 95], ⟨478, true, (55541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [86, 7, 109, 56, 24, 60, 53], ⟨147, true, (165539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [87, 8, 110, 57, 51, 60, 53], ⟨467, true, (18979/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [88, 9, 111, 58, 24, 18, 96], ⟨157, true, (372047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [89, 10, 112, 59, 117, 17, 7], ⟨567, true, (8413/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 1,9, true⟩, [89, 9, 114, 61, 116, 16], ⟨169, true, (9647/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [90, 103, 68, 61, 48, 54, 15], ⟨578, true, (80513/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [90, 52, 116, 120, 41, 39], ⟨26, true, (69459/500000)⟩⟩]
def state108 : List Endpoint := [⟨26, true, (69459/500000)⟩, ⟨578, true, (80513/500000)⟩, ⟨169, true, (9647/100000)⟩, ⟨567, true, (8413/40000)⟩, ⟨157, true, (372047/1000000)⟩, ⟨467, true, (18979/100000)⟩, ⟨147, true, (165539/500000)⟩, ⟨478, true, (55541/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [91, 53, 117, 121, 38, 71], ⟨36, true, (38051/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [92, 54, 118, 122, 96, 23], ⟨356, false, (354581/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [93, 55, 119, 123, 118, 3, 45], ⟨678, true, (15719/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [94, 56, 120, 124, 93, 20], ⟨689, false, (593827/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [79, 14, 121, 122, 127, 119, 117], ⟨236, true, (31577/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [94, 9, 50, 116, 101, 96, 124], ⟨79, false, (519163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 1,9, false⟩, [95, 10, 51, 117, 30, 89], ⟨179, false, (175417/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [15, 10, 81, 118, 107, 129, 64], ⟨47, false, (341413/1000000)⟩⟩]
def state109 : List Endpoint := [⟨47, false, (341413/1000000)⟩, ⟨179, false, (175417/500000)⟩, ⟨79, false, (519163/1000000)⟩, ⟨236, true, (31577/250000)⟩, ⟨689, false, (593827/1000000)⟩, ⟨678, true, (15719/125000)⟩, ⟨356, false, (354581/500000)⟩, ⟨36, true, (38051/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨47, false, (341413/1000000)⟩, ⟨179, false, (175417/500000)⟩, ⟨79, false, (519163/1000000)⟩, ⟨236, true, (31577/250000)⟩, ⟨689, false, (593827/1000000)⟩, ⟨678, true, (15719/125000)⟩, ⟨356, false, (354581/500000)⟩, ⟨36, true, (38051/200000)⟩, ⟨26, true, (69459/500000)⟩, ⟨169, true, (9647/100000)⟩, ⟨567, true, (8413/40000)⟩, ⟨157, true, (372047/1000000)⟩, ⟨467, true, (18979/100000)⟩, ⟨147, true, (165539/500000)⟩, ⟨478, true, (55541/500000)⟩, ⟨579, true, (66871/250000)⟩, ⟨679, true, (50983/250000)⟩, ⟨568, true, (23799/100000)⟩, ⟨367, true, (28907/250000)⟩, ⟨378, true, (78529/500000)⟩, ⟨347, true, (176519/1000000)⟩, ⟨345, false, (184441/500000)⟩, ⟨589, true, (16447/125000)⟩, ⟨389, false, (68849/100000)⟩, ⟨139, true, (419897/1000000)⟩, ⟨139, false, (139681/250000)⟩, ⟨89, true, (33623/62500)⟩, ⟨18, true, (91737/200000)⟩, ⟨17, true, (38199/125000)⟩, ⟨59, true, (492693/1000000)⟩, ⟨15, true, (450651/1000000)⟩, ⟨49, true, (65791/125000)⟩, ⟨45, false, (35817/62500)⟩, ⟨13, true, (232373/500000)⟩, ⟨359, true, (27509/100000)⟩, ⟨29, true, (443289/1000000)⟩, ⟨12, true, (162069/500000)⟩, ⟨178, true, (235949/1000000)⟩, ⟨127, true, (91211/500000)⟩, ⟨136, true, (182389/1000000)⟩, ⟨247, true, (115913/1000000)⟩, ⟨57, true, (28967/125000)⟩, ⟨47, true, (17867/100000)⟩, ⟨269, true, (212151/1000000)⟩, ⟨179, true, (233897/1000000)⟩, ⟨358, true, (38423/250000)⟩, ⟨357, true, (41899/250000)⟩, ⟨256, true, (446657/1000000)⟩, ⟨39, true, (8941/12500)⟩, ⟨169, false, (212851/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 36, 37, 38, 40, 44, 45, 48, 49, 52, 53, 54, 55, 56, 57, 60, 63, 64, 66, 77, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [54, 11, 73, 46, 3, 47, 77], ⟨267, true, (29153/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [26, 45, 73, 74, 91, 37, 36], ⟨27, true, (94889/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [27, 46, 74, 75, 35, 50], ⟨37, true, (3069/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [28, 47, 75, 76, 48, 71, 25], ⟨578, true, (2518/15625)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 8,9, true⟩, [56, 9, 23, 22, 27, 8], ⟨789, false, (511307/1000000)⟩⟩, ⟨.polynomial 57, [90, 23], ⟨39, true, (357739/500000)⟩⟩, ⟨.polynomial 58, [4, 47, 84], ⟨25, true, (257257/500000)⟩⟩, ⟨.polynomial 0, [15, 94, 84], ⟨12, true, (162459/500000)⟩⟩]
def state110 : List Endpoint := [⟨12, true, (162459/500000)⟩, ⟨25, true, (257257/500000)⟩, ⟨39, true, (357739/500000)⟩, ⟨789, false, (511307/1000000)⟩, ⟨578, true, (2518/15625)⟩, ⟨37, true, (3069/15625)⟩, ⟨27, true, (94889/500000)⟩, ⟨267, true, (29153/200000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 59, [16, 92, 51], ⟨29, true, (444069/1000000)⟩⟩, ⟨.polynomial 104, [6, 51, 29], ⟨34, true, (110321/200000)⟩⟩, ⟨.polynomial 121, [7, 51, 56], ⟨35, true, (148937/250000)⟩⟩, ⟨.polynomial 122, [18, 98, 50], ⟨13, true, (116411/250000)⟩⟩, ⟨.polynomial 66, [97, 96, 28], ⟨79, true, (97483/250000)⟩⟩, ⟨.polynomial 106, [53, 51, 26], ⟨124, true, (629413/1000000)⟩⟩, ⟨.polynomial 67, [54, 13, 26], ⟨246, true, (112867/250000)⟩⟩, ⟨.polynomial 1, [93, 53, 26], ⟨125, true, (647469/1000000)⟩⟩]
def state111 : List Endpoint := [⟨125, true, (647469/1000000)⟩, ⟨246, true, (112867/250000)⟩, ⟨124, true, (629413/1000000)⟩, ⟨79, true, (97483/250000)⟩, ⟨13, true, (116411/250000)⟩, ⟨35, true, (148937/250000)⟩, ⟨34, true, (110321/200000)⟩, ⟨29, true, (444069/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 68, [94, 15, 26], ⟨256, true, (44909/100000)⟩⟩, ⟨.polynomial 72, [37, 90, 30], ⟨134, true, (600597/1000000)⟩⟩, ⟨.polynomial 107, [64, 91, 29], ⟨135, true, (632643/1000000)⟩⟩, ⟨.polynomial 74, [92, 38, 56], ⟨138, true, (486007/1000000)⟩⟩, ⟨.polynomial 128, [38, 39, 25], ⟨368, true, (199219/500000)⟩⟩, ⟨.polynomial 76, [14, 105, 12, 109, 79], ⟨26, true, (34791/250000)⟩⟩, ⟨.polynomial 3, [11, 106, 16, 110, 80], ⟨36, true, (4759/25000)⟩⟩, ⟨.polynomial 6, [113, 47, 11, 103, 82], ⟨123, true, (208439/1000000)⟩⟩]
def state112 : List Endpoint := [⟨123, true, (208439/1000000)⟩, ⟨36, true, (4759/25000)⟩, ⟨26, true, (34791/250000)⟩, ⟨368, true, (199219/500000)⟩, ⟨138, true, (486007/1000000)⟩, ⟨135, true, (632643/1000000)⟩, ⟨134, true, (600597/1000000)⟩, ⟨256, true, (44909/100000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 9, [12, 96, 18, 97, 49], ⟨37, true, (98299/500000)⟩⟩, ⟨.polynomial 132, [1, 99, 106, 7, 78], ⟨234, true, (109043/1000000)⟩⟩, ⟨.polynomial 78, [2, 71, 107, 7, 79], ⟨235, true, (131697/1000000)⟩⟩, ⟨.polynomial 109, [17, 97, 116, 101, 48], ⟨48, true, (189407/1000000)⟩⟩, ⟨.polynomial 142, [0, 97, 59, 98, 60], ⟨489, true, (116151/1000000)⟩⟩, ⟨.polynomial 10, [11, 99, 103, 100, 50], ⟨148, true, (92699/500000)⟩⟩, ⟨.polynomial 123, [103, 45, 102, 41, 31], ⟨357, true, (21191/125000)⟩⟩, ⟨.polynomial 111, [22, 55, 117, 111, 90], ⟨129, true, (131017/500000)⟩⟩]
def state113 : List Endpoint := [⟨129, true, (131017/500000)⟩, ⟨357, true, (21191/125000)⟩, ⟨148, true, (92699/500000)⟩, ⟨489, true, (116151/1000000)⟩, ⟨48, true, (189407/1000000)⟩, ⟨235, true, (131697/1000000)⟩, ⟨234, true, (109043/1000000)⟩, ⟨37, true, (98299/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨129, true, (131017/500000)⟩, ⟨357, true, (21191/125000)⟩, ⟨148, true, (92699/500000)⟩, ⟨489, true, (116151/1000000)⟩, ⟨48, true, (189407/1000000)⟩, ⟨235, true, (131697/1000000)⟩, ⟨234, true, (109043/1000000)⟩, ⟨37, true, (98299/500000)⟩, ⟨36, true, (4759/25000)⟩, ⟨26, true, (34791/250000)⟩, ⟨368, true, (199219/500000)⟩, ⟨138, true, (486007/1000000)⟩, ⟨135, true, (632643/1000000)⟩, ⟨134, true, (600597/1000000)⟩, ⟨256, true, (44909/100000)⟩, ⟨125, true, (647469/1000000)⟩, ⟨246, true, (112867/250000)⟩, ⟨124, true, (629413/1000000)⟩, ⟨79, true, (97483/250000)⟩, ⟨13, true, (116411/250000)⟩, ⟨29, true, (444069/1000000)⟩, ⟨12, true, (162459/500000)⟩, ⟨39, true, (357739/500000)⟩, ⟨789, false, (511307/1000000)⟩, ⟨578, true, (2518/15625)⟩, ⟨27, true, (94889/500000)⟩, ⟨267, true, (29153/200000)⟩, ⟨47, false, (341413/1000000)⟩, ⟨79, false, (519163/1000000)⟩, ⟨236, true, (31577/250000)⟩, ⟨356, false, (354581/500000)⟩, ⟨169, true, (9647/100000)⟩, ⟨567, true, (8413/40000)⟩, ⟨157, true, (372047/1000000)⟩, ⟨478, true, (55541/500000)⟩, ⟨579, true, (66871/250000)⟩, ⟨568, true, (23799/100000)⟩, ⟨367, true, (28907/250000)⟩, ⟨378, true, (78529/500000)⟩, ⟨347, true, (176519/1000000)⟩, ⟨139, true, (419897/1000000)⟩, ⟨89, true, (33623/62500)⟩, ⟨18, true, (91737/200000)⟩, ⟨17, true, (38199/125000)⟩, ⟨59, true, (492693/1000000)⟩, ⟨15, true, (450651/1000000)⟩, ⟨49, true, (65791/125000)⟩, ⟨359, true, (27509/100000)⟩, ⟨57, true, (28967/125000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 38, 41, 42, 43, 46, 47, 49, 50, 51, 52, 56, 58, 59, 60, 61, 62, 63, 66, 73, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 82, [77, 85, 69, 9, 17, 86, 56], ⟨46, true, (57433/500000)⟩⟩, ⟨.polynomial 124, [74, 82, 69, 8, 73, 49, 28], ⟨358, true, (155309/1000000)⟩⟩, ⟨.polynomial 20, [73, 43, 72, 44, 42, 83, 61], ⟨179, true, (236171/1000000)⟩⟩, ⟨.polynomial 22, [20, 85, 78, 49, 19, 87, 65], ⟨146, true, (134431/500000)⟩⟩, ⟨.polynomial 23, [19, 86, 79, 48, 18, 88, 66], ⟨156, true, (132929/500000)⟩⟩, ⟨.polynomial 115, [7, 10, 16, 82, 77, 20, 59], ⟨258, true, (100357/500000)⟩⟩, ⟨.polynomial 88, [92, 6, 88, 21, 50, 81, 70], ⟨569, true, (308363/1000000)⟩⟩, ⟨.polynomial 27, [47, 16, 91, 36, 29, 82, 67], ⟨269, true, (8537/40000)⟩⟩]
def state114 : List Endpoint := [⟨269, true, (8537/40000)⟩, ⟨569, true, (308363/1000000)⟩, ⟨258, true, (100357/500000)⟩, ⟨156, true, (132929/500000)⟩, ⟨146, true, (134431/500000)⟩, ⟨179, true, (236171/1000000)⟩, ⟨358, true, (155309/1000000)⟩, ⟨46, true, (57433/500000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 130, [44, 88, 18, 84, 6, 34, 38], ⟨278, true, (14423/125000)⟩⟩, ⟨.polynomial 136, [96, 20, 77, 28, 13, 21, 63], ⟨58, true, (9397/31250)⟩⟩, ⟨.polynomial 29, [44, 29, 91, 23, 14, 81, 62], ⟨47, true, (90721/500000)⟩⟩, ⟨.polynomial 125, [35, 30, 92, 23, 1, 82, 63], ⟨57, true, (234551/1000000)⟩⟩, ⟨.polynomial 33, [100, 43, 90, 97, 34, 87, 74], ⟨136, true, (182499/1000000)⟩⟩, ⟨.polynomial 34, [101, 10, 91, 56, 33, 84, 71], ⟨127, true, (183221/1000000)⟩⟩, ⟨.polynomial 139, [29, 95, 59, 5, 35, 38, 79], ⟨178, true, (14907/62500)⟩⟩, ⟨.polynomial 117, [62, 96, 59, 53, 37, 39, 76], ⟨789, true, (3974/15625)⟩⟩]
def state115 : List Endpoint := [⟨789, true, (3974/15625)⟩, ⟨178, true, (14907/62500)⟩, ⟨127, true, (183221/1000000)⟩, ⟨136, true, (182499/1000000)⟩, ⟨57, true, (234551/1000000)⟩, ⟨47, true, (90721/500000)⟩, ⟨58, true, (9397/31250)⟩, ⟨278, true, (14423/125000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 36, [41, 4, 92], ⟨25, true, (517329/1000000)⟩⟩, ⟨.polynomial 92, [26, 102, 92], ⟨12, true, (81291/250000)⟩⟩, ⟨.polynomial 37, [27, 100, 10], ⟨29, true, (445589/1000000)⟩⟩, ⟨.polynomial 93, [26, 8, 58], ⟨34, true, (554559/1000000)⟩⟩, ⟨.polynomial 118, [27, 8, 21], ⟨35, true, (600677/1000000)⟩⟩, ⟨.polynomial 38, [29, 106, 8], ⟨13, true, (465859/1000000)⟩⟩, ⟨.polynomial 143, [80, 72, 62], ⟨13, false, (319861/500000)⟩⟩, ⟨.polynomial 39, [31, 81, 105], ⟨369, false, (527259/1000000)⟩⟩]
def state116 : List Endpoint := [⟨369, false, (527259/1000000)⟩, ⟨13, false, (319861/500000)⟩, ⟨13, true, (465859/1000000)⟩, ⟨35, true, (600677/1000000)⟩, ⟨34, true, (554559/1000000)⟩, ⟨29, true, (445589/1000000)⟩, ⟨12, true, (81291/250000)⟩, ⟨25, true, (517329/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨369, false, (527259/1000000)⟩, ⟨13, false, (319861/500000)⟩, ⟨13, true, (465859/1000000)⟩, ⟨35, true, (600677/1000000)⟩, ⟨34, true, (554559/1000000)⟩, ⟨29, true, (445589/1000000)⟩, ⟨12, true, (81291/250000)⟩, ⟨25, true, (517329/1000000)⟩, ⟨789, true, (3974/15625)⟩, ⟨178, true, (14907/62500)⟩, ⟨127, true, (183221/1000000)⟩, ⟨136, true, (182499/1000000)⟩, ⟨57, true, (234551/1000000)⟩, ⟨47, true, (90721/500000)⟩, ⟨58, true, (9397/31250)⟩, ⟨278, true, (14423/125000)⟩, ⟨269, true, (8537/40000)⟩, ⟨569, true, (308363/1000000)⟩, ⟨258, true, (100357/500000)⟩, ⟨156, true, (132929/500000)⟩, ⟨146, true, (134431/500000)⟩, ⟨179, true, (236171/1000000)⟩, ⟨358, true, (155309/1000000)⟩, ⟨46, true, (57433/500000)⟩, ⟨357, true, (21191/125000)⟩, ⟨148, true, (92699/500000)⟩, ⟨489, true, (116151/1000000)⟩, ⟨234, true, (109043/1000000)⟩, ⟨37, true, (98299/500000)⟩, ⟨26, true, (34791/250000)⟩, ⟨134, true, (600597/1000000)⟩, ⟨256, true, (44909/100000)⟩, ⟨79, true, (97483/250000)⟩, ⟨39, true, (357739/500000)⟩, ⟨789, false, (511307/1000000)⟩, ⟨27, true, (94889/500000)⟩, ⟨267, true, (29153/200000)⟩, ⟨79, false, (519163/1000000)⟩, ⟨567, true, (8413/40000)⟩, ⟨157, true, (372047/1000000)⟩, ⟨579, true, (66871/250000)⟩, ⟨367, true, (28907/250000)⟩, ⟨378, true, (78529/500000)⟩, ⟨139, true, (419897/1000000)⟩, ⟨169, false, (212851/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 33, 37, 38, 42, 46, 47, 49, 50, 52, 56, 57, 59, 61, 62, 64, 73, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 40, [28, 72, 42], ⟨38, true, (6979/15625)⟩⟩, ⟨.polynomial 41, [24, 77, 21], ⟨14, true, (59591/125000)⟩⟩, ⟨.polynomial 43, [79, 78, 21], ⟨15, true, (225929/500000)⟩⟩, ⟨.polynomial 44, [80, 76, 20], ⟨59, true, (494363/1000000)⟩⟩, ⟨.polynomial 98, [28, 66, 43], ⟨135, true, (25383/40000)⟩⟩, ⟨.polynomial 126, [52, 48, 50], ⟨359, false, (343639/500000)⟩⟩, ⟨.polynomial 52, [30, 47, 44], ⟨356, true, (495481/1000000)⟩⟩, ⟨.polynomial 99, [18, 7, 51], ⟨139, false, (557611/1000000)⟩⟩]
def state117 : List Endpoint := [⟨139, false, (557611/1000000)⟩, ⟨356, true, (495481/1000000)⟩, ⟨359, false, (343639/500000)⟩, ⟨135, true, (25383/40000)⟩, ⟨59, true, (494363/1000000)⟩, ⟨15, true, (225929/500000)⟩, ⟨14, true, (59591/125000)⟩, ⟨38, true, (6979/15625)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 53, [70, 69, 29], ⟨139, true, (422171/1000000)⟩⟩, ⟨.polynomial 135, [49, 43], ⟨589, true, (4181/31250)⟩⟩, ⟨.polynomial 103, [5], ⟨345, false, (14617/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [68, 78, 23, 46, 15, 38, 75], ⟨347, true, (178107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [69, 79, 24, 47, 11, 82, 34], ⟨378, true, (39451/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [69, 79, 89, 42, 41, 84, 75], ⟨367, true, (57891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [70, 80, 90, 43, 28, 32, 73], ⟨568, true, (240121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [71, 81, 91, 44, 47, 80, 36], ⟨679, true, (205413/1000000)⟩⟩]
def state118 : List Endpoint := [⟨679, true, (205413/1000000)⟩, ⟨568, true, (240121/1000000)⟩, ⟨367, true, (57891/500000)⟩, ⟨378, true, (39451/250000)⟩, ⟨347, true, (178107/1000000)⟩, ⟨345, false, (14617/40000)⟩, ⟨589, true, (4181/31250)⟩, ⟨139, true, (422171/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [71, 31, 88, 51, 94, 84, 76], ⟨457, true, (132703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [71, 33, 90, 46, 74, 66], ⟨256, false, (594137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [70, 5, 90, 46, 16, 48, 43], ⟨147, true, (168519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [71, 6, 91, 47, 16, 14, 78], ⟨157, true, (93307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [72, 7, 92, 48, 97, 13, 5], ⟨567, true, (42391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 82, 53, 49, 35, 43, 11], ⟨578, true, (163291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [72, 39, 95, 99, 29, 27], ⟨26, true, (139793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [73, 40, 96, 100, 26, 56], ⟨36, true, (7643/40000)⟩⟩]
def state119 : List Endpoint := [⟨36, true, (7643/40000)⟩, ⟨26, true, (139793/1000000)⟩, ⟨578, true, (163291/1000000)⟩, ⟨567, true, (42391/200000)⟩, ⟨157, true, (93307/250000)⟩, ⟨147, true, (168519/500000)⟩, ⟨256, false, (594137/1000000)⟩, ⟨457, true, (132703/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨36, true, (7643/40000)⟩, ⟨26, true, (139793/1000000)⟩, ⟨578, true, (163291/1000000)⟩, ⟨567, true, (42391/200000)⟩, ⟨157, true, (93307/250000)⟩, ⟨147, true, (168519/500000)⟩, ⟨256, false, (594137/1000000)⟩, ⟨457, true, (132703/1000000)⟩, ⟨679, true, (205413/1000000)⟩, ⟨568, true, (240121/1000000)⟩, ⟨367, true, (57891/500000)⟩, ⟨378, true, (39451/250000)⟩, ⟨347, true, (178107/1000000)⟩, ⟨345, false, (14617/40000)⟩, ⟨139, true, (422171/1000000)⟩, ⟨139, false, (557611/1000000)⟩, ⟨359, false, (343639/500000)⟩, ⟨59, true, (494363/1000000)⟩, ⟨13, false, (319861/500000)⟩, ⟨13, true, (465859/1000000)⟩, ⟨29, true, (445589/1000000)⟩, ⟨12, true, (81291/250000)⟩, ⟨789, true, (3974/15625)⟩, ⟨178, true, (14907/62500)⟩, ⟨127, true, (183221/1000000)⟩, ⟨136, true, (182499/1000000)⟩, ⟨57, true, (234551/1000000)⟩, ⟨47, true, (90721/500000)⟩, ⟨278, true, (14423/125000)⟩, ⟨269, true, (8537/40000)⟩, ⟨569, true, (308363/1000000)⟩, ⟨179, true, (236171/1000000)⟩, ⟨46, true, (57433/500000)⟩, ⟨357, true, (21191/125000)⟩, ⟨148, true, (92699/500000)⟩, ⟨489, true, (116151/1000000)⟩, ⟨256, true, (44909/100000)⟩, ⟨39, true, (357739/500000)⟩, ⟨267, true, (29153/200000)⟩, ⟨79, false, (519163/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 45, 47, 48, 49, 50, 55, 57, 60, 61, 70, 71, 72, 74, 75, 76, 77, 80, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [43, 30, 61, 65, 46, 16], ⟨356, false, (354389/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [44, 31, 62, 66, 61, 3, 23], ⟨678, true, (126627/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [41, 10, 63, 64, 69, 61, 59], ⟨236, true, (126319/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,4, false⟩, [9, 6, 41, 58, 51, 69, 35], ⟨47, false, (13623/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [45, 8, 55, 37, 1, 40, 58], ⟨267, true, (913/6250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [20, 36, 55, 56, 72, 26, 25], ⟨27, true, (95263/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [21, 37, 56, 57, 25, 43], ⟨37, true, (98513/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,8, true⟩, [22, 38, 57, 58, 59, 41, 42], ⟨478, true, (112271/1000000)⟩⟩]
def state120 : List Endpoint := [⟨478, true, (112271/1000000)⟩, ⟨37, true, (98513/500000)⟩, ⟨27, true, (95263/500000)⟩, ⟨267, true, (913/6250)⟩, ⟨47, false, (13623/40000)⟩, ⟨236, true, (126319/1000000)⟩, ⟨678, true, (126627/1000000)⟩, ⟨356, false, (354389/500000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 57, [70, 18], ⟨39, true, (44727/62500)⟩⟩, ⟨.polynomial 58, [3, 35, 64], ⟨25, true, (518077/1000000)⟩⟩, ⟨.polynomial 144, [4, 70, 38], ⟨28, true, (39891/100000)⟩⟩, ⟨.polynomial 59, [12, 72, 40], ⟨29, true, (223109/500000)⟩⟩, ⟨.polynomial 104, [5, 39, 24], ⟨34, true, (22263/40000)⟩⟩, ⟨.polynomial 122, [13, 77, 38], ⟨13, true, (233287/500000)⟩⟩, ⟨.polynomial 1, [69, 38, 18], ⟨125, true, (649449/1000000)⟩⟩, ⟨.polynomial 72, [27, 66, 20], ⟨134, true, (121629/200000)⟩⟩]
def state121 : List Endpoint := [⟨134, true, (121629/200000)⟩, ⟨125, true, (649449/1000000)⟩, ⟨13, true, (233287/500000)⟩, ⟨34, true, (22263/40000)⟩, ⟨29, true, (223109/500000)⟩, ⟨28, true, (39891/100000)⟩, ⟨25, true, (518077/1000000)⟩, ⟨39, true, (44727/62500)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 107, [49, 67, 20], ⟨135, true, (158939/250000)⟩⟩, ⟨.polynomial 74, [68, 28, 40], ⟨138, true, (122329/250000)⟩⟩, ⟨.polynomial 128, [28, 29, 16], ⟨368, true, (400213/1000000)⟩⟩, ⟨.polynomial 76, [9, 80, 7, 84, 62], ⟨26, true, (139993/1000000)⟩⟩, ⟨.polynomial 6, [87, 34, 6, 77, 64], ⟨123, true, (10451/50000)⟩⟩, ⟨.polynomial 9, [7, 71, 12, 72, 36], ⟨37, true, (197171/1000000)⟩⟩, ⟨.polynomial 109, [9, 71, 88, 74, 35], ⟨48, true, (12029/62500)⟩⟩, ⟨.polynomial 145, [12, 75, 0, 81, 68], ⟨248, true, (19719/200000)⟩⟩]
def state122 : List Endpoint := [⟨248, true, (19719/200000)⟩, ⟨48, true, (12029/62500)⟩, ⟨37, true, (197171/1000000)⟩, ⟨123, true, (10451/50000)⟩, ⟨26, true, (139993/1000000)⟩, ⟨368, true, (400213/1000000)⟩, ⟨138, true, (122329/250000)⟩, ⟨135, true, (158939/250000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def kept123 : List Endpoint := [⟨248, true, (19719/200000)⟩, ⟨48, true, (12029/62500)⟩, ⟨37, true, (197171/1000000)⟩, ⟨123, true, (10451/50000)⟩, ⟨26, true, (139993/1000000)⟩, ⟨368, true, (400213/1000000)⟩, ⟨138, true, (122329/250000)⟩, ⟨135, true, (158939/250000)⟩, ⟨134, true, (121629/200000)⟩, ⟨125, true, (649449/1000000)⟩, ⟨13, true, (233287/500000)⟩, ⟨29, true, (223109/500000)⟩, ⟨39, true, (44727/62500)⟩, ⟨478, true, (112271/1000000)⟩, ⟨27, true, (95263/500000)⟩, ⟨267, true, (913/6250)⟩, ⟨47, false, (13623/40000)⟩, ⟨236, true, (126319/1000000)⟩, ⟨356, false, (354389/500000)⟩, ⟨578, true, (163291/1000000)⟩, ⟨457, true, (132703/1000000)⟩, ⟨568, true, (240121/1000000)⟩, ⟨378, true, (39451/250000)⟩, ⟨347, true, (178107/1000000)⟩, ⟨139, true, (422171/1000000)⟩, ⟨59, true, (494363/1000000)⟩, ⟨13, false, (319861/500000)⟩, ⟨57, true, (234551/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩]
theorem retainChecked123 : references state122 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 19, 20, 21, 23, 26, 31, 33, 35, 36, 38, 41, 42, 50, 64, 65, 66, 68, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90] = some kept123 := by decide +kernel

def steps123 : List Step := [⟨.polynomial 111, [11, 24, 44, 40, 31], ⟨129, true, (264399/1000000)⟩⟩, ⟨.polynomial 124, [37, 43, 34, 3, 36, 28, 17], ⟨358, true, (156617/1000000)⟩⟩, ⟨.polynomial 88, [48, 1, 45, 11, 27, 39, 34], ⟨569, true, (61937/200000)⟩⟩, ⟨.polynomial 27, [27, 7, 47, 20, 15, 40, 29], ⟨269, true, (3356/15625)⟩⟩, ⟨.polynomial 130, [25, 45, 9, 42, 2, 19, 22], ⟨278, true, (58149/500000)⟩⟩, ⟨.polynomial 136, [52, 11, 38, 15, 6, 12, 35], ⟨58, true, (19031/62500)⟩⟩, ⟨.polynomial 29, [19, 16, 48, 14, 7, 40, 34], ⟨47, true, (7353/40000)⟩⟩, ⟨.polynomial 125, [26, 17, 49, 14, 1, 41, 35], ⟨57, true, (118573/500000)⟩⟩]
def state123 : List Endpoint := [⟨57, true, (118573/500000)⟩, ⟨47, true, (7353/40000)⟩, ⟨58, true, (19031/62500)⟩, ⟨278, true, (58149/500000)⟩, ⟨269, true, (3356/15625)⟩, ⟨569, true, (61937/200000)⟩, ⟨358, true, (156617/1000000)⟩, ⟨129, true, (264399/1000000)⟩] ++ kept123
theorem checked123 : replayWithCorners facts clauses kept123 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 138, [47, 42, 28, 11, 46, 16, 37], ⟨247, true, (59039/500000)⟩⟩, ⟨.polynomial 146, [23, 2, 0], ⟨24, true, (492429/1000000)⟩⟩, ⟨.polynomial 36, [24, 2, 48], ⟨25, true, (16271/31250)⟩⟩, ⟨.polynomial 92, [15, 56, 48], ⟨12, true, (325993/1000000)⟩⟩, ⟨.polynomial 37, [16, 55, 8], ⟨29, true, (447777/1000000)⟩⟩, ⟨.polynomial 147, [27, 55, 8], ⟨28, true, (24989/62500)⟩⟩, ⟨.polynomial 93, [16, 7, 37], ⟨34, true, (559103/1000000)⟩⟩, ⟨.polynomial 40, [17, 57, 37], ⟨38, true, (17919/40000)⟩⟩]
def state124 : List Endpoint := [⟨38, true, (17919/40000)⟩, ⟨34, true, (559103/1000000)⟩, ⟨28, true, (24989/62500)⟩, ⟨29, true, (447777/1000000)⟩, ⟨12, true, (325993/1000000)⟩, ⟨25, true, (16271/31250)⟩, ⟨24, true, (492429/1000000)⟩, ⟨247, true, (59039/500000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def kept125 : List Endpoint := [⟨38, true, (17919/40000)⟩, ⟨34, true, (559103/1000000)⟩, ⟨28, true, (24989/62500)⟩, ⟨29, true, (447777/1000000)⟩, ⟨12, true, (325993/1000000)⟩, ⟨25, true, (16271/31250)⟩, ⟨24, true, (492429/1000000)⟩, ⟨569, true, (61937/200000)⟩, ⟨129, true, (264399/1000000)⟩, ⟨248, true, (19719/200000)⟩, ⟨48, true, (12029/62500)⟩, ⟨39, true, (44727/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked125 : references state124 [0, 1, 2, 3, 4, 5, 6, 13, 15, 16, 17, 28, 51, 59, 60, 62] = some kept125 := by decide +kernel

def steps125 : List Step := [⟨.polynomial 44, [15, 13, 7], ⟨59, true, (99137/200000)⟩⟩]
def state125 : List Endpoint := [⟨59, true, (99137/200000)⟩] ++ kept125
theorem checked125 : replayWithCorners facts clauses kept125 steps125 = some state125 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-24989/62500),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-492429/1000000),[])]
def factor2 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-16271/31250),[])]
def factor3 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-447777/1000000),[])]
def factor4 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-325993/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-17919/40000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-559103/1000000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-44727/62500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-12029/62500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-99137/200000),[])]
def factor10 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-19719/200000),[])]
def factor12 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-264399/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (24989/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((24989/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (492429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((492429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (16271/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((16271/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (447777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((447777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (325993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((325993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (17919/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((17919/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (559103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((559103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (44727/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((44727/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (12029/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((12029/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (99137/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((99137/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (19719/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((19719/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (264399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((264399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((85061/500000),(297807/1000000)), ((231821/500000),(283261/500000)), ((190829/250000),(34327/40000)), ((83157/125000),(34327/40000)), ((180471/250000),(34327/40000)), ((14911/20000),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((34961/40000),1), ((59099/125000),(31657/55000)), ((80643/500000),(260877/1000000)), ((227067/250000),1)]

def box0 : Box := [((85061/500000),(297807/1000000)), ((231821/500000),(283261/500000)), ((106453/200000),(34327/40000)), ((524681/1000000),(34327/40000)), ((106453/200000),(34327/40000)), ((14911/20000),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((101607/500000),(31657/55000)), ((62293/500000),(483023/1000000)), ((81547/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(85061/500000)⟩, ⟨1,3,true,(524681/1000000)⟩, ⟨2,1,true,(244223/1000000)⟩, ⟨3,1,true,(418907/1000000)⟩, ⟨3,13,true,(81547/100000)⟩, ⟨4,0,false,(297807/1000000)⟩, ⟨4,1,true,(231821/500000)⟩, ⟨4,5,true,(14911/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((85061/500000),(297807/1000000)), ((231821/500000),(283261/500000)), ((190829/250000),(34327/40000)), ((83157/125000),(34327/40000)), ((180471/250000),(34327/40000)), ((14911/20000),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((59099/125000),(31657/55000)), ((62293/500000),(260877/1000000)), ((227067/250000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(54061/100000)⟩, ⟨5,11,true,(59099/125000)⟩, ⟨6,3,true,(120457/200000)⟩, ⟨7,2,true,(190829/250000)⟩, ⟨7,13,true,(227067/250000)⟩, ⟨8,3,true,(83157/125000)⟩, ⟨9,4,true,(180471/250000)⟩, ⟨9,12,false,(260877/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨10,12,true,(33067/250000)⟩, ⟨11,10,true,(34961/40000)⟩, ⟨12,12,true,(80643/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor13.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor13 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCQS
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hkept123 := retain_endpoints hstate122 retainChecked123
  have hstate123 := replayWithCorners_sound hs hx hr hkept123 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hkept125 := retain_endpoints hstate124 retainChecked125
  have hstate125 := replayWithCorners_sound hs hx hr hkept125 checked125
  exact coordinate_false p hbox hs hstate125


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppppm
