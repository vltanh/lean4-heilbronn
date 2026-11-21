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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmmmpm

/-! The scalar contradiction of the HA/RE route Rmpmpmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpmm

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

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (3,7,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26618691821/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-26080431221/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-190484887013/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((16436327337/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-104386939671/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5034040231/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-33499886427/687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-18468593909/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((5580489499/343750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((233944877/3906250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-153742479077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨489, false, (636282967691/1000000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨128, false, (5078930479/6250000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨48, false, (46319/62500)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (12737201907/62500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (52527375491/500000000000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨34, true, (85848619981/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5501981499/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (32111138603/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((32111138603/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (41081737893/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((41081737893/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (636282967691/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((636282967691/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (46319/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((46319/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (138891/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((138891/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (93089741813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93089741813/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (388231599851/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((388231599851/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (866083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((866083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (93473540783/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((93473540783/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6165199227059/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6165199227059/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5078930479/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5078930479/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (138891/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((138891/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (823702912361/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((823702912361/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (407556237777/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((407556237777/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (2531657583/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((2531657583/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (866083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((866083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (644458422881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((644458422881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (744107/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((744107/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (644458422881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((644458422881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (46319/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((46319/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (46319/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((46319/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (329219721253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329219721253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (69390319171/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((69390319171/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8055754161/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8055754161/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (173919/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((173919/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81824496899/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81824496899/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5709921525593/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5709921525593/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (332933604979/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((332933604979/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (12737201907/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-12737201907/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (52527375491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-52527375491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (133917/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-133917/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106526459217/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106526459217/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53236519231/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53236519231/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (342730094547/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-342730094547/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (266650866693/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-266650866693/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106856983859/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106856983859/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (85848619981/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-85848619981/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5501981499/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5501981499/31250000000))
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
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [[(-1,[25, 358]), (1,[35, 258]), (-1,[58, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 5 1 8 9
def clause : Clause := [[(1,[158, 249]), (-1,[189, 245]), (-1,[589, 124]), (-1,[159, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (5,9,1,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (1,[34, 257]), (-1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 8 9 2 3 5 1
def clause : Clause := [[(-1,[235, 189]), (1,[135, 289]), (-1,[125, 389]), (-1,[123, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 6 0 2 3 4
def clause : Clause := [[(-1,[23, 456]), (-1,[234, 56]), (-1,[34, 256]), (1,[24, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 8 2 5 1 9
def clause : Clause := [[(-1,[125, 789]), (-1,[159, 278]), (-1,[129, 578]), (1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(-1,[25, 67]), (1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(1,[156, 689]), (-1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(1,[457, 68]), (-1,[578, 46]), (-1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨8,4,6,7,9⟩
def clause : Clause := [[(-1,[468, 789]), (-1,[478, 689]), (1,[489, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 6 2 4 7 8
def clause : Clause := [[(-1,[247, 568]), (-1,[478, 256]), (-1,[278, 456]), (1,[248, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (-1,[489, 256]), (-1,[289, 456]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,6,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C118.terms (by
      have h := p.upper_area.1
      norm_num [C118.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 72, 42], ⟨45, true, (145527/500000)⟩⟩, ⟨.polynomial 0, [24, 76, 73], ⟨456, false, (11811/25000)⟩⟩, ⟨.polynomial 1, [39, 36, 33], ⟨158, true, (77959/200000)⟩⟩, ⟨.polynomial 2, [86, 74, 84, 79, 29], ⟨28, true, (52029/500000)⟩⟩, ⟨.polynomial 3, [0, 74, 83, 75, 33], ⟨89, true, (305321/1000000)⟩⟩, ⟨.polynomial 4, [83, 77, 82, 80, 28], ⟨36, true, (61983/500000)⟩⟩, ⟨.polynomial 5, [81, 77, 80, 78, 29], ⟨68, true, (137429/1000000)⟩⟩, ⟨.polynomial 6, [78, 74, 77, 75, 26], ⟨15, true, (103413/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (103413/1000000)⟩, ⟨68, true, (137429/1000000)⟩, ⟨36, true, (61983/500000)⟩, ⟨89, true, (305321/1000000)⟩, ⟨28, true, (52029/500000)⟩, ⟨158, true, (77959/200000)⟩, ⟨456, false, (11811/25000)⟩, ⟨45, true, (145527/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [72, 56, 71, 60, 15], ⟨235, true, (261459/1000000)⟩⟩, ⟨.polynomial 8, [73, 56, 0, 59, 17], ⟨237, true, (13443/125000)⟩⟩, ⟨.polynomial 9, [73, 56, 72, 58, 27], ⟨138, true, (171179/1000000)⟩⟩, ⟨.polynomial 10, [75, 54, 72, 63, 18], ⟨245, true, (214937/1000000)⟩⟩, ⟨.polynomial 11, [73, 62, 72, 63, 30], ⟨147, true, (153783/1000000)⟩⟩, ⟨.polynomial 12, [94, 59, 84, 4, 39], ⟨258, true, (298177/1000000)⟩⟩, ⟨.polynomial 13, [6, 47, 85, 50, 15], ⟨59, true, (28417/250000)⟩⟩, ⟨.polynomial 14, [73, 48, 1, 51, 16], ⟨259, true, (15013/100000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (15013/100000)⟩, ⟨59, true, (28417/250000)⟩, ⟨258, true, (298177/1000000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨245, true, (214937/1000000)⟩, ⟨138, true, (171179/1000000)⟩, ⟨237, true, (13443/125000)⟩, ⟨235, true, (261459/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [77, 61, 73, 67, 32], ⟨146, true, (153783/1000000)⟩⟩, ⟨.polynomial 16, [75, 62, 74, 65, 33], ⟨156, true, (126321/1000000)⟩⟩, ⟨.polynomial 17, [81, 54, 72, 66, 31], ⟨139, true, (214143/1000000)⟩⟩, ⟨.polynomial 18, [80, 55, 73, 62, 32], ⟨149, true, (26671/250000)⟩⟩, ⟨.polynomial 19, [76, 56, 74, 57, 33], ⟨179, true, (25397/250000)⟩⟩, ⟨.polynomial 20, [76, 57, 75, 18, 34], ⟨189, true, (165253/1000000)⟩⟩, ⟨.polynomial 21, [18, 68, 93, 84, 34], ⟨38, true, (113601/1000000)⟩⟩, ⟨.polynomial 22, [0, 56, 18, 69, 43], ⟨389, true, (133573/1000000)⟩⟩]
def state2 : List Endpoint := [⟨389, true, (133573/1000000)⟩, ⟨38, true, (113601/1000000)⟩, ⟨189, true, (165253/1000000)⟩, ⟨179, true, (25397/250000)⟩, ⟨149, true, (26671/250000)⟩, ⟨139, true, (214143/1000000)⟩, ⟨156, true, (126321/1000000)⟩, ⟨146, true, (153783/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [95, 54, 19, 58, 24], ⟨78, true, (144711/1000000)⟩⟩, ⟨.polynomial 24, [88, 100, 70, 107, 82, 103, 47], ⟨236, true, (100197/1000000)⟩⟩, ⟨.polynomial 25, [61, 22, 79, 97, 10, 19, 45], ⟨256, true, (108399/1000000)⟩⟩, ⟨.polynomial 26, [5, 15, 60, 88, 63, 86, 28], ⟨249, true, (255901/1000000)⟩⟩, ⟨.polynomial 27, [62, 0, 58, 16, 61, 88, 42], ⟨579, true, (53799/500000)⟩⟩, ⟨.polynomial 28, [75, 109, 100, 3, 6, 2, 55], ⟨268, true, (123963/1000000)⟩⟩, ⟨.polynomial 29, [101, 83, 63, 110, 15, 0, 49], ⟨256, true, (29879/250000)⟩⟩, ⟨.polynomial 30, [83, 87, 74, 21, 79, 91, 38], ⟨257, true, (163699/1000000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (163699/1000000)⟩, ⟨256, true, (29879/250000)⟩, ⟨268, true, (123963/1000000)⟩, ⟨579, true, (53799/500000)⟩, ⟨249, true, (255901/1000000)⟩, ⟨256, true, (108399/1000000)⟩, ⟨236, true, (100197/1000000)⟩, ⟨78, true, (144711/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [62, 83, 10, 82, 11, 81, 38], ⟨178, true, (23931/250000)⟩⟩, ⟨.polynomial 32, [32, 78, 105, 84, 108, 81, 58], ⟨456, true, (195687/1000000)⟩⟩, ⟨.polynomial 33, [109, 15, 100, 85, 107, 79, 59], ⟨469, true, (147987/1000000)⟩⟩, ⟨.polynomial 34, [116, 73, 106, 95, 31, 76, 47], ⟨47, true, (24321/200000)⟩⟩, ⟨.polynomial 35, [0, 69, 101, 76, 109, 70, 56], ⟨479, true, (98079/1000000)⟩⟩, ⟨.polynomial 36, [101, 34, 98, 83, 100, 77, 44], ⟨258, true, (13093/40000)⟩⟩, ⟨.polynomial 37, [84, 107, 109, 83, 15, 20, 64], ⟨168, true, (1507/12500)⟩⟩, ⟨.polynomial 38, [1, 105, 110, 92, 35, 74, 68], ⟨689, true, (157179/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (157179/1000000)⟩, ⟨168, true, (1507/12500)⟩, ⟨258, true, (13093/40000)⟩, ⟨479, true, (98079/1000000)⟩, ⟨47, true, (24321/200000)⟩, ⟨469, true, (147987/1000000)⟩, ⟨456, true, (195687/1000000)⟩, ⟨178, true, (23931/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [104, 72, 91, 93, 103, 5, 55], ⟨369, true, (33699/250000)⟩⟩, ⟨.polynomial 40, [105, 8, 102, 85, 104, 79, 48], ⟨278, true, (118061/1000000)⟩⟩, ⟨.polynomial 41, [90, 72, 78, 86, 23, 76, 46], ⟨178, true, (5623/50000)⟩⟩, ⟨.polynomial 42, [120, 73, 89, 108, 20, 14, 63], ⟨379, true, (159713/1000000)⟩⟩, ⟨.polynomial 43, [108, 23, 105, 0, 107, 7, 51], ⟨279, true, (81333/500000)⟩⟩, ⟨.polynomial 44, [125, 117, 14], ⟨25, true, (76379/250000)⟩⟩, ⟨.polynomial 45, [40, 112, 5], ⟨39, true, (175881/500000)⟩⟩, ⟨.polynomial 46, [122, 119, 13], ⟨45, true, (381687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (381687/1000000)⟩, ⟨39, true, (175881/500000)⟩, ⟨25, true, (76379/250000)⟩, ⟨279, true, (81333/500000)⟩, ⟨379, true, (159713/1000000)⟩, ⟨178, true, (5623/50000)⟩, ⟨278, true, (118061/1000000)⟩, ⟨369, true, (33699/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨45, true, (381687/1000000)⟩, ⟨39, true, (175881/500000)⟩, ⟨25, true, (76379/250000)⟩, ⟨279, true, (81333/500000)⟩, ⟨379, true, (159713/1000000)⟩, ⟨178, true, (5623/50000)⟩, ⟨278, true, (118061/1000000)⟩, ⟨369, true, (33699/250000)⟩, ⟨689, true, (157179/1000000)⟩, ⟨168, true, (1507/12500)⟩, ⟨479, true, (98079/1000000)⟩, ⟨47, true, (24321/200000)⟩, ⟨469, true, (147987/1000000)⟩, ⟨456, true, (195687/1000000)⟩, ⟨257, true, (163699/1000000)⟩, ⟨256, true, (29879/250000)⟩, ⟨579, true, (53799/500000)⟩, ⟨78, true, (144711/1000000)⟩, ⟨389, true, (133573/1000000)⟩, ⟨38, true, (113601/1000000)⟩, ⟨189, true, (165253/1000000)⟩, ⟨149, true, (26671/250000)⟩, ⟨139, true, (214143/1000000)⟩, ⟨156, true, (126321/1000000)⟩, ⟨146, true, (153783/1000000)⟩, ⟨259, true, (15013/100000)⟩, ⟨59, true, (28417/250000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨138, true, (171179/1000000)⟩, ⟨237, true, (13443/125000)⟩, ⟨235, true, (261459/1000000)⟩, ⟨68, true, (137429/1000000)⟩, ⟨36, true, (61983/500000)⟩, ⟨28, true, (52029/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨489, false, (636282967691/1000000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨128, false, (5078930479/6250000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨48, false, (46319/62500)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 41, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 82, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 105, 106, 108, 109, 110, 114, 115, 117, 119, 120, 123, 125, 128, 131] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [93, 88, 12], ⟨49, true, (333987/1000000)⟩⟩, ⟨.polynomial 48, [12, 18, 69], ⟨48, true, (89829/250000)⟩⟩, ⟨.polynomial 49, [33, 90, 10], ⟨89, true, (48451/125000)⟩⟩, ⟨.polynomial 50, [32, 88, 81], ⟨234, true, (36693/125000)⟩⟩, ⟨.polynomial 51, [89, 10, 72], ⟨248, true, (304061/1000000)⟩⟩, ⟨.polynomial 52, [19, 11, 71], ⟨258, true, (9369/25000)⟩⟩, ⟨.polynomial 53, [84, 10, 16], ⟨349, true, (43849/125000)⟩⟩, ⟨.polynomial 54, [73, 23, 72], ⟨589, true, (146799/500000)⟩⟩]
def state6 : List Endpoint := [⟨589, true, (146799/500000)⟩, ⟨349, true, (43849/125000)⟩, ⟨258, true, (9369/25000)⟩, ⟨248, true, (304061/1000000)⟩, ⟨234, true, (36693/125000)⟩, ⟨89, true, (48451/125000)⟩, ⟨48, true, (89829/250000)⟩, ⟨49, true, (333987/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [4], ⟨123, true, (36693/125000)⟩⟩, ⟨.polynomial 56, [89], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [74, 25, 102, 105, 99, 92, 77], ⟨169, true, (59489/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [74, 92, 99, 106, 102, 5, 3], ⟨568, true, (3039/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 93, 100, 107, 29, 18, 77], ⟨678, true, (53377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [73, 87, 103, 45, 12, 6, 34], ⟨469, true, (174711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 88, 104, 46, 11, 32, 34], ⟨689, true, (7053/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 28, 107, 108, 13, 106], ⟨68, true, (148773/1000000)⟩⟩]
def state7 : List Endpoint := [⟨68, true, (148773/1000000)⟩, ⟨689, true, (7053/40000)⟩, ⟨469, true, (174711/1000000)⟩, ⟨678, true, (53377/500000)⟩, ⟨568, true, (3039/8000)⟩, ⟨169, true, (59489/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (36693/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 29, 108, 109, 112, 12, 46], ⟨236, true, (145119/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [75, 30, 109, 110, 50, 12, 11], ⟨268, true, (170541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [76, 31, 110, 111, 75, 90], ⟨146, false, (256419/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [77, 32, 111, 112, 74, 89], ⟨568, false, (122941/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [76, 88, 37, 31, 116, 16, 107], ⟨237, true, (132159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [74, 99, 106, 0, 105, 98, 93], ⟨157, true, (221587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [75, 100, 107, 1, 104, 44, 43], ⟨179, true, (147057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 97, 106, 6, 26, 27, 0], ⟨679, true, (30227/200000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (30227/200000)⟩, ⟨179, true, (147057/1000000)⟩, ⟨157, true, (221587/1000000)⟩, ⟨237, true, (132159/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨268, true, (170541/1000000)⟩, ⟨236, true, (145119/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [73, 92, 30, 109, 26, 24, 115], ⟨57, true, (375137/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [74, 93, 31, 110, 120, 118, 9], ⟨67, true, (101003/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [74, 49, 109, 41, 113, 101, 54], ⟨368, true, (31421/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [72, 36, 9, 110, 52, 94, 19], ⟨569, true, (7777/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [72, 17, 109, 111, 24, 107, 21], ⟨346, true, (342671/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [73, 18, 110, 112, 114, 56, 39], ⟨467, true, (12991/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [70, 96, 103, 106, 13, 45, 12], ⟨267, true, (67413/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [69, 36, 99, 58, 27, 22, 118], ⟨237, true, (148597/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (148597/1000000)⟩, ⟨267, true, (67413/500000)⟩, ⟨467, true, (12991/125000)⟩, ⟨346, true, (342671/1000000)⟩, ⟨569, true, (7777/62500)⟩, ⟨368, true, (31421/250000)⟩, ⟨67, true, (101003/1000000)⟩, ⟨57, true, (375137/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (148597/1000000)⟩, ⟨267, true, (67413/500000)⟩, ⟨467, true, (12991/125000)⟩, ⟨346, true, (342671/1000000)⟩, ⟨569, true, (7777/62500)⟩, ⟨368, true, (31421/250000)⟩, ⟨67, true, (101003/1000000)⟩, ⟨57, true, (375137/1000000)⟩, ⟨679, true, (30227/200000)⟩, ⟨179, true, (147057/1000000)⟩, ⟨157, true, (221587/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨268, true, (170541/1000000)⟩, ⟨236, true, (145119/1000000)⟩, ⟨68, true, (148773/1000000)⟩, ⟨689, true, (7053/40000)⟩, ⟨469, true, (174711/1000000)⟩, ⟨678, true, (53377/500000)⟩, ⟨568, true, (3039/8000)⟩, ⟨169, true, (59489/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, true, (146799/500000)⟩, ⟨89, true, (48451/125000)⟩, ⟨45, true, (381687/1000000)⟩, ⟨39, true, (175881/500000)⟩, ⟨25, true, (76379/250000)⟩, ⟨178, true, (5623/50000)⟩, ⟨369, true, (33699/250000)⟩, ⟨168, true, (1507/12500)⟩, ⟨479, true, (98079/1000000)⟩, ⟨47, true, (24321/200000)⟩, ⟨38, true, (113601/1000000)⟩, ⟨156, true, (126321/1000000)⟩, ⟨146, true, (153783/1000000)⟩, ⟨59, true, (28417/250000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨489, false, (636282967691/1000000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 32, 33, 34, 37, 39, 41, 42, 43, 51, 55, 56, 58, 59, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [41, 27, 68, 36, 69, 67, 22], ⟨579, true, (1077/8000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [41, 66, 31, 69, 4, 6, 29], ⟨367, true, (15873/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [42, 67, 32, 70, 36, 31, 22], ⟨167, true, (124309/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 68, 2, 69, 95, 35, 28], ⟨37, true, (13063/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [42, 69, 3, 70, 60, 39], ⟨57, false, (302569/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [43, 70, 4, 71, 94, 28], ⟨78, true, (156627/1000000)⟩⟩, ⟨.polynomial 57, [12, 24], ⟨58, true, (714607/1000000)⟩⟩, ⟨.polynomial 58, [3, 38, 85], ⟨34, true, (423613/1000000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (423613/1000000)⟩, ⟨58, true, (714607/1000000)⟩, ⟨78, true, (156627/1000000)⟩, ⟨57, false, (302569/500000)⟩, ⟨37, true, (13063/62500)⟩, ⟨167, true, (124309/1000000)⟩, ⟨367, true, (15873/100000)⟩, ⟨579, true, (1077/8000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [39, 2, 76], ⟨48, true, (11601/31250)⟩⟩, ⟨.polynomial 60, [100, 95, 26], ⟨49, true, (360711/1000000)⟩⟩, ⟨.polynomial 61, [66, 17, 76], ⟨78, false, (101721/250000)⟩⟩, ⟨.polynomial 62, [99, 26, 40], ⟨18, true, (362333/1000000)⟩⟩, ⟨.polynomial 63, [18, 98, 20], ⟨79, true, (172569/500000)⟩⟩, ⟨.polynomial 64, [28, 99, 29], ⟨89, true, (209049/500000)⟩⟩, ⟨.polynomial 65, [14, 97, 92], ⟨234, true, (334597/1000000)⟩⟩, ⟨.polynomial 66, [29, 97, 89], ⟨123, true, (331119/1000000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (331119/1000000)⟩, ⟨234, true, (334597/1000000)⟩, ⟨89, true, (209049/500000)⟩, ⟨79, true, (172569/500000)⟩, ⟨18, true, (362333/1000000)⟩, ⟨78, false, (101721/250000)⟩, ⟨49, true, (360711/1000000)⟩, ⟨48, true, (11601/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [98, 17, 13], ⟨127, true, (70427/200000)⟩⟩, ⟨.polynomial 68, [99, 30, 46], ⟨128, true, (384101/1000000)⟩⟩, ⟨.polynomial 69, [100, 99, 38], ⟨129, true, (152489/500000)⟩⟩, ⟨.polynomial 70, [97, 17, 21], ⟨346, true, (177829/500000)⟩⟩, ⟨.polynomial 1, [30, 86, 47], ⟨158, true, (427047/1000000)⟩⟩, ⟨.polynomial 71, [87, 20, 86], ⟨589, true, (513/1600)⟩⟩, ⟨.polynomial 2, [116, 15, 48, 54, 83], ⟨28, true, (7271/62500)⟩⟩, ⟨.polynomial 4, [15, 113, 115, 114, 81], ⟨36, true, (2114/15625)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (2114/15625)⟩, ⟨28, true, (7271/62500)⟩, ⟨589, true, (513/1600)⟩, ⟨158, true, (427047/1000000)⟩, ⟨346, true, (177829/500000)⟩, ⟨129, true, (152489/500000)⟩, ⟨128, true, (384101/1000000)⟩, ⟨127, true, (70427/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [115, 17, 15, 114, 82], ⟨68, true, (153367/1000000)⟩⟩, ⟨.polynomial 6, [18, 112, 60, 13, 80], ⟨15, true, (61509/500000)⟩⟩, ⟨.polynomial 7, [11, 103, 10, 106, 70], ⟨235, true, (7811/25000)⟩⟩, ⟨.polynomial 9, [11, 102, 112, 104, 80], ⟨138, true, (190721/1000000)⟩⟩, ⟨.polynomial 13, [2, 6, 21, 95, 67], ⟨59, true, (12889/100000)⟩⟩, ⟨.polynomial 72, [106, 7, 104, 96, 68], ⟨359, true, (239427/1000000)⟩⟩, ⟨.polynomial 17, [14, 97, 11, 107, 79], ⟨139, true, (47413/200000)⟩⟩, ⟨.polynomial 20, [13, 98, 12, 10, 80], ⟨189, true, (40721/200000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (40721/200000)⟩, ⟨139, true, (47413/200000)⟩, ⟨359, true, (239427/1000000)⟩, ⟨59, true, (12889/100000)⟩, ⟨138, true, (190721/1000000)⟩, ⟨235, true, (7811/25000)⟩, ⟨15, true, (61509/500000)⟩, ⟨68, true, (153367/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨189, true, (40721/200000)⟩, ⟨139, true, (47413/200000)⟩, ⟨359, true, (239427/1000000)⟩, ⟨59, true, (12889/100000)⟩, ⟨138, true, (190721/1000000)⟩, ⟨235, true, (7811/25000)⟩, ⟨68, true, (153367/1000000)⟩, ⟨36, true, (2114/15625)⟩, ⟨28, true, (7271/62500)⟩, ⟨589, true, (513/1600)⟩, ⟨346, true, (177829/500000)⟩, ⟨129, true, (152489/500000)⟩, ⟨127, true, (70427/200000)⟩, ⟨123, true, (331119/1000000)⟩, ⟨234, true, (334597/1000000)⟩, ⟨89, true, (209049/500000)⟩, ⟨79, true, (172569/500000)⟩, ⟨78, false, (101721/250000)⟩, ⟨49, true, (360711/1000000)⟩, ⟨58, true, (714607/1000000)⟩, ⟨57, false, (302569/500000)⟩, ⟨37, true, (13063/62500)⟩, ⟨237, true, (148597/1000000)⟩, ⟨569, true, (7777/62500)⟩, ⟨67, true, (101003/1000000)⟩, ⟨57, true, (375137/1000000)⟩, ⟨179, true, (147057/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨268, true, (170541/1000000)⟩, ⟨236, true, (145119/1000000)⟩, ⟨568, true, (3039/8000)⟩, ⟨169, true, (59489/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨45, true, (381687/1000000)⟩, ⟨25, true, (76379/250000)⟩, ⟨178, true, (5623/50000)⟩, ⟨156, true, (126321/1000000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 32, 36, 38, 39, 41, 43, 44, 45, 46, 51, 52, 53, 56, 58, 59, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [79, 68, 1, 72, 33], ⟨149, true, (1127/10000)⟩⟩, ⟨.polynomial 74, [26, 67, 17, 68, 18], ⟨579, true, (16463/100000)⟩⟩, ⟨.polynomial 21, [10, 77, 21, 87, 51], ⟨38, true, (120087/1000000)⟩⟩, ⟨.polynomial 22, [0, 12, 18, 78, 60], ⟨389, true, (5541/31250)⟩⟩, ⟨.polynomial 23, [23, 70, 19, 71, 44], ⟨78, true, (82013/500000)⟩⟩, ⟨.polynomial 29, [24, 86, 14, 97, 8, 34, 61], ⟨256, true, (33787/250000)⟩⟩, ⟨.polynomial 30, [86, 18, 78, 28, 83, 89, 51], ⟨257, true, (193607/1000000)⟩⟩, ⟨.polynomial 75, [91, 9, 6, 12, 18, 87, 40], ⟨249, true, (343949/1000000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (343949/1000000)⟩, ⟨257, true, (193607/1000000)⟩, ⟨256, true, (33787/250000)⟩, ⟨78, true, (82013/500000)⟩, ⟨389, true, (5541/31250)⟩, ⟨38, true, (120087/1000000)⟩, ⟨579, true, (16463/100000)⟩, ⟨149, true, (1127/10000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [42, 82, 97, 87, 98, 85, 69], ⟨456, true, (104383/500000)⟩⟩, ⟨.polynomial 76, [40, 10, 18, 83, 32, 13, 42], ⟨689, true, (99587/500000)⟩⟩, ⟨.polynomial 77, [9, 40, 21, 20, 2, 84, 62], ⟨369, true, (2829/15625)⟩⟩, ⟨.polynomial 34, [46, 80, 30, 94, 19, 82, 60], ⟨47, true, (128311/1000000)⟩⟩, ⟨.polynomial 35, [0, 21, 28, 82, 30, 79, 69], ⟨479, true, (24407/200000)⟩⟩, ⟨.polynomial 37, [88, 101, 32, 87, 10, 50, 75], ⟨168, true, (61853/500000)⟩⟩, ⟨.polynomial 78, [33, 46, 23, 102, 17, 0, 70], ⟨156, true, (29893/200000)⟩⟩, ⟨.polynomial 40, [29, 51, 99, 88, 28, 84, 60], ⟨278, true, (34067/250000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (34067/250000)⟩, ⟨156, true, (29893/200000)⟩, ⟨168, true, (61853/500000)⟩, ⟨479, true, (24407/200000)⟩, ⟨47, true, (128311/1000000)⟩, ⟨369, true, (2829/15625)⟩, ⟨689, true, (99587/500000)⟩, ⟨456, true, (104383/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [93, 82, 84, 89, 17, 83, 59], ⟨178, true, (11553/100000)⟩⟩, ⟨.polynomial 42, [108, 83, 92, 33, 14, 15, 74], ⟨379, true, (94713/500000)⟩⟩, ⟨.polynomial 44, [110, 107, 12], ⟨25, true, (80287/250000)⟩⟩, ⟨.polynomial 79, [40, 7, 97], ⟨34, true, (430319/1000000)⟩⟩, ⟨.polynomial 45, [27, 106, 9], ⟨39, true, (51169/125000)⟩⟩, ⟨.polynomial 46, [111, 110, 12], ⟨45, true, (197383/500000)⟩⟩, ⟨.polynomial 48, [10, 17, 91], ⟨48, true, (385337/1000000)⟩⟩, ⟨.polynomial 49, [29, 109, 13], ⟨89, true, (445541/1000000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (445541/1000000)⟩, ⟨48, true, (385337/1000000)⟩, ⟨45, true, (197383/500000)⟩, ⟨39, true, (51169/125000)⟩, ⟨34, true, (430319/1000000)⟩, ⟨25, true, (80287/250000)⟩, ⟨379, true, (94713/500000)⟩, ⟨178, true, (11553/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [107, 8, 93], ⟨248, true, (80567/250000)⟩⟩, ⟨.polynomial 80, [19, 107, 10], ⟨125, true, (377613/1000000)⟩⟩, ⟨.polynomial 52, [19, 10, 93], ⟨258, true, (3383/8000)⟩⟩, ⟨.polynomial 53, [105, 9, 14], ⟨349, true, (404461/1000000)⟩⟩, ⟨.polynomial 54, [95, 26, 94], ⟨589, true, (35063/100000)⟩⟩, ⟨.polynomial 81, [0, 56], ⟨569, true, (139941/1000000)⟩⟩, ⟨.polynomial 55, [44], ⟨123, true, (334597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [96, 25, 120, 123, 118, 42, 99], ⟨169, true, (61303/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (61303/500000)⟩, ⟨123, true, (334597/1000000)⟩, ⟨569, true, (139941/1000000)⟩, ⟨589, true, (35063/100000)⟩, ⟨349, true, (404461/1000000)⟩, ⟨258, true, (3383/8000)⟩, ⟨125, true, (377613/1000000)⟩, ⟨248, true, (80567/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 113, 118, 124, 123, 37, 34], ⟨356, true, (61067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [97, 114, 119, 125, 58, 26, 31], ⟨567, true, (12971/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [98, 115, 120, 126, 53, 7, 5], ⟨568, true, (26799/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [99, 116, 121, 127, 30, 19, 101], ⟨678, true, (113477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [97, 110, 124, 43, 54, 8, 35], ⟨469, true, (2978/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [98, 111, 125, 44, 53, 19, 63], ⟨679, true, (36351/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 112, 126, 45, 14, 34, 38], ⟨689, true, (221539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [98, 30, 128, 129, 19, 130], ⟨36, true, (136243/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (136243/1000000)⟩, ⟨689, true, (221539/1000000)⟩, ⟨679, true, (36351/200000)⟩, ⟨469, true, (2978/15625)⟩, ⟨678, true, (113477/1000000)⟩, ⟨568, true, (26799/62500)⟩, ⟨567, true, (12971/62500)⟩, ⟨356, true, (61067/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨36, true, (136243/1000000)⟩, ⟨689, true, (221539/1000000)⟩, ⟨679, true, (36351/200000)⟩, ⟨469, true, (2978/15625)⟩, ⟨678, true, (113477/1000000)⟩, ⟨568, true, (26799/62500)⟩, ⟨567, true, (12971/62500)⟩, ⟨356, true, (61067/200000)⟩, ⟨169, true, (61303/500000)⟩, ⟨123, true, (334597/1000000)⟩, ⟨569, true, (139941/1000000)⟩, ⟨589, true, (35063/100000)⟩, ⟨349, true, (404461/1000000)⟩, ⟨258, true, (3383/8000)⟩, ⟨125, true, (377613/1000000)⟩, ⟨248, true, (80567/250000)⟩, ⟨89, true, (445541/1000000)⟩, ⟨48, true, (385337/1000000)⟩, ⟨45, true, (197383/500000)⟩, ⟨39, true, (51169/125000)⟩, ⟨25, true, (80287/250000)⟩, ⟨178, true, (11553/100000)⟩, ⟨278, true, (34067/250000)⟩, ⟨156, true, (29893/200000)⟩, ⟨168, true, (61853/500000)⟩, ⟨47, true, (128311/1000000)⟩, ⟨369, true, (2829/15625)⟩, ⟨456, true, (104383/500000)⟩, ⟨257, true, (193607/1000000)⟩, ⟨38, true, (120087/1000000)⟩, ⟨579, true, (16463/100000)⟩, ⟨149, true, (1127/10000)⟩, ⟨139, true, (47413/200000)⟩, ⟨59, true, (12889/100000)⟩, ⟨235, true, (7811/25000)⟩, ⟨28, true, (7271/62500)⟩, ⟨129, true, (152489/500000)⟩, ⟨234, true, (334597/1000000)⟩, ⟨58, true, (714607/1000000)⟩, ⟨57, false, (302569/500000)⟩, ⟨237, true, (148597/1000000)⟩, ⟨67, true, (101003/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 28, 29, 31, 33, 37, 38, 39, 41, 43, 45, 48, 51, 54, 59, 60, 62, 64, 67, 68, 73, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 27, 96, 97, 17, 38], ⟨68, true, (155359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [67, 28, 97, 98, 101, 38, 35], ⟨236, true, (79059/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [68, 29, 98, 99, 37, 17, 15], ⟨268, true, (94359/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [42, 9, 44, 99, 75, 31], ⟨256, false, (422641/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [43, 10, 45, 100, 67, 15, 77], ⟨689, false, (6521/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [67, 90, 95, 45, 19, 89, 84], ⟨157, true, (226621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [68, 91, 96, 46, 42, 38, 37], ⟨179, true, (158393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [65, 83, 29, 97, 106, 104, 6], ⟨67, true, (25487/250000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (25487/250000)⟩, ⟨179, true, (158393/1000000)⟩, ⟨157, true, (226621/1000000)⟩, ⟨689, false, (6521/12500)⟩, ⟨256, false, (422641/1000000)⟩, ⟨268, true, (94359/500000)⟩, ⟨236, true, (79059/500000)⟩, ⟨68, true, (155359/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 16, 96, 97, 45, 94, 20], ⟨346, true, (75801/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [62, 87, 92, 94, 18, 100, 23], ⟨127, true, (47837/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 31, 86, 55, 47, 19, 102], ⟨237, true, (160979/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 84, 41, 85, 109, 40, 30], ⟨37, true, (44391/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [59, 85, 42, 86, 76, 45], ⟨57, false, (301467/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [60, 86, 43, 87, 51, 29], ⟨78, true, (21/125)⟩⟩, ⟨.polynomial 57, [6, 18], ⟨58, true, (28891/40000)⟩⟩, ⟨.polynomial 58, [3, 40, 100], ⟨34, true, (221633/500000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (221633/500000)⟩, ⟨58, true, (28891/40000)⟩, ⟨78, true, (21/125)⟩, ⟨57, false, (301467/500000)⟩, ⟨37, true, (44391/200000)⟩, ⟨237, true, (160979/1000000)⟩, ⟨127, true, (47837/125000)⟩, ⟨346, true, (75801/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [16, 112, 23], ⟨35, true, (267289/500000)⟩⟩, ⟨.polynomial 83, [17, 110, 43], ⟨39, true, (410299/1000000)⟩⟩, ⟨.polynomial 59, [43, 4, 94], ⟨48, true, (389311/1000000)⟩⟩, ⟨.polynomial 60, [116, 112, 22], ⟨49, true, (23537/62500)⟩⟩, ⟨.polynomial 84, [116, 12, 26], ⟨57, true, (100621/250000)⟩⟩, ⟨.polynomial 61, [85, 0, 95], ⟨78, false, (379537/1000000)⟩⟩, ⟨.polynomial 62, [117, 21, 46], ⟨18, true, (74413/200000)⟩⟩, ⟨.polynomial 63, [15, 116, 25], ⟨79, true, (376703/1000000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (376703/1000000)⟩, ⟨18, true, (74413/200000)⟩, ⟨78, false, (379537/1000000)⟩, ⟨57, true, (100621/250000)⟩, ⟨49, true, (23537/62500)⟩, ⟨48, true, (389311/1000000)⟩, ⟨39, true, (410299/1000000)⟩, ⟨35, true, (267289/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨79, true, (376703/1000000)⟩, ⟨18, true, (74413/200000)⟩, ⟨78, false, (379537/1000000)⟩, ⟨57, true, (100621/250000)⟩, ⟨49, true, (23537/62500)⟩, ⟨48, true, (389311/1000000)⟩, ⟨39, true, (410299/1000000)⟩, ⟨35, true, (267289/500000)⟩, ⟨34, true, (221633/500000)⟩, ⟨58, true, (28891/40000)⟩, ⟨57, false, (301467/500000)⟩, ⟨37, true, (44391/200000)⟩, ⟨237, true, (160979/1000000)⟩, ⟨127, true, (47837/125000)⟩, ⟨346, true, (75801/200000)⟩, ⟨67, true, (25487/250000)⟩, ⟨179, true, (158393/1000000)⟩, ⟨157, true, (226621/1000000)⟩, ⟨689, false, (6521/12500)⟩, ⟨256, false, (422641/1000000)⟩, ⟨268, true, (94359/500000)⟩, ⟨236, true, (79059/500000)⟩, ⟨68, true, (155359/1000000)⟩, ⟨689, true, (221539/1000000)⟩, ⟨568, true, (26799/62500)⟩, ⟨356, true, (61067/200000)⟩, ⟨169, true, (61303/500000)⟩, ⟨569, true, (139941/1000000)⟩, ⟨589, true, (35063/100000)⟩, ⟨125, true, (377613/1000000)⟩, ⟨45, true, (197383/500000)⟩, ⟨25, true, (80287/250000)⟩, ⟨178, true, (11553/100000)⟩, ⟨156, true, (29893/200000)⟩, ⟨38, true, (120087/1000000)⟩, ⟨59, true, (12889/100000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 31, 32, 34, 35, 38, 42, 44, 45, 47, 53, 57, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [22, 85, 23], ⟨89, true, (234949/500000)⟩⟩, ⟨.polynomial 65, [13, 83, 78], ⟨234, true, (346979/1000000)⟩⟩, ⟨.polynomial 66, [23, 83, 75], ⟨123, true, (172059/500000)⟩⟩, ⟨.polynomial 69, [84, 83, 29], ⟨129, true, (154303/500000)⟩⟩, ⟨.polynomial 1, [21, 70, 36], ⟨158, true, (435151/1000000)⟩⟩, ⟨.polynomial 2, [96, 14, 36, 39, 66], ⟨28, true, (121593/1000000)⟩⟩, ⟨.polynomial 4, [14, 94, 13, 95, 64], ⟨36, true, (138113/1000000)⟩⟩, ⟨.polynomial 5, [96, 16, 12, 95, 65], ⟨68, true, (157003/1000000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (157003/1000000)⟩, ⟨36, true, (138113/1000000)⟩, ⟨28, true, (121593/1000000)⟩, ⟨158, true, (435151/1000000)⟩, ⟨129, true, (154303/500000)⟩, ⟨123, true, (172059/500000)⟩, ⟨234, true, (346979/1000000)⟩, ⟨89, true, (234949/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [17, 94, 43, 9, 63], ⟨15, true, (13157/100000)⟩⟩, ⟨.polynomial 7, [7, 85, 6, 88, 54], ⟨235, true, (162121/500000)⟩⟩, ⟨.polynomial 9, [7, 84, 94, 86, 63], ⟨138, true, (39119/200000)⟩⟩, ⟨.polynomial 13, [2, 39, 20, 78, 52], ⟨59, true, (1379/10000)⟩⟩, ⟨.polynomial 72, [88, 40, 86, 79, 53], ⟨359, true, (129439/500000)⟩⟩, ⟨.polynomial 17, [10, 80, 9, 89, 62], ⟨139, true, (240919/1000000)⟩⟩, ⟨.polynomial 73, [92, 81, 0, 85, 52], ⟨149, true, (14177/125000)⟩⟩, ⟨.polynomial 74, [18, 80, 15, 81, 17], ⟨579, true, (11933/62500)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (11933/62500)⟩, ⟨149, true, (14177/125000)⟩, ⟨139, true, (240919/1000000)⟩, ⟨359, true, (129439/500000)⟩, ⟨59, true, (1379/10000)⟩, ⟨138, true, (39119/200000)⟩, ⟨235, true, (162121/500000)⟩, ⟨15, true, (13157/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [10, 90, 25, 100, 64], ⟨38, true, (122733/1000000)⟩⟩, ⟨.polynomial 22, [0, 45, 16, 91, 73], ⟨389, true, (199007/1000000)⟩⟩, ⟨.polynomial 23, [27, 83, 17, 84, 58], ⟨78, true, (86319/500000)⟩⟩, ⟨.polynomial 29, [28, 99, 47, 109, 7, 39, 74], ⟨256, true, (35943/250000)⟩⟩, ⟨.polynomial 85, [15, 100, 48, 101, 87, 40, 39], ⟨189, true, (214433/1000000)⟩⟩, ⟨.polynomial 30, [100, 34, 92, 33, 97, 103, 66], ⟨257, true, (102683/500000)⟩⟩, ⟨.polynomial 75, [105, 9, 7, 12, 18, 101, 60], ⟨249, true, (361907/1000000)⟩⟩, ⟨.polynomial 32, [53, 96, 111, 101, 112, 99, 83], ⟨456, true, (210653/1000000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (210653/1000000)⟩, ⟨249, true, (361907/1000000)⟩, ⟨257, true, (102683/500000)⟩, ⟨189, true, (214433/1000000)⟩, ⟨256, true, (35943/250000)⟩, ⟨78, true, (86319/500000)⟩, ⟨389, true, (199007/1000000)⟩, ⟨38, true, (122733/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [48, 10, 52, 97, 51, 13, 62], ⟨689, true, (113233/500000)⟩⟩, ⟨.polynomial 77, [10, 46, 21, 39, 2, 98, 76], ⟨369, true, (24327/125000)⟩⟩, ⟨.polynomial 34, [57, 94, 35, 108, 20, 96, 74], ⟨47, true, (26307/200000)⟩⟩, ⟨.polynomial 86, [103, 109, 56, 104, 24, 97, 80], ⟨147, true, (39193/250000)⟩⟩, ⟨.polynomial 35, [1, 56, 28, 97, 32, 94, 84], ⟨479, true, (13277/100000)⟩⟩, ⟨.polynomial 37, [103, 116, 38, 102, 12, 62, 90], ⟨168, true, (128177/1000000)⟩⟩, ⟨.polynomial 78, [39, 56, 58, 117, 18, 0, 85], ⟨156, true, (158669/1000000)⟩⟩, ⟨.polynomial 87, [98, 23, 117, 55, 19, 1, 49], ⟨15, true, (13831/100000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (13831/100000)⟩, ⟨156, true, (158669/1000000)⟩, ⟨168, true, (128177/1000000)⟩, ⟨479, true, (13277/100000)⟩, ⟨147, true, (39193/250000)⟩, ⟨47, true, (26307/200000)⟩, ⟨369, true, (24327/125000)⟩, ⟨689, true, (113233/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 88, [39, 97, 20, 104, 38, 98, 34], ⟨359, true, (132659/500000)⟩⟩, ⟨.polynomial 89, [23, 65, 62, 105, 30, 99, 71], ⟨278, true, (145049/1000000)⟩⟩, ⟨.polynomial 41, [110, 99, 101, 106, 20, 100, 77], ⟨178, true, (58023/500000)⟩⟩, ⟨.polynomial 42, [42, 100, 109, 35, 18, 19, 91], ⟨379, true, (50927/250000)⟩⟩, ⟨.polynomial 44, [126, 124, 16], ⟨25, true, (82443/250000)⟩⟩, ⟨.polynomial 79, [48, 10, 114], ⟨34, true, (44649/100000)⟩⟩, ⟨.polynomial 90, [31, 126, 63], ⟨35, true, (8382/15625)⟩⟩, ⟨.polynomial 45, [32, 124, 13], ⟨39, true, (425729/1000000)⟩⟩]
def state26 : List Endpoint := [⟨39, true, (425729/1000000)⟩, ⟨35, true, (8382/15625)⟩, ⟨34, true, (44649/100000)⟩, ⟨25, true, (82443/250000)⟩, ⟨379, true, (50927/250000)⟩, ⟨178, true, (58023/500000)⟩, ⟨278, true, (145049/1000000)⟩, ⟨359, true, (132659/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨39, true, (425729/1000000)⟩, ⟨35, true, (8382/15625)⟩, ⟨34, true, (44649/100000)⟩, ⟨25, true, (82443/250000)⟩, ⟨379, true, (50927/250000)⟩, ⟨178, true, (58023/500000)⟩, ⟨278, true, (145049/1000000)⟩, ⟨359, true, (132659/500000)⟩, ⟨15, true, (13831/100000)⟩, ⟨156, true, (158669/1000000)⟩, ⟨479, true, (13277/100000)⟩, ⟨147, true, (39193/250000)⟩, ⟨47, true, (26307/200000)⟩, ⟨369, true, (24327/125000)⟩, ⟨689, true, (113233/500000)⟩, ⟨456, true, (210653/1000000)⟩, ⟨257, true, (102683/500000)⟩, ⟨189, true, (214433/1000000)⟩, ⟨256, true, (35943/250000)⟩, ⟨78, true, (86319/500000)⟩, ⟨389, true, (199007/1000000)⟩, ⟨38, true, (122733/1000000)⟩, ⟨579, true, (11933/62500)⟩, ⟨149, true, (14177/125000)⟩, ⟨139, true, (240919/1000000)⟩, ⟨59, true, (1379/10000)⟩, ⟨235, true, (162121/500000)⟩, ⟨68, true, (157003/1000000)⟩, ⟨36, true, (138113/1000000)⟩, ⟨28, true, (121593/1000000)⟩, ⟨129, true, (154303/500000)⟩, ⟨234, true, (346979/1000000)⟩, ⟨79, true, (376703/1000000)⟩, ⟨57, true, (100621/250000)⟩, ⟨49, true, (23537/62500)⟩, ⟨58, true, (28891/40000)⟩, ⟨57, false, (301467/500000)⟩, ⟨237, true, (160979/1000000)⟩, ⟨67, true, (25487/250000)⟩, ⟨179, true, (158393/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 36, 38, 40, 43, 44, 49, 50, 52, 55, 56, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [92, 91, 15], ⟨45, true, (396653/1000000)⟩⟩, ⟨.polynomial 48, [13, 20, 73], ⟨48, true, (397173/1000000)⟩⟩, ⟨.polynomial 49, [29, 90, 16], ⟨89, true, (476469/1000000)⟩⟩, ⟨.polynomial 51, [88, 9, 75], ⟨248, true, (331049/1000000)⟩⟩, ⟨.polynomial 80, [22, 88, 13], ⟨125, true, (395441/1000000)⟩⟩, ⟨.polynomial 52, [21, 11, 75], ⟨258, true, (88683/200000)⟩⟩, ⟨.polynomial 53, [86, 10, 16], ⟨349, true, (214739/500000)⟩⟩, ⟨.polynomial 91, [79, 17, 76], ⟨489, true, (31877/100000)⟩⟩]
def state27 : List Endpoint := [⟨489, true, (31877/100000)⟩, ⟨349, true, (214739/500000)⟩, ⟨258, true, (88683/200000)⟩, ⟨125, true, (395441/1000000)⟩, ⟨248, true, (331049/1000000)⟩, ⟨89, true, (476469/1000000)⟩, ⟨48, true, (397173/1000000)⟩, ⟨45, true, (396653/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [78, 30, 77], ⟨589, true, (11779/31250)⟩⟩, ⟨.polynomial 55, [40], ⟨123, true, (346979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [78, 28, 101, 103, 99, 40, 81], ⟨169, true, (123113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 94, 99, 104, 12, 37, 18], ⟨356, true, (324451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [79, 95, 100, 105, 10, 8, 4], ⟨468, true, (41877/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 96, 101, 106, 46, 29, 35], ⟨567, true, (231417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [81, 97, 102, 107, 49, 8, 5], ⟨568, true, (56339/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [82, 98, 103, 108, 34, 21, 84], ⟨678, true, (116593/1000000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (116593/1000000)⟩, ⟨568, true, (56339/125000)⟩, ⟨567, true, (231417/1000000)⟩, ⟨468, true, (41877/125000)⟩, ⟨356, true, (324451/1000000)⟩, ⟨169, true, (123113/1000000)⟩, ⟨123, true, (346979/1000000)⟩, ⟨589, true, (11779/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [80, 92, 106, 44, 50, 9, 39], ⟨469, true, (197003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 93, 107, 45, 49, 21, 56], ⟨679, true, (39287/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 94, 108, 46, 15, 38, 35], ⟨689, true, (15147/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [81, 34, 110, 111, 21, 20], ⟨36, true, (138833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [82, 35, 111, 112, 18, 55], ⟨68, true, (79057/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [83, 36, 112, 113, 115, 52, 47], ⟨236, true, (80767/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [84, 37, 113, 114, 51, 18, 16], ⟨268, true, (24579/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [59, 9, 61, 114, 91, 39], ⟨256, false, (83779/200000)⟩⟩]
def state29 : List Endpoint := [⟨256, false, (83779/200000)⟩, ⟨268, true, (24579/125000)⟩, ⟨236, true, (80767/500000)⟩, ⟨68, true, (79057/500000)⟩, ⟨36, true, (138833/1000000)⟩, ⟨689, true, (15147/62500)⟩, ⟨679, true, (39287/200000)⟩, ⟨469, true, (197003/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [60, 10, 62, 115, 83, 15, 93], ⟨689, false, (514021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [85, 10, 4, 116, 85], ⟨68, false, (331309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [86, 11, 5, 117, 25, 99], ⟨456, true, (42839/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [85, 107, 112, 64, 22, 106, 101], ⟨157, true, (114597/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [86, 108, 113, 65, 58, 52, 51], ⟨179, true, (79991/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [83, 101, 35, 114, 122, 121, 8], ⟨67, true, (102343/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [80, 19, 113, 114, 61, 111, 23], ⟨346, true, (391429/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [77, 36, 103, 42, 62, 21, 118], ⟨237, true, (1029/6250)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (1029/6250)⟩, ⟨346, true, (391429/1000000)⟩, ⟨67, true, (102343/1000000)⟩, ⟨179, true, (79991/500000)⟩, ⟨157, true, (114597/500000)⟩, ⟨456, true, (42839/200000)⟩, ⟨68, false, (331309/1000000)⟩, ⟨689, false, (514021/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨237, true, (1029/6250)⟩, ⟨346, true, (391429/1000000)⟩, ⟨67, true, (102343/1000000)⟩, ⟨179, true, (79991/500000)⟩, ⟨157, true, (114597/500000)⟩, ⟨456, true, (42839/200000)⟩, ⟨68, false, (331309/1000000)⟩, ⟨689, false, (514021/1000000)⟩, ⟨256, false, (83779/200000)⟩, ⟨268, true, (24579/125000)⟩, ⟨236, true, (80767/500000)⟩, ⟨68, true, (79057/500000)⟩, ⟨36, true, (138833/1000000)⟩, ⟨689, true, (15147/62500)⟩, ⟨679, true, (39287/200000)⟩, ⟨469, true, (197003/1000000)⟩, ⟨678, true, (116593/1000000)⟩, ⟨568, true, (56339/125000)⟩, ⟨567, true, (231417/1000000)⟩, ⟨468, true, (41877/125000)⟩, ⟨356, true, (324451/1000000)⟩, ⟨169, true, (123113/1000000)⟩, ⟨589, true, (11779/31250)⟩, ⟨125, true, (395441/1000000)⟩, ⟨89, true, (476469/1000000)⟩, ⟨39, true, (425729/1000000)⟩, ⟨35, true, (8382/15625)⟩, ⟨25, true, (82443/250000)⟩, ⟨178, true, (58023/500000)⟩, ⟨15, true, (13831/100000)⟩, ⟨156, true, (158669/1000000)⟩, ⟨47, true, (26307/200000)⟩, ⟨369, true, (24327/125000)⟩, ⟨38, true, (122733/1000000)⟩, ⟨579, true, (11933/62500)⟩, ⟨59, true, (1379/10000)⟩, ⟨58, true, (28891/40000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 29, 32, 33, 35, 37, 40, 41, 44, 45, 53, 54, 57, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 66, 34, 67, 26, 33, 25], ⟨37, true, (226519/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [42, 67, 35, 68, 58, 36], ⟨57, false, (601629/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [43, 68, 36, 69, 38, 26], ⟨78, true, (173589/1000000)⟩⟩, ⟨.polynomial 57, [5, 19], ⟨58, true, (362893/500000)⟩⟩, ⟨.polynomial 58, [3, 35, 81], ⟨34, true, (225527/500000)⟩⟩, ⟨.polynomial 82, [17, 93, 25], ⟨35, true, (139071/250000)⟩⟩, ⟨.polynomial 83, [18, 91, 38], ⟨39, true, (426449/1000000)⟩⟩, ⟨.polynomial 0, [96, 95, 12], ⟨45, true, (80039/200000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (80039/200000)⟩, ⟨39, true, (426449/1000000)⟩, ⟨35, true, (139071/250000)⟩, ⟨34, true, (225527/500000)⟩, ⟨58, true, (362893/500000)⟩, ⟨78, true, (173589/1000000)⟩, ⟨57, false, (601629/1000000)⟩, ⟨37, true, (226519/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [39, 5, 77], ⟨48, true, (99531/250000)⟩⟩, ⟨.polynomial 60, [98, 94, 24], ⟨49, true, (383003/1000000)⟩⟩, ⟨.polynomial 84, [98, 12, 28], ⟨57, true, (10669/25000)⟩⟩, ⟨.polynomial 61, [68, 0, 78], ⟨78, false, (355261/1000000)⟩⟩, ⟨.polynomial 63, [14, 97, 26], ⟨79, true, (195889/500000)⟩⟩, ⟨.polynomial 64, [24, 98, 26], ⟨89, true, (246733/500000)⟩⟩, ⟨.polynomial 65, [14, 96, 91], ⟨234, true, (4383/12500)⟩⟩, ⟨.polynomial 66, [25, 96, 88], ⟨123, true, (173767/500000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (173767/500000)⟩, ⟨234, true, (4383/12500)⟩, ⟨89, true, (246733/500000)⟩, ⟨79, true, (195889/500000)⟩, ⟨78, false, (355261/1000000)⟩, ⟨57, true, (10669/25000)⟩, ⟨49, true, (383003/1000000)⟩, ⟨48, true, (99531/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [97, 96, 37], ⟨129, true, (309113/1000000)⟩⟩, ⟨.polynomial 1, [21, 84, 45], ⟨158, true, (2739/6250)⟩⟩, ⟨.polynomial 92, [109, 10, 45, 13, 80], ⟨24, true, (4277/20000)⟩⟩, ⟨.polynomial 2, [110, 15, 46, 52, 81], ⟨28, true, (124163/1000000)⟩⟩, ⟨.polynomial 4, [15, 108, 14, 109, 79], ⟨36, true, (142279/1000000)⟩⟩, ⟨.polynomial 5, [110, 17, 12, 109, 80], ⟨68, true, (19843/125000)⟩⟩, ⟨.polynomial 7, [7, 98, 6, 101, 68], ⟨235, true, (163797/500000)⟩⟩, ⟨.polynomial 93, [17, 45, 58, 97, 80], ⟨359, true, (70899/250000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (70899/250000)⟩, ⟨235, true, (163797/500000)⟩, ⟨68, true, (19843/125000)⟩, ⟨36, true, (142279/1000000)⟩, ⟨28, true, (124163/1000000)⟩, ⟨24, true, (4277/20000)⟩, ⟨158, true, (2739/6250)⟩, ⟨129, true, (309113/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [53, 46, 20, 92, 66], ⟨59, true, (145601/1000000)⟩⟩, ⟨.polynomial 17, [9, 93, 8, 101, 75], ⟨139, true, (6041/25000)⟩⟩, ⟨.polynomial 73, [104, 94, 0, 97, 65], ⟨149, true, (2271/20000)⟩⟩, ⟨.polynomial 94, [116, 44, 115, 46, 33], ⟨456, true, (220557/1000000)⟩⟩, ⟨.polynomial 95, [59, 103, 17, 105, 88], ⟨457, true, (93531/1000000)⟩⟩, ⟨.polynomial 74, [18, 95, 16, 96, 17], ⟨579, true, (53569/250000)⟩⟩, ⟨.polynomial 21, [10, 104, 26, 114, 79], ⟨38, true, (31/250)⟩⟩, ⟨.polynomial 22, [0, 53, 17, 105, 88], ⟨389, true, (52689/250000)⟩⟩]
def state34 : List Endpoint := [⟨389, true, (52689/250000)⟩, ⟨38, true, (31/250)⟩, ⟨579, true, (53569/250000)⟩, ⟨457, true, (93531/1000000)⟩, ⟨456, true, (220557/1000000)⟩, ⟨149, true, (2271/20000)⟩, ⟨139, true, (6041/25000)⟩, ⟨59, true, (145601/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 23, [28, 98, 18, 99, 73], ⟨78, true, (176559/1000000)⟩⟩, ⟨.polynomial 29, [29, 113, 55, 123, 8, 42, 89], ⟨256, true, (74959/500000)⟩⟩, ⟨.polynomial 85, [16, 114, 56, 115, 102, 43, 42], ⟨189, true, (28079/125000)⟩⟩, ⟨.polynomial 75, [118, 11, 8, 12, 18, 114, 74], ⟨249, true, (15239/40000)⟩⟩, ⟨.polynomial 77, [9, 46, 19, 37, 0, 109, 88], ⟨369, true, (3153/15625)⟩⟩, ⟨.polynomial 34, [64, 106, 33, 119, 17, 8, 86], ⟨47, true, (33319/250000)⟩⟩, ⟨.polynomial 86, [114, 120, 61, 115, 22, 9, 92], ⟨147, true, (6387/40000)⟩⟩, ⟨.polynomial 96, [130, 10, 24, 28, 20, 114, 102], ⟨257, true, (108907/500000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (108907/500000)⟩, ⟨147, true, (6387/40000)⟩, ⟨47, true, (33319/250000)⟩, ⟨369, true, (3153/15625)⟩, ⟨249, true, (15239/40000)⟩, ⟨189, true, (28079/125000)⟩, ⟨256, true, (74959/500000)⟩, ⟨78, true, (176559/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨257, true, (108907/500000)⟩, ⟨147, true, (6387/40000)⟩, ⟨47, true, (33319/250000)⟩, ⟨369, true, (3153/15625)⟩, ⟨189, true, (28079/125000)⟩, ⟨256, true, (74959/500000)⟩, ⟨78, true, (176559/1000000)⟩, ⟨389, true, (52689/250000)⟩, ⟨38, true, (31/250)⟩, ⟨579, true, (53569/250000)⟩, ⟨457, true, (93531/1000000)⟩, ⟨456, true, (220557/1000000)⟩, ⟨149, true, (2271/20000)⟩, ⟨139, true, (6041/25000)⟩, ⟨59, true, (145601/1000000)⟩, ⟨235, true, (163797/500000)⟩, ⟨68, true, (19843/125000)⟩, ⟨36, true, (142279/1000000)⟩, ⟨28, true, (124163/1000000)⟩, ⟨129, true, (309113/1000000)⟩, ⟨123, true, (173767/500000)⟩, ⟨234, true, (4383/12500)⟩, ⟨79, true, (195889/500000)⟩, ⟨78, false, (355261/1000000)⟩, ⟨57, true, (10669/25000)⟩, ⟨49, true, (383003/1000000)⟩, ⟨39, true, (426449/1000000)⟩, ⟨35, true, (139071/250000)⟩, ⟨58, true, (362893/500000)⟩, ⟨57, false, (601629/1000000)⟩, ⟨37, true, (226519/1000000)⟩, ⟨237, true, (1029/6250)⟩, ⟨67, true, (102343/1000000)⟩, ⟨179, true, (79991/500000)⟩, ⟨689, false, (514021/1000000)⟩, ⟨689, true, (15147/62500)⟩, ⟨568, true, (56339/125000)⟩, ⟨356, true, (324451/1000000)⟩, ⟨169, true, (123113/1000000)⟩, ⟨589, true, (11779/31250)⟩, ⟨125, true, (395441/1000000)⟩, ⟨178, true, (58023/500000)⟩, ⟨156, true, (158669/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 33, 34, 36, 38, 39, 40, 42, 43, 47, 53, 57, 60, 61, 62, 63, 68, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [2, 39, 22, 76, 25, 73, 63], ⟨479, true, (34939/250000)⟩⟩, ⟨.polynomial 37, [81, 93, 29, 80, 9, 43, 69], ⟨168, true, (130083/1000000)⟩⟩, ⟨.polynomial 78, [30, 40, 41, 94, 16, 0, 64], ⟨156, true, (81911/500000)⟩⟩, ⟨.polynomial 87, [77, 19, 94, 39, 17, 1, 37], ⟨15, true, (147113/1000000)⟩⟩, ⟨.polynomial 88, [31, 76, 18, 82, 30, 77, 27], ⟨359, true, (147687/500000)⟩⟩, ⟨.polynomial 89, [20, 46, 45, 83, 25, 78, 50], ⟨278, true, (148561/1000000)⟩⟩, ⟨.polynomial 41, [88, 78, 80, 84, 19, 79, 56], ⟨178, true, (116143/1000000)⟩⟩, ⟨.polynomial 42, [34, 79, 87, 29, 15, 16, 70], ⟨379, true, (214407/1000000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (214407/1000000)⟩, ⟨178, true, (116143/1000000)⟩, ⟨278, true, (148561/1000000)⟩, ⟨359, true, (147687/500000)⟩, ⟨15, true, (147113/1000000)⟩, ⟨156, true, (81911/500000)⟩, ⟨168, true, (130083/1000000)⟩, ⟨479, true, (34939/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [103, 101, 13], ⟨25, true, (167959/500000)⟩⟩, ⟨.polynomial 79, [39, 11, 92], ⟨34, true, (90559/200000)⟩⟩, ⟨.polynomial 90, [27, 103, 47], ⟨35, true, (55973/100000)⟩⟩, ⟨.polynomial 45, [28, 101, 14], ⟨39, true, (437071/1000000)⟩⟩, ⟨.polynomial 46, [106, 105, 23], ⟨45, true, (406557/1000000)⟩⟩, ⟨.polynomial 48, [15, 19, 88], ⟨48, true, (80567/200000)⟩⟩, ⟨.polynomial 49, [30, 104, 49], ⟨89, true, (30881/62500)⟩⟩, ⟨.polynomial 51, [102, 9, 90], ⟨248, true, (334561/1000000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (334561/1000000)⟩, ⟨89, true, (30881/62500)⟩, ⟨48, true, (80567/200000)⟩, ⟨45, true, (406557/1000000)⟩, ⟨39, true, (437071/1000000)⟩, ⟨35, true, (55973/100000)⟩, ⟨34, true, (90559/200000)⟩, ⟨25, true, (167959/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 80, [21, 102, 13], ⟨125, true, (20337/50000)⟩⟩, ⟨.polynomial 52, [17, 11, 90], ⟨258, true, (147/320)⟩⟩, ⟨.polynomial 97, [101, 99, 28], ⟨345, true, (279531/1000000)⟩⟩, ⟨.polynomial 53, [102, 11, 18], ⟨349, true, (447163/1000000)⟩⟩, ⟨.polynomial 91, [95, 19, 92], ⟨489, true, (81439/250000)⟩⟩, ⟨.polynomial 54, [94, 30, 93], ⟨589, true, (100069/250000)⟩⟩, ⟨.polynomial 55, [43], ⟨123, true, (4383/12500)⟩⟩, ⟨.polynomial 56, [4], ⟨135, false, (720469/1000000)⟩⟩]
def state38 : List Endpoint := [⟨135, false, (720469/1000000)⟩, ⟨123, true, (4383/12500)⟩, ⟨589, true, (100069/250000)⟩, ⟨489, true, (81439/250000)⟩, ⟨349, true, (447163/1000000)⟩, ⟨345, true, (279531/1000000)⟩, ⟨258, true, (147/320)⟩, ⟨125, true, (20337/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [95, 29, 117, 119, 115, 43, 98], ⟨169, true, (123183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [95, 110, 115, 120, 14, 40, 20], ⟨356, true, (348509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [96, 111, 116, 121, 12, 10, 5], ⟨468, true, (341143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [97, 112, 117, 122, 51, 27, 36], ⟨567, true, (126489/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [98, 113, 118, 123, 56, 10, 6], ⟨568, true, (469183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [99, 114, 119, 124, 35, 23, 101], ⟨678, true, (29481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [97, 109, 122, 47, 52, 22, 63], ⟨679, true, (40257/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [98, 110, 123, 48, 16, 38, 35], ⟨689, true, (254707/1000000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (254707/1000000)⟩, ⟨679, true, (40257/200000)⟩, ⟨678, true, (29481/250000)⟩, ⟨568, true, (469183/1000000)⟩, ⟨567, true, (126489/500000)⟩, ⟨468, true, (341143/1000000)⟩, ⟨356, true, (348509/1000000)⟩, ⟨169, true, (123183/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [97, 43, 125, 126, 22, 21], ⟨36, true, (35753/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [98, 44, 126, 127, 19, 61], ⟨68, true, (159409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [99, 45, 127, 128, 130, 55, 49], ⟨236, true, (40631/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [100, 46, 128, 129, 53, 19, 17], ⟨268, true, (100613/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [65, 8, 68, 129, 107, 36], ⟨256, false, (415997/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [66, 9, 69, 130, 99, 15, 109], ⟨689, false, (127111/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [101, 9, 4, 131, 101], ⟨68, false, (156419/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [102, 10, 5, 132, 26, 115], ⟨456, true, (113939/500000)⟩⟩]
def state40 : List Endpoint := [⟨456, true, (113939/500000)⟩, ⟨68, false, (156419/500000)⟩, ⟨689, false, (127111/250000)⟩, ⟨256, false, (415997/1000000)⟩, ⟨268, true, (100613/500000)⟩, ⟨236, true, (40631/250000)⟩, ⟨68, true, (159409/1000000)⟩, ⟨36, true, (35753/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨456, true, (113939/500000)⟩, ⟨68, false, (156419/500000)⟩, ⟨689, false, (127111/250000)⟩, ⟨256, false, (415997/1000000)⟩, ⟨268, true, (100613/500000)⟩, ⟨236, true, (40631/250000)⟩, ⟨68, true, (159409/1000000)⟩, ⟨36, true, (35753/250000)⟩, ⟨689, true, (254707/1000000)⟩, ⟨679, true, (40257/200000)⟩, ⟨678, true, (29481/250000)⟩, ⟨568, true, (469183/1000000)⟩, ⟨567, true, (126489/500000)⟩, ⟨468, true, (341143/1000000)⟩, ⟨356, true, (348509/1000000)⟩, ⟨169, true, (123183/1000000)⟩, ⟨135, false, (720469/1000000)⟩, ⟨123, true, (4383/12500)⟩, ⟨589, true, (100069/250000)⟩, ⟨349, true, (447163/1000000)⟩, ⟨345, true, (279531/1000000)⟩, ⟨125, true, (20337/50000)⟩, ⟨89, true, (30881/62500)⟩, ⟨39, true, (437071/1000000)⟩, ⟨35, true, (55973/100000)⟩, ⟨25, true, (167959/500000)⟩, ⟨178, true, (116143/1000000)⟩, ⟨278, true, (148561/1000000)⟩, ⟨15, true, (147113/1000000)⟩, ⟨156, true, (81911/500000)⟩, ⟨147, true, (6387/40000)⟩, ⟨47, true, (33319/250000)⟩, ⟨369, true, (3153/15625)⟩, ⟨38, true, (31/250)⟩, ⟨579, true, (53569/250000)⟩, ⟨149, true, (2271/20000)⟩, ⟨139, true, (6041/25000)⟩, ⟨59, true, (145601/1000000)⟩, ⟨129, true, (309113/1000000)⟩, ⟨234, true, (4383/12500)⟩, ⟨58, true, (362893/500000)⟩, ⟨237, true, (1029/6250)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 28, 29, 31, 33, 34, 36, 37, 41, 42, 43, 48, 49, 52, 53, 54, 59, 61, 68, 71, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [59, 81, 85, 41, 21, 80, 75], ⟨157, true, (28853/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [60, 82, 86, 42, 39, 37, 36], ⟨179, true, (32051/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [57, 75, 29, 87, 95, 94, 8], ⟨67, true, (102529/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 18, 86, 87, 42, 85, 22], ⟨346, true, (39681/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [51, 30, 77, 34, 43, 21, 91], ⟨237, true, (165707/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 75, 39, 76, 29, 38, 28], ⟨37, true, (232433/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [51, 76, 40, 77, 67, 43], ⟨57, false, (300257/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [52, 77, 41, 78, 47, 29], ⟨78, true, (3533/20000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (3533/20000)⟩, ⟨57, false, (300257/500000)⟩, ⟨37, true, (232433/1000000)⟩, ⟨237, true, (165707/1000000)⟩, ⟨346, true, (39681/100000)⟩, ⟨67, true, (102529/1000000)⟩, ⟨179, true, (32051/200000)⟩, ⟨157, true, (28853/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [5, 18], ⟨58, true, (727303/1000000)⟩⟩, ⟨.polynomial 58, [3, 40, 90], ⟨34, true, (458709/1000000)⟩⟩, ⟨.polynomial 82, [17, 101, 24], ⟨35, true, (584521/1000000)⟩⟩, ⟨.polynomial 83, [18, 99, 43], ⟨39, true, (109451/250000)⟩⟩, ⟨.polynomial 0, [104, 103, 12], ⟨45, true, (206939/500000)⟩⟩, ⟨.polynomial 59, [44, 5, 86], ⟨48, true, (201463/500000)⟩⟩, ⟨.polynomial 84, [105, 11, 26], ⟨57, true, (448507/1000000)⟩⟩, ⟨.polynomial 61, [76, 0, 86], ⟨78, false, (166757/500000)⟩⟩]
def state42 : List Endpoint := [⟨78, false, (166757/500000)⟩, ⟨57, true, (448507/1000000)⟩, ⟨48, true, (201463/500000)⟩, ⟨45, true, (206939/500000)⟩, ⟨39, true, (109451/250000)⟩, ⟨35, true, (584521/1000000)⟩, ⟨34, true, (458709/1000000)⟩, ⟨58, true, (727303/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [13, 104, 25], ⟨79, true, (198407/500000)⟩⟩, ⟨.polynomial 64, [23, 105, 25], ⟨89, true, (126779/250000)⟩⟩, ⟨.polynomial 65, [13, 103, 99], ⟨234, true, (351707/1000000)⟩⟩, ⟨.polynomial 69, [103, 102, 34], ⟨129, true, (309183/1000000)⟩⟩, ⟨.polynomial 1, [19, 91, 46], ⟨158, true, (439967/1000000)⟩⟩, ⟨.polynomial 92, [115, 8, 46, 11, 87], ⟨24, true, (110729/500000)⟩⟩, ⟨.polynomial 2, [116, 13, 47, 55, 88], ⟨28, true, (62841/500000)⟩⟩, ⟨.polynomial 4, [13, 114, 12, 115, 86], ⟨36, true, (36837/250000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (36837/250000)⟩, ⟨28, true, (62841/500000)⟩, ⟨24, true, (110729/500000)⟩, ⟨158, true, (439967/1000000)⟩, ⟨129, true, (309183/1000000)⟩, ⟨234, true, (351707/1000000)⟩, ⟨89, true, (126779/250000)⟩, ⟨79, true, (198407/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 5, [116, 15, 10, 115, 87], ⟨68, true, (39909/250000)⟩⟩, ⟨.polynomial 7, [6, 105, 42, 45, 75], ⟨235, true, (164733/500000)⟩⟩, ⟨.polynomial 93, [15, 44, 63, 104, 87], ⟨359, true, (78453/250000)⟩⟩, ⟨.polynomial 13, [55, 45, 18, 99, 73], ⟨59, true, (153991/1000000)⟩⟩, ⟨.polynomial 17, [45, 100, 8, 108, 82], ⟨139, true, (6051/25000)⟩⟩, ⟨.polynomial 73, [111, 101, 0, 104, 45], ⟨149, true, (28427/250000)⟩⟩, ⟨.polynomial 94, [122, 41, 121, 43, 31], ⟨456, true, (60223/250000)⟩⟩, ⟨.polynomial 95, [62, 110, 16, 112, 95], ⟨457, true, (48733/500000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (48733/500000)⟩, ⟨456, true, (60223/250000)⟩, ⟨149, true, (28427/250000)⟩, ⟨139, true, (6051/25000)⟩, ⟨59, true, (153991/1000000)⟩, ⟨359, true, (78453/250000)⟩, ⟨235, true, (164733/500000)⟩, ⟨68, true, (39909/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨457, true, (48733/500000)⟩, ⟨456, true, (60223/250000)⟩, ⟨149, true, (28427/250000)⟩, ⟨139, true, (6051/25000)⟩, ⟨59, true, (153991/1000000)⟩, ⟨359, true, (78453/250000)⟩, ⟨235, true, (164733/500000)⟩, ⟨68, true, (39909/250000)⟩, ⟨36, true, (36837/250000)⟩, ⟨28, true, (62841/500000)⟩, ⟨24, true, (110729/500000)⟩, ⟨158, true, (439967/1000000)⟩, ⟨129, true, (309183/1000000)⟩, ⟨234, true, (351707/1000000)⟩, ⟨89, true, (126779/250000)⟩, ⟨79, true, (198407/500000)⟩, ⟨78, false, (166757/500000)⟩, ⟨57, true, (448507/1000000)⟩, ⟨39, true, (109451/250000)⟩, ⟨35, true, (584521/1000000)⟩, ⟨58, true, (727303/1000000)⟩, ⟨57, false, (300257/500000)⟩, ⟨37, true, (232433/1000000)⟩, ⟨346, true, (39681/100000)⟩, ⟨67, true, (102529/1000000)⟩, ⟨179, true, (32051/200000)⟩, ⟨689, false, (127111/250000)⟩, ⟨256, false, (415997/1000000)⟩, ⟨268, true, (100613/500000)⟩, ⟨236, true, (40631/250000)⟩, ⟨689, true, (254707/1000000)⟩, ⟨568, true, (469183/1000000)⟩, ⟨356, true, (348509/1000000)⟩, ⟨169, true, (123183/1000000)⟩, ⟨135, false, (720469/1000000)⟩, ⟨123, true, (4383/12500)⟩, ⟨589, true, (100069/250000)⟩, ⟨345, true, (279531/1000000)⟩, ⟨125, true, (20337/50000)⟩, ⟨25, true, (167959/500000)⟩, ⟨178, true, (116143/1000000)⟩, ⟨156, true, (81911/500000)⟩, ⟨47, true, (33319/250000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨359, false, (138891/200000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 25, 26, 28, 29, 30, 34, 35, 36, 37, 40, 43, 46, 47, 48, 49, 50, 52, 53, 57, 58, 61, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 98, [42, 70, 15, 73, 16], ⟨479, true, (73907/500000)⟩⟩, ⟨.polynomial 74, [18, 71, 16, 72, 17], ⟨579, true, (58929/250000)⟩⟩, ⟨.polynomial 21, [11, 80, 22, 89, 56], ⟨38, true, (62343/500000)⟩⟩, ⟨.polynomial 22, [0, 39, 17, 81, 64], ⟨389, true, (21873/100000)⟩⟩, ⟨.polynomial 23, [24, 74, 18, 75, 50], ⟨78, true, (35751/200000)⟩⟩, ⟨.polynomial 29, [25, 88, 41, 98, 9, 33, 65], ⟨256, true, (31051/200000)⟩⟩, ⟨.polynomial 85, [17, 89, 42, 90, 78, 34, 33], ⟨189, true, (23283/100000)⟩⟩, ⟨.polynomial 75, [93, 12, 9, 13, 19, 44, 41], ⟨249, true, (101061/250000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (101061/250000)⟩, ⟨189, true, (23283/100000)⟩, ⟨256, true, (31051/200000)⟩, ⟨78, true, (35751/200000)⟩, ⟨389, true, (21873/100000)⟩, ⟨38, true, (62343/500000)⟩, ⟨579, true, (58929/250000)⟩, ⟨479, true, (73907/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [10, 37, 20, 31, 0, 85, 65], ⟨369, true, (103201/500000)⟩⟩, ⟨.polynomial 34, [48, 82, 29, 94, 18, 9, 63], ⟨47, true, (67457/500000)⟩⟩, ⟨.polynomial 86, [90, 95, 48, 91, 45, 10, 69], ⟨147, true, (40833/250000)⟩⟩, ⟨.polynomial 96, [105, 11, 24, 28, 21, 90, 78], ⟨257, true, (22903/100000)⟩⟩, ⟨.polynomial 37, [90, 102, 32, 89, 9, 53, 78], ⟨168, true, (131109/1000000)⟩⟩, ⟨.polynomial 78, [33, 46, 49, 103, 17, 0, 73], ⟨156, true, (168003/1000000)⟩⟩, ⟨.polynomial 87, [86, 21, 103, 45, 18, 1, 40], ⟨15, true, (77363/500000)⟩⟩, ⟨.polynomial 88, [34, 85, 19, 91, 33, 86, 31], ⟨359, true, (164007/500000)⟩⟩]
def state46 : List Endpoint := [⟨359, true, (164007/500000)⟩, ⟨15, true, (77363/500000)⟩, ⟨156, true, (168003/1000000)⟩, ⟨168, true, (131109/1000000)⟩, ⟨257, true, (22903/100000)⟩, ⟨147, true, (40833/250000)⟩, ⟨47, true, (67457/500000)⟩, ⟨369, true, (103201/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 89, [22, 56, 54, 92, 51, 87, 50], ⟨278, true, (37719/250000)⟩⟩, ⟨.polynomial 41, [97, 87, 89, 93, 20, 88, 66], ⟨178, true, (29049/250000)⟩⟩, ⟨.polynomial 42, [37, 88, 96, 33, 15, 16, 79], ⟨379, true, (222237/1000000)⟩⟩, ⟨.polynomial 99, [25, 12, 57, 15, 54, 55, 53], ⟨289, true, (424763/1000000)⟩⟩, ⟨.polynomial 44, [113, 111, 14], ⟨25, true, (68251/200000)⟩⟩, ⟨.polynomial 79, [43, 11, 102], ⟨34, true, (460347/1000000)⟩⟩, ⟨.polynomial 90, [30, 113, 54], ⟨35, true, (588857/1000000)⟩⟩, ⟨.polynomial 45, [31, 111, 14], ⟨39, true, (1787/4000)⟩⟩]
def state47 : List Endpoint := [⟨39, true, (1787/4000)⟩, ⟨35, true, (588857/1000000)⟩, ⟨34, true, (460347/1000000)⟩, ⟨25, true, (68251/200000)⟩, ⟨289, true, (424763/1000000)⟩, ⟨379, true, (222237/1000000)⟩, ⟨178, true, (29049/250000)⟩, ⟨278, true, (37719/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [14, 19, 97], ⟨48, true, (406669/1000000)⟩⟩, ⟨.polynomial 100, [115, 32, 12], ⟨18, true, (76749/200000)⟩⟩, ⟨.polynomial 49, [33, 114, 56], ⟨89, true, (507343/1000000)⟩⟩, ⟨.polynomial 51, [112, 10, 100], ⟨248, true, (84219/250000)⟩⟩, ⟨.polynomial 80, [22, 112, 14], ⟨125, true, (208129/500000)⟩⟩, ⟨.polynomial 52, [17, 12, 100], ⟨258, true, (236453/500000)⟩⟩, ⟨.polynomial 97, [111, 109, 30], ⟨345, true, (141733/500000)⟩⟩, ⟨.polynomial 53, [112, 12, 30], ⟨349, true, (463051/1000000)⟩⟩]
def state48 : List Endpoint := [⟨349, true, (463051/1000000)⟩, ⟨345, true, (141733/500000)⟩, ⟨258, true, (236453/500000)⟩, ⟨125, true, (208129/500000)⟩, ⟨248, true, (84219/250000)⟩, ⟨89, true, (507343/1000000)⟩, ⟨18, true, (76749/200000)⟩, ⟨48, true, (406669/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨349, true, (463051/1000000)⟩, ⟨345, true, (141733/500000)⟩, ⟨258, true, (236453/500000)⟩, ⟨125, true, (208129/500000)⟩, ⟨248, true, (84219/250000)⟩, ⟨89, true, (507343/1000000)⟩, ⟨18, true, (76749/200000)⟩, ⟨48, true, (406669/1000000)⟩, ⟨39, true, (1787/4000)⟩, ⟨35, true, (588857/1000000)⟩, ⟨34, true, (460347/1000000)⟩, ⟨25, true, (68251/200000)⟩, ⟨289, true, (424763/1000000)⟩, ⟨379, true, (222237/1000000)⟩, ⟨178, true, (29049/250000)⟩, ⟨278, true, (37719/250000)⟩, ⟨359, true, (164007/500000)⟩, ⟨15, true, (77363/500000)⟩, ⟨156, true, (168003/1000000)⟩, ⟨168, true, (131109/1000000)⟩, ⟨257, true, (22903/100000)⟩, ⟨147, true, (40833/250000)⟩, ⟨47, true, (67457/500000)⟩, ⟨369, true, (103201/500000)⟩, ⟨189, true, (23283/100000)⟩, ⟨256, true, (31051/200000)⟩, ⟨78, true, (35751/200000)⟩, ⟨389, true, (21873/100000)⟩, ⟨38, true, (62343/500000)⟩, ⟨579, true, (58929/250000)⟩, ⟨479, true, (73907/500000)⟩, ⟨456, true, (60223/250000)⟩, ⟨59, true, (153991/1000000)⟩, ⟨235, true, (164733/500000)⟩, ⟨36, true, (36837/250000)⟩, ⟨28, true, (62841/500000)⟩, ⟨129, true, (309183/1000000)⟩, ⟨234, true, (351707/1000000)⟩, ⟨79, true, (198407/500000)⟩, ⟨57, true, (448507/1000000)⟩, ⟨58, true, (727303/1000000)⟩, ⟨57, false, (300257/500000)⟩, ⟨67, true, (102529/1000000)⟩, ⟨179, true, (32051/200000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 38, 40, 41, 44, 45, 47, 49, 52, 53, 56, 57, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 91, [73, 30, 70], ⟨489, true, (166907/500000)⟩⟩, ⟨.polynomial 54, [72, 30, 71], ⟨589, true, (105429/250000)⟩⟩, ⟨.polynomial 81, [0, 46], ⟨569, true, (168313/1000000)⟩⟩, ⟨.polynomial 55, [40], ⟨123, true, (351707/1000000)⟩⟩, ⟨.polynomial 56, [5], ⟨135, false, (358267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [74, 30, 96, 98, 94, 41, 77], ⟨169, true, (123193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 89, 94, 99, 15, 39, 22], ⟨356, true, (375007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [75, 90, 95, 100, 14, 11, 6], ⟨468, true, (69483/200000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (69483/200000)⟩, ⟨356, true, (375007/1000000)⟩, ⟨169, true, (123193/1000000)⟩, ⟨135, false, (358267/500000)⟩, ⟨123, true, (351707/1000000)⟩, ⟨569, true, (168313/1000000)⟩, ⟨589, true, (105429/250000)⟩, ⟨489, true, (166907/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 91, 96, 101, 47, 28, 37], ⟨567, true, (269549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [77, 92, 97, 102, 49, 11, 7], ⟨568, true, (121409/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 87, 100, 44, 48, 23, 53], ⟨679, true, (25417/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 88, 101, 45, 16, 38, 35], ⟨689, true, (131801/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [75, 43, 103, 104, 22, 21], ⟨36, true, (4631/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [76, 44, 104, 105, 20, 53], ⟨68, true, (32033/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [77, 45, 105, 106, 108, 51, 47], ⟨236, true, (162939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [78, 46, 106, 107, 50, 19, 17], ⟨268, true, (102277/500000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (102277/500000)⟩, ⟨236, true, (162939/1000000)⟩, ⟨68, true, (32033/200000)⟩, ⟨36, true, (4631/31250)⟩, ⟨689, true, (131801/500000)⟩, ⟨679, true, (25417/125000)⟩, ⟨568, true, (121409/250000)⟩, ⟨567, true, (269549/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [57, 7, 58, 107, 82, 95], ⟨356, false, (11441/20000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [58, 8, 59, 108, 77, 15, 87], ⟨689, false, (125927/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [79, 8, 4, 109, 79], ⟨68, false, (59277/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [80, 90, 45, 58, 25, 67], ⟨178, false, (272381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 91, 46, 59, 109, 92, 44], ⟨179, true, (2573/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [77, 94, 36, 106, 114, 113, 7], ⟨67, true, (102637/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 16, 105, 106, 59, 104, 22], ⟨346, true, (400159/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [72, 37, 96, 44, 60, 19, 110], ⟨237, true, (83013/500000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (83013/500000)⟩, ⟨346, true, (400159/1000000)⟩, ⟨67, true, (102637/1000000)⟩, ⟨179, true, (2573/15625)⟩, ⟨178, false, (272381/1000000)⟩, ⟨68, false, (59277/200000)⟩, ⟨689, false, (125927/250000)⟩, ⟨356, false, (11441/20000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 94, 53, 95, 33, 52, 32], ⟨37, true, (11927/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [72, 95, 54, 96, 86, 57], ⟨57, false, (599299/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 96, 55, 97, 44, 45, 20], ⟨167, true, (132587/1000000)⟩⟩, ⟨.polynomial 58, [2, 49, 108], ⟨34, true, (233227/500000)⟩⟩, ⟨.polynomial 82, [15, 119, 21], ⟨35, true, (616199/1000000)⟩⟩, ⟨.polynomial 83, [16, 117, 52], ⟨39, true, (223797/500000)⟩⟩, ⟨.polynomial 84, [121, 8, 21], ⟨57, true, (232593/500000)⟩⟩, ⟨.polynomial 101, [122, 17, 21], ⟨58, true, (738801/1000000)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (738801/1000000)⟩, ⟨57, true, (232593/500000)⟩, ⟨39, true, (223797/500000)⟩, ⟨35, true, (616199/1000000)⟩, ⟨34, true, (233227/500000)⟩, ⟨167, true, (132587/1000000)⟩, ⟨57, false, (599299/1000000)⟩, ⟨37, true, (11927/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨58, true, (738801/1000000)⟩, ⟨57, true, (232593/500000)⟩, ⟨39, true, (223797/500000)⟩, ⟨35, true, (616199/1000000)⟩, ⟨34, true, (233227/500000)⟩, ⟨167, true, (132587/1000000)⟩, ⟨57, false, (599299/1000000)⟩, ⟨37, true, (11927/50000)⟩, ⟨237, true, (83013/500000)⟩, ⟨346, true, (400159/1000000)⟩, ⟨67, true, (102637/1000000)⟩, ⟨179, true, (2573/15625)⟩, ⟨178, false, (272381/1000000)⟩, ⟨68, false, (59277/200000)⟩, ⟨689, false, (125927/250000)⟩, ⟨356, false, (11441/20000)⟩, ⟨268, true, (102277/500000)⟩, ⟨236, true, (162939/1000000)⟩, ⟨68, true, (32033/200000)⟩, ⟨689, true, (131801/500000)⟩, ⟨679, true, (25417/125000)⟩, ⟨568, true, (121409/250000)⟩, ⟨468, true, (69483/200000)⟩, ⟨356, true, (375007/1000000)⟩, ⟨169, true, (123193/1000000)⟩, ⟨135, false, (358267/500000)⟩, ⟨123, true, (351707/1000000)⟩, ⟨569, true, (168313/1000000)⟩, ⟨589, true, (105429/250000)⟩, ⟨345, true, (141733/500000)⟩, ⟨125, true, (208129/500000)⟩, ⟨25, true, (68251/200000)⟩, ⟨289, true, (424763/1000000)⟩, ⟨178, true, (29049/250000)⟩, ⟨15, true, (77363/500000)⟩, ⟨156, true, (168003/1000000)⟩, ⟨47, true, (67457/500000)⟩, ⟨38, true, (62343/500000)⟩, ⟨59, true, (153991/1000000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 35, 43, 44, 46, 49, 50, 54, 60, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [56, 1, 66], ⟨78, false, (63367/200000)⟩⟩, ⟨.polynomial 102, [86, 11, 6], ⟨17, true, (10257/31250)⟩⟩, ⟨.polynomial 63, [12, 85, 22], ⟨79, true, (398973/1000000)⟩⟩, ⟨.polynomial 64, [21, 86, 22], ⟨89, true, (516767/1000000)⟩⟩, ⟨.polynomial 65, [12, 84, 80], ⟨234, true, (176013/500000)⟩⟩, ⟨.polynomial 69, [84, 83, 29], ⟨129, true, (309193/1000000)⟩⟩, ⟨.polynomial 2, [95, 6, 37, 43, 67], ⟨28, true, (63971/500000)⟩⟩, ⟨.polynomial 4, [11, 93, 10, 94, 65], ⟨36, true, (152917/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (152917/1000000)⟩, ⟨28, true, (63971/500000)⟩, ⟨129, true, (309193/1000000)⟩, ⟨234, true, (176013/500000)⟩, ⟨89, true, (516767/1000000)⟩, ⟨79, true, (398973/1000000)⟩, ⟨17, true, (10257/31250)⟩, ⟨78, false, (63367/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 7, [3, 83, 34, 37, 54], ⟨235, true, (82901/250000)⟩⟩, ⟨.polynomial 9, [35, 82, 91, 84, 63], ⟨138, true, (4961/25000)⟩⟩, ⟨.polynomial 93, [13, 38, 48, 83, 66], ⟨359, true, (86519/250000)⟩⟩, ⟨.polynomial 13, [45, 39, 11, 78, 54], ⟨59, true, (163039/1000000)⟩⟩, ⟨.polynomial 17, [38, 79, 6, 87, 62], ⟨139, true, (30271/125000)⟩⟩, ⟨.polynomial 73, [90, 80, 0, 83, 38], ⟨149, true, (28589/250000)⟩⟩, ⟨.polynomial 94, [101, 35, 100, 36, 55], ⟨68, true, (81993/500000)⟩⟩, ⟨.polynomial 94, [102, 36, 101, 37, 28], ⟨456, true, (52279/200000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (52279/200000)⟩, ⟨68, true, (81993/500000)⟩, ⟨149, true, (28589/250000)⟩, ⟨139, true, (30271/125000)⟩, ⟨59, true, (163039/1000000)⟩, ⟨359, true, (86519/250000)⟩, ⟨138, true, (4961/25000)⟩, ⟨235, true, (82901/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [52, 90, 17, 92, 75], ⟨457, true, (20107/200000)⟩⟩, ⟨.polynomial 98, [53, 82, 14, 85, 16], ⟨479, true, (15671/100000)⟩⟩, ⟨.polynomial 103, [19, 51, 16, 84, 17], ⟨157, true, (53389/200000)⟩⟩, ⟨.polynomial 74, [20, 84, 16, 85, 18], ⟨579, true, (50731/200000)⟩⟩, ⟨.polynomial 21, [13, 93, 20, 102, 69], ⟨38, true, (126749/1000000)⟩⟩, ⟨.polynomial 22, [0, 49, 17, 94, 77], ⟨389, true, (225857/1000000)⟩⟩, ⟨.polynomial 23, [22, 87, 18, 88, 64], ⟨78, true, (90909/500000)⟩⟩, ⟨.polynomial 104, [17, 51, 55, 90, 71], ⟨189, true, (61161/250000)⟩⟩]
def state55 : List Endpoint := [⟨189, true, (61161/250000)⟩, ⟨78, true, (90909/500000)⟩, ⟨389, true, (225857/1000000)⟩, ⟨38, true, (126749/1000000)⟩, ⟨579, true, (50731/200000)⟩, ⟨157, true, (53389/200000)⟩, ⟨479, true, (15671/100000)⟩, ⟨457, true, (20107/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 105, [91, 16, 11, 110, 13, 109, 49], ⟨69, true, (24049/250000)⟩⟩, ⟨.polynomial 29, [25, 103, 53, 113, 13, 41, 80], ⟨256, true, (161457/1000000)⟩⟩, ⟨.polynomial 75, [107, 15, 12, 17, 20, 55, 51], ⟨249, true, (432819/1000000)⟩⟩, ⟨.polynomial 76, [48, 14, 55, 99, 54, 17, 52], ⟨689, true, (265479/1000000)⟩⟩, ⟨.polynomial 77, [14, 45, 22, 37, 1, 100, 80], ⟨369, true, (210847/1000000)⟩⟩, ⟨.polynomial 34, [60, 97, 29, 109, 22, 12, 78], ⟨47, true, (137559/1000000)⟩⟩, ⟨.polynomial 86, [105, 110, 60, 106, 56, 13, 84], ⟨147, true, (5191/31250)⟩⟩, ⟨.polynomial 106, [120, 15, 26, 117, 35, 5, 46], ⟨24, true, (231379/1000000)⟩⟩]
def state56 : List Endpoint := [⟨24, true, (231379/1000000)⟩, ⟨147, true, (5191/31250)⟩, ⟨47, true, (137559/1000000)⟩, ⟨369, true, (210847/1000000)⟩, ⟨689, true, (265479/1000000)⟩, ⟨249, true, (432819/1000000)⟩, ⟨256, true, (161457/1000000)⟩, ⟨69, true, (24049/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 107, [121, 53, 114, 118, 11, 6, 47], ⟨28, true, (32461/250000)⟩⟩, ⟨.polynomial 96, [122, 16, 28, 34, 1, 107, 95], ⟨257, true, (237857/1000000)⟩⟩, ⟨.polynomial 37, [107, 119, 34, 106, 13, 69, 95], ⟨168, true, (133337/1000000)⟩⟩, ⟨.polynomial 78, [35, 59, 63, 120, 23, 0, 90], ⟨156, true, (2171/12500)⟩⟩, ⟨.polynomial 87, [103, 21, 120, 57, 24, 1, 50], ⟨15, true, (81549/500000)⟩⟩, ⟨.polynomial 88, [40, 102, 25, 108, 39, 103, 36], ⟨359, true, (360109/1000000)⟩⟩, ⟨.polynomial 89, [29, 71, 68, 109, 64, 104, 63], ⟨278, true, (153449/1000000)⟩⟩, ⟨.polynomial 108, [69, 104, 106, 0, 33, 105, 51], ⟨259, true, (60017/200000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (60017/200000)⟩, ⟨278, true, (153449/1000000)⟩, ⟨359, true, (360109/1000000)⟩, ⟨15, true, (81549/500000)⟩, ⟨156, true, (2171/12500)⟩, ⟨168, true, (133337/1000000)⟩, ⟨257, true, (237857/1000000)⟩, ⟨28, true, (32461/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨259, true, (60017/200000)⟩, ⟨278, true, (153449/1000000)⟩, ⟨359, true, (360109/1000000)⟩, ⟨15, true, (81549/500000)⟩, ⟨156, true, (2171/12500)⟩, ⟨168, true, (133337/1000000)⟩, ⟨257, true, (237857/1000000)⟩, ⟨28, true, (32461/250000)⟩, ⟨147, true, (5191/31250)⟩, ⟨47, true, (137559/1000000)⟩, ⟨369, true, (210847/1000000)⟩, ⟨689, true, (265479/1000000)⟩, ⟨256, true, (161457/1000000)⟩, ⟨69, true, (24049/250000)⟩, ⟨189, true, (61161/250000)⟩, ⟨78, true, (90909/500000)⟩, ⟨389, true, (225857/1000000)⟩, ⟨38, true, (126749/1000000)⟩, ⟨579, true, (50731/200000)⟩, ⟨157, true, (53389/200000)⟩, ⟨479, true, (15671/100000)⟩, ⟨457, true, (20107/200000)⟩, ⟨456, true, (52279/200000)⟩, ⟨68, true, (81993/500000)⟩, ⟨235, true, (82901/250000)⟩, ⟨36, true, (152917/1000000)⟩, ⟨129, true, (309193/1000000)⟩, ⟨234, true, (176013/500000)⟩, ⟨79, true, (398973/1000000)⟩, ⟨57, true, (232593/500000)⟩, ⟨35, true, (616199/1000000)⟩, ⟨57, false, (599299/1000000)⟩, ⟨37, true, (11927/50000)⟩, ⟨67, true, (102637/1000000)⟩, ⟨179, true, (2573/15625)⟩, ⟨679, true, (25417/125000)⟩, ⟨568, true, (121409/250000)⟩, ⟨356, true, (375007/1000000)⟩, ⟨135, false, (358267/500000)⟩, ⟨123, true, (351707/1000000)⟩, ⟨589, true, (105429/250000)⟩, ⟨125, true, (208129/500000)⟩, ⟨568, false, (122941/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 34, 35, 37, 41, 43, 46, 47, 50, 51, 60, 61, 63, 65, 66, 68, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 108, [41, 68, 70, 1, 26, 69, 51], ⟨178, true, (1177/10000)⟩⟩, ⟨.polynomial 42, [31, 69, 77, 29, 18, 19, 60], ⟨379, true, (114723/500000)⟩⟩, ⟨.polynomial 99, [26, 16, 43, 18, 41, 42, 40], ⟨289, true, (451423/1000000)⟩⟩, ⟨.polynomial 44, [93, 91, 15], ⟨25, true, (347457/1000000)⟩⟩, ⟨.polynomial 79, [36, 13, 83], ⟨34, true, (469099/1000000)⟩⟩, ⟨.polynomial 90, [30, 93, 42], ⟨35, true, (155231/250000)⟩⟩, ⟨.polynomial 45, [31, 19, 16], ⟨39, true, (11499/25000)⟩⟩, ⟨.polynomial 48, [16, 22, 78], ⟨48, true, (412377/1000000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (412377/1000000)⟩, ⟨39, true, (11499/25000)⟩, ⟨35, true, (155231/250000)⟩, ⟨34, true, (469099/1000000)⟩, ⟨25, true, (347457/1000000)⟩, ⟨289, true, (451423/1000000)⟩, ⟨379, true, (114723/500000)⟩, ⟨178, true, (1177/10000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 109, [96, 31, 44], ⟨58, true, (371311/500000)⟩⟩, ⟨.polynomial 100, [96, 32, 14], ⟨18, true, (390323/1000000)⟩⟩, ⟨.polynomial 110, [43, 23, 45], ⟨79, true, (402169/1000000)⟩⟩, ⟨.polynomial 49, [34, 24, 22], ⟨89, true, (525661/1000000)⟩⟩, ⟨.polynomial 51, [95, 13, 83], ⟨248, true, (339449/1000000)⟩⟩, ⟨.polynomial 80, [25, 95, 17], ⟨125, true, (428137/1000000)⟩⟩, ⟨.polynomial 52, [20, 15, 83], ⟨258, true, (242153/500000)⟩⟩, ⟨.polynomial 97, [94, 92, 36], ⟨345, true, (57307/200000)⟩⟩]
def state59 : List Endpoint := [⟨345, true, (57307/200000)⟩, ⟨258, true, (242153/500000)⟩, ⟨125, true, (428137/1000000)⟩, ⟨248, true, (339449/1000000)⟩, ⟨89, true, (525661/1000000)⟩, ⟨79, true, (402169/1000000)⟩, ⟨18, true, (390323/1000000)⟩, ⟨58, true, (371311/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [95, 14, 36], ⟨349, true, (119789/250000)⟩⟩, ⟨.polynomial 91, [88, 37, 85], ⟨489, true, (34271/100000)⟩⟩, ⟨.polynomial 111, [37, 87, 17], ⟨158, true, (95529/200000)⟩⟩, ⟨.polynomial 54, [88, 37, 87], ⟨589, true, (87931/200000)⟩⟩, ⟨.polynomial 81, [0, 62], ⟨569, true, (175473/1000000)⟩⟩, ⟨.polynomial 55, [48], ⟨123, true, (176013/500000)⟩⟩, ⟨.polynomial 56, [6], ⟨135, false, (142693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [90, 35, 111, 113, 109, 49, 93], ⟨169, true, (24639/200000)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (24639/200000)⟩, ⟨135, false, (142693/200000)⟩, ⟨123, true, (176013/500000)⟩, ⟨569, true, (175473/1000000)⟩, ⟨589, true, (87931/200000)⟩, ⟨158, true, (95529/200000)⟩, ⟨489, true, (34271/100000)⟩, ⟨349, true, (119789/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 105, 37, 114, 18, 48, 26], ⟨356, true, (194273/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [91, 106, 38, 115, 17, 12, 7], ⟨468, true, (353099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 107, 39, 116, 55, 32, 44], ⟨567, true, (35177/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [93, 108, 40, 117, 18, 12, 7], ⟨568, true, (502209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 103, 115, 53, 17, 26, 62], ⟨679, true, (208291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 104, 116, 54, 17, 45, 43], ⟨689, true, (136789/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [91, 52, 118, 119, 25, 24], ⟨36, true, (76979/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [92, 53, 119, 120, 122, 58, 55], ⟨236, true, (81643/500000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (81643/500000)⟩, ⟨36, true, (76979/500000)⟩, ⟨689, true, (136789/500000)⟩, ⟨679, true, (208291/1000000)⟩, ⟨568, true, (502209/1000000)⟩, ⟨567, true, (35177/125000)⟩, ⟨468, true, (353099/1000000)⟩, ⟨356, true, (194273/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [93, 54, 120, 121, 39, 19, 17], ⟨268, true, (104757/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [64, 6, 66, 121, 97, 110], ⟨356, false, (57129/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [65, 7, 67, 122, 92, 14, 102], ⟨689, false, (499649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [94, 7, 58, 123, 94], ⟨68, false, (69953/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [95, 105, 51, 65, 39, 17], ⟨157, true, (8477/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [96, 106, 52, 66, 27, 83], ⟨178, false, (12801/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [97, 107, 53, 67, 124, 108, 52], ⟨179, true, (86809/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [93, 110, 40, 122, 129, 128, 62], ⟨67, true, (51593/500000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (51593/500000)⟩, ⟨179, true, (86809/500000)⟩, ⟨178, false, (12801/50000)⟩, ⟨157, true, (8477/31250)⟩, ⟨68, false, (69953/250000)⟩, ⟨689, false, (499649/1000000)⟩, ⟨356, false, (57129/100000)⟩, ⟨268, true, (104757/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (51593/500000)⟩, ⟨179, true, (86809/500000)⟩, ⟨178, false, (12801/50000)⟩, ⟨157, true, (8477/31250)⟩, ⟨68, false, (69953/250000)⟩, ⟨689, false, (499649/1000000)⟩, ⟨356, false, (57129/100000)⟩, ⟨268, true, (104757/500000)⟩, ⟨236, true, (81643/500000)⟩, ⟨36, true, (76979/500000)⟩, ⟨689, true, (136789/500000)⟩, ⟨679, true, (208291/1000000)⟩, ⟨568, true, (502209/1000000)⟩, ⟨567, true, (35177/125000)⟩, ⟨468, true, (353099/1000000)⟩, ⟨356, true, (194273/500000)⟩, ⟨169, true, (24639/200000)⟩, ⟨135, false, (142693/200000)⟩, ⟨123, true, (176013/500000)⟩, ⟨569, true, (175473/1000000)⟩, ⟨589, true, (87931/200000)⟩, ⟨349, true, (119789/250000)⟩, ⟨345, true, (57307/200000)⟩, ⟨125, true, (428137/1000000)⟩, ⟨39, true, (11499/25000)⟩, ⟨35, true, (155231/250000)⟩, ⟨25, true, (347457/1000000)⟩, ⟨289, true, (451423/1000000)⟩, ⟨178, true, (1177/10000)⟩, ⟨259, true, (60017/200000)⟩, ⟨359, true, (360109/1000000)⟩, ⟨15, true, (81549/500000)⟩, ⟨156, true, (2171/12500)⟩, ⟨168, true, (133337/1000000)⟩, ⟨147, true, (5191/31250)⟩, ⟨47, true, (137559/1000000)⟩, ⟨369, true, (210847/1000000)⟩, ⟨69, true, (24049/250000)⟩, ⟨38, true, (126749/1000000)⟩, ⟨579, true, (50731/200000)⟩, ⟨68, true, (81993/500000)⟩, ⟨234, true, (176013/500000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 33, 34, 36, 37, 39, 40, 42, 43, 44, 45, 48, 49, 50, 53, 57, 58, 63, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [49, 16, 80, 81, 41, 79, 21], ⟨346, true, (100761/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [47, 29, 71, 35, 42, 19, 85], ⟨237, true, (83321/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 69, 41, 70, 27, 40, 26], ⟨37, true, (123281/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [47, 70, 42, 71, 35, 36, 19], ⟨167, true, (134511/1000000)⟩⟩, ⟨.polynomial 58, [1, 39, 82], ⟨34, true, (477121/1000000)⟩⟩, ⟨.polynomial 82, [14, 92, 20], ⟨35, true, (39719/62500)⟩⟩, ⟨.polynomial 83, [15, 43, 42], ⟨39, true, (461001/1000000)⟩⟩, ⟨.polynomial 84, [94, 7, 20], ⟨57, true, (238801/500000)⟩⟩]
def state63 : List Endpoint := [⟨57, true, (238801/500000)⟩, ⟨39, true, (461001/1000000)⟩, ⟨35, true, (39719/62500)⟩, ⟨34, true, (477121/1000000)⟩, ⟨167, true, (134511/1000000)⟩, ⟨37, true, (123281/500000)⟩, ⟨237, true, (83321/500000)⟩, ⟨346, true, (100761/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 101, [95, 48, 20], ⟨58, true, (151839/200000)⟩⟩, ⟨.polynomial 61, [67, 1, 77], ⟨78, false, (304419/1000000)⟩⟩, ⟨.polynomial 102, [96, 10, 6], ⟨17, true, (330697/1000000)⟩⟩, ⟨.polynomial 63, [11, 48, 22], ⟨79, true, (407673/1000000)⟩⟩, ⟨.polynomial 64, [52, 49, 22], ⟨89, true, (1668/3125)⟩⟩, ⟨.polynomial 65, [11, 95, 91], ⟨234, true, (176321/500000)⟩⟩, ⟨.polynomial 68, [95, 21, 47], ⟨128, true, (435851/1000000)⟩⟩, ⟨.polynomial 69, [96, 95, 31], ⟨129, true, (61839/200000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (61839/200000)⟩, ⟨128, true, (435851/1000000)⟩, ⟨234, true, (176321/500000)⟩, ⟨89, true, (1668/3125)⟩, ⟨79, true, (407673/1000000)⟩, ⟨17, true, (330697/1000000)⟩, ⟨78, false, (304419/1000000)⟩, ⟨58, true, (151839/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 1, [19, 84, 44], ⟨158, true, (120491/250000)⟩⟩, ⟨.polynomial 2, [107, 8, 43, 55, 80], ⟨28, true, (131837/1000000)⟩⟩, ⟨.polynomial 4, [13, 105, 12, 106, 78], ⟨36, true, (3143/20000)⟩⟩, ⟨.polynomial 7, [5, 96, 37, 41, 67], ⟨235, true, (66667/200000)⟩⟩, ⟨.polynomial 112, [14, 89, 51, 50, 37], ⟨59, true, (82579/500000)⟩⟩, ⟨.polynomial 93, [15, 41, 0, 96, 79], ⟨359, true, (37197/100000)⟩⟩, ⟨.polynomial 13, [53, 42, 13, 91, 67], ⟨59, true, (34641/200000)⟩⟩, ⟨.polynomial 17, [41, 92, 7, 100, 75], ⟨139, true, (121103/500000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (121103/500000)⟩, ⟨59, true, (34641/200000)⟩, ⟨359, true, (37197/100000)⟩, ⟨59, true, (82579/500000)⟩, ⟨235, true, (66667/200000)⟩, ⟨36, true, (3143/20000)⟩, ⟨28, true, (131837/1000000)⟩, ⟨158, true, (120491/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 73, [103, 93, 0, 96, 41], ⟨149, true, (22971/200000)⟩⟩, ⟨.polynomial 94, [113, 37, 112, 39, 68], ⟨68, true, (168367/1000000)⟩⟩, ⟨.polynomial 94, [114, 38, 113, 40, 30], ⟨456, true, (11371/40000)⟩⟩, ⟨.polynomial 95, [62, 103, 19, 105, 88], ⟨457, true, (51529/500000)⟩⟩, ⟨.polynomial 98, [63, 95, 16, 98, 18], ⟨479, true, (20821/125000)⟩⟩, ⟨.polynomial 103, [21, 57, 18, 97, 19], ⟨157, true, (285687/1000000)⟩⟩, ⟨.polynomial 74, [22, 97, 18, 98, 20], ⟨579, true, (270451/1000000)⟩⟩, ⟨.polynomial 21, [13, 106, 22, 115, 82], ⟨38, true, (130371/1000000)⟩⟩]
def state66 : List Endpoint := [⟨38, true, (130371/1000000)⟩, ⟨579, true, (270451/1000000)⟩, ⟨157, true, (285687/1000000)⟩, ⟨479, true, (20821/125000)⟩, ⟨457, true, (51529/500000)⟩, ⟨456, true, (11371/40000)⟩, ⟨68, true, (168367/1000000)⟩, ⟨149, true, (22971/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 22, [0, 52, 19, 107, 90], ⟨389, true, (117847/500000)⟩⟩, ⟨.polynomial 23, [24, 100, 20, 101, 77], ⟨78, true, (5851/31250)⟩⟩, ⟨.polynomial 113, [118, 17, 19, 109, 85], ⟨138, true, (40409/200000)⟩⟩, ⟨.polynomial 104, [19, 55, 62, 104, 85], ⟨189, true, (256203/1000000)⟩⟩, ⟨.polynomial 105, [105, 17, 12, 123, 14, 122, 53], ⟨69, true, (50271/500000)⟩⟩, ⟨.polynomial 29, [28, 117, 57, 126, 14, 44, 94], ⟨256, true, (168889/1000000)⟩⟩, ⟨.polynomial 75, [121, 16, 13, 18, 22, 60, 55], ⟨249, true, (455877/1000000)⟩⟩, ⟨.polynomial 76, [44, 56, 59, 113, 58, 4, 51], ⟨139, false, (557817/1000000)⟩⟩]
def state67 : List Endpoint := [⟨139, false, (557817/1000000)⟩, ⟨249, true, (455877/1000000)⟩, ⟨256, true, (168889/1000000)⟩, ⟨69, true, (50271/500000)⟩, ⟨189, true, (256203/1000000)⟩, ⟨138, true, (40409/200000)⟩, ⟨78, true, (5851/31250)⟩, ⟨389, true, (117847/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨139, false, (557817/1000000)⟩, ⟨249, true, (455877/1000000)⟩, ⟨256, true, (168889/1000000)⟩, ⟨69, true, (50271/500000)⟩, ⟨189, true, (256203/1000000)⟩, ⟨138, true, (40409/200000)⟩, ⟨78, true, (5851/31250)⟩, ⟨389, true, (117847/500000)⟩, ⟨38, true, (130371/1000000)⟩, ⟨579, true, (270451/1000000)⟩, ⟨157, true, (285687/1000000)⟩, ⟨479, true, (20821/125000)⟩, ⟨457, true, (51529/500000)⟩, ⟨456, true, (11371/40000)⟩, ⟨68, true, (168367/1000000)⟩, ⟨149, true, (22971/200000)⟩, ⟨139, true, (121103/500000)⟩, ⟨59, true, (34641/200000)⟩, ⟨235, true, (66667/200000)⟩, ⟨36, true, (3143/20000)⟩, ⟨28, true, (131837/1000000)⟩, ⟨129, true, (61839/200000)⟩, ⟨234, true, (176321/500000)⟩, ⟨79, true, (407673/1000000)⟩, ⟨78, false, (304419/1000000)⟩, ⟨58, true, (151839/200000)⟩, ⟨57, true, (238801/500000)⟩, ⟨39, true, (461001/1000000)⟩, ⟨35, true, (39719/62500)⟩, ⟨34, true, (477121/1000000)⟩, ⟨37, true, (123281/500000)⟩, ⟨346, true, (100761/250000)⟩, ⟨67, true, (51593/500000)⟩, ⟨179, true, (86809/500000)⟩, ⟨178, false, (12801/50000)⟩, ⟨689, false, (499649/1000000)⟩, ⟨356, false, (57129/100000)⟩, ⟨268, true, (104757/500000)⟩, ⟨236, true, (81643/500000)⟩, ⟨679, true, (208291/1000000)⟩, ⟨568, true, (502209/1000000)⟩, ⟨356, true, (194273/500000)⟩, ⟨169, true, (24639/200000)⟩, ⟨135, false, (142693/200000)⟩, ⟨123, true, (176013/500000)⟩, ⟨569, true, (175473/1000000)⟩, ⟨589, true, (87931/200000)⟩, ⟨125, true, (428137/1000000)⟩, ⟨25, true, (347457/1000000)⟩, ⟨178, true, (1177/10000)⟩, ⟨259, true, (60017/200000)⟩, ⟨156, true, (2171/12500)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 28, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 45, 46, 47, 48, 51, 52, 55, 56, 57, 58, 59, 60, 63, 66, 68, 69, 72, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [40, 16, 46, 82, 45, 5, 43], ⟨689, true, (277489/1000000)⟩⟩, ⟨.polynomial 77, [16, 39, 22, 32, 2, 83, 64], ⟨369, true, (107247/500000)⟩⟩, ⟨.polynomial 34, [50, 81, 27, 92, 22, 14, 62], ⟨47, true, (141441/1000000)⟩⟩, ⟨.polynomial 86, [88, 93, 50, 89, 47, 15, 68], ⟨147, true, (84417/500000)⟩⟩, ⟨.polynomial 106, [102, 17, 26, 99, 33, 6, 40], ⟨24, true, (244733/1000000)⟩⟩, ⟨.polynomial 107, [103, 45, 97, 100, 13, 7, 41], ⟨28, true, (27087/200000)⟩⟩, ⟨.polynomial 96, [104, 18, 28, 32, 1, 90, 79], ⟨257, true, (245363/1000000)⟩⟩, ⟨.polynomial 37, [90, 101, 32, 89, 15, 58, 79], ⟨168, true, (137069/1000000)⟩⟩]
def state68 : List Endpoint := [⟨168, true, (137069/1000000)⟩, ⟨257, true, (245363/1000000)⟩, ⟨28, true, (27087/200000)⟩, ⟨24, true, (244733/1000000)⟩, ⟨147, true, (84417/500000)⟩, ⟨47, true, (141441/1000000)⟩, ⟨369, true, (107247/500000)⟩, ⟨689, true, (277489/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 78, [33, 50, 54, 102, 25, 0, 74], ⟨156, true, (180747/1000000)⟩⟩, ⟨.polynomial 87, [87, 23, 102, 49, 26, 1, 44], ⟨15, true, (17233/100000)⟩⟩, ⟨.polynomial 114, [88, 47, 31, 50, 60, 2, 45], ⟨125, true, (216049/500000)⟩⟩, ⟨.polynomial 88, [39, 87, 28, 92, 38, 88, 35], ⟨359, true, (48487/125000)⟩⟩, ⟨.polynomial 89, [30, 61, 1, 93, 56, 89, 55], ⟨278, true, (393/2500)⟩⟩, ⟨.polynomial 108, [2, 89, 91, 0, 34, 90, 47], ⟨259, true, (16319/50000)⟩⟩, ⟨.polynomial 108, [3, 90, 92, 1, 35, 91, 73], ⟨178, true, (30081/250000)⟩⟩, ⟨.polynomial 42, [43, 91, 98, 38, 23, 24, 82], ⟨379, true, (3716/15625)⟩⟩]
def state69 : List Endpoint := [⟨379, true, (3716/15625)⟩, ⟨178, true, (30081/250000)⟩, ⟨259, true, (16319/50000)⟩, ⟨278, true, (393/2500)⟩, ⟨359, true, (48487/125000)⟩, ⟨125, true, (216049/500000)⟩, ⟨15, true, (17233/100000)⟩, ⟨156, true, (180747/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 44, [113, 111, 18], ⟨25, true, (354889/1000000)⟩⟩, ⟨.polynomial 115, [114, 20, 105], ⟨29, true, (143271/500000)⟩⟩, ⟨.polynomial 79, [48, 15, 104], ⟨34, true, (481003/1000000)⟩⟩, ⟨.polynomial 90, [38, 114, 60], ⟨35, true, (79837/125000)⟩⟩, ⟨.polynomial 45, [39, 23, 18], ⟨39, true, (236093/500000)⟩⟩, ⟨.polynomial 46, [117, 116, 34], ⟨45, true, (18811/40000)⟩⟩, ⟨.polynomial 48, [19, 28, 101], ⟨48, true, (421673/1000000)⟩⟩, ⟨.polynomial 109, [118, 37, 63], ⟨58, true, (95447/125000)⟩⟩]
def state70 : List Endpoint := [⟨58, true, (95447/125000)⟩, ⟨48, true, (421673/1000000)⟩, ⟨45, true, (18811/40000)⟩, ⟨39, true, (236093/500000)⟩, ⟨35, true, (79837/125000)⟩, ⟨34, true, (481003/1000000)⟩, ⟨29, true, (143271/500000)⟩, ⟨25, true, (354889/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 109, [119, 91, 38], ⟨568, false, (306827/500000)⟩⟩, ⟨.polynomial 116, [92, 31, 102], ⟨57, false, (594789/1000000)⟩⟩, ⟨.polynomial 100, [120, 40, 18], ⟨18, true, (99609/250000)⟩⟩, ⟨.polynomial 110, [59, 30, 66], ⟨79, true, (412019/1000000)⟩⟩, ⟨.polynomial 49, [42, 31, 27], ⟨89, true, (273199/500000)⟩⟩, ⟨.polynomial 51, [119, 16, 108], ⟨248, true, (429/1250)⟩⟩, ⟨.polynomial 80, [32, 119, 21], ⟨125, true, (110659/250000)⟩⟩, ⟨.polynomial 52, [24, 18, 108], ⟨258, true, (495563/1000000)⟩⟩]
def state71 : List Endpoint := [⟨258, true, (495563/1000000)⟩, ⟨125, true, (110659/250000)⟩, ⟨248, true, (429/1250)⟩, ⟨89, true, (273199/500000)⟩, ⟨79, true, (412019/1000000)⟩, ⟨18, true, (99609/250000)⟩, ⟨57, false, (594789/1000000)⟩, ⟨568, false, (306827/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨258, true, (495563/1000000)⟩, ⟨125, true, (110659/250000)⟩, ⟨248, true, (429/1250)⟩, ⟨89, true, (273199/500000)⟩, ⟨79, true, (412019/1000000)⟩, ⟨18, true, (99609/250000)⟩, ⟨57, false, (594789/1000000)⟩, ⟨568, false, (306827/500000)⟩, ⟨58, true, (95447/125000)⟩, ⟨48, true, (421673/1000000)⟩, ⟨45, true, (18811/40000)⟩, ⟨39, true, (236093/500000)⟩, ⟨35, true, (79837/125000)⟩, ⟨34, true, (481003/1000000)⟩, ⟨29, true, (143271/500000)⟩, ⟨25, true, (354889/1000000)⟩, ⟨379, true, (3716/15625)⟩, ⟨178, true, (30081/250000)⟩, ⟨259, true, (16319/50000)⟩, ⟨278, true, (393/2500)⟩, ⟨359, true, (48487/125000)⟩, ⟨15, true, (17233/100000)⟩, ⟨156, true, (180747/1000000)⟩, ⟨168, true, (137069/1000000)⟩, ⟨257, true, (245363/1000000)⟩, ⟨28, true, (27087/200000)⟩, ⟨147, true, (84417/500000)⟩, ⟨47, true, (141441/1000000)⟩, ⟨369, true, (107247/500000)⟩, ⟨139, false, (557817/1000000)⟩, ⟨69, true, (50271/500000)⟩, ⟨189, true, (256203/1000000)⟩, ⟨78, true, (5851/31250)⟩, ⟨389, true, (117847/500000)⟩, ⟨38, true, (130371/1000000)⟩, ⟨579, true, (270451/1000000)⟩, ⟨157, true, (285687/1000000)⟩, ⟨479, true, (20821/125000)⟩, ⟨457, true, (51529/500000)⟩, ⟨456, true, (11371/40000)⟩, ⟨68, true, (168367/1000000)⟩, ⟨235, true, (66667/200000)⟩, ⟨36, true, (3143/20000)⟩, ⟨129, true, (61839/200000)⟩, ⟨234, true, (176321/500000)⟩, ⟨57, true, (238801/500000)⟩, ⟨37, true, (123281/500000)⟩, ⟨67, true, (51593/500000)⟩, ⟨179, true, (86809/500000)⟩, ⟨169, true, (24639/200000)⟩, ⟨146, false, (256419/500000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 53, 54, 58, 62, 64, 65, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 97, [84, 82, 38], ⟨345, true, (144529/500000)⟩⟩, ⟨.polynomial 53, [85, 17, 38], ⟨349, true, (31087/62500)⟩⟩, ⟨.polynomial 91, [79, 39, 76], ⟨489, true, (44071/125000)⟩⟩, ⟨.polynomial 111, [39, 78, 20], ⟨158, true, (499011/1000000)⟩⟩, ⟨.polynomial 54, [79, 39, 78], ⟨589, true, (456451/1000000)⟩⟩, ⟨.polynomial 117, [44, 55], ⟨145, true, (28353/200000)⟩⟩, ⟨.polynomial 81, [1, 13], ⟨569, true, (36529/200000)⟩⟩, ⟨.polynomial 55, [51], ⟨123, true, (176321/500000)⟩⟩]
def state72 : List Endpoint := [⟨123, true, (176321/500000)⟩, ⟨569, true, (36529/200000)⟩, ⟨145, true, (28353/200000)⟩, ⟨589, true, (456451/1000000)⟩, ⟨158, true, (499011/1000000)⟩, ⟨489, true, (44071/125000)⟩, ⟨349, true, (31087/62500)⟩, ⟨345, true, (144529/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 118, [2], ⟨134, false, (171647/200000)⟩⟩, ⟨.polynomial 56, [8], ⟨135, false, (355471/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 96, 40, 105, 22, 51, 30], ⟨356, true, (397819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [83, 97, 41, 106, 20, 13, 8], ⟨468, true, (358937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 98, 42, 107, 57, 36, 47], ⟨567, true, (145733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [85, 99, 43, 108, 21, 13, 8], ⟨568, true, (519051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [85, 98, 41, 60, 24, 13], ⟨457, true, (12927/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 95, 107, 57, 19, 31, 63], ⟨679, true, (108643/500000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (108643/500000)⟩, ⟨457, true, (12927/125000)⟩, ⟨568, true, (519051/1000000)⟩, ⟨567, true, (145733/500000)⟩, ⟨468, true, (358937/1000000)⟩, ⟨356, true, (397819/1000000)⟩, ⟨135, false, (355471/500000)⟩, ⟨134, false, (171647/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 96, 108, 58, 19, 49, 47], ⟨689, true, (285531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [84, 56, 110, 111, 30, 29], ⟨36, true, (158149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [85, 57, 111, 112, 114, 62, 59], ⟨236, true, (81809/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [86, 58, 112, 113, 44, 21, 19], ⟨268, true, (43129/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [87, 59, 113, 114, 86, 14], ⟨146, false, (51173/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [27, 8, 68, 114, 94, 45], ⟨256, false, (407873/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [28, 9, 69, 115, 92, 104], ⟨356, false, (284113/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [29, 10, 70, 116, 87, 18, 97], ⟨689, false, (19707/40000)⟩⟩]
def state74 : List Endpoint := [⟨689, false, (19707/40000)⟩, ⟨356, false, (284113/500000)⟩, ⟨256, false, (407873/1000000)⟩, ⟨146, false, (51173/100000)⟩, ⟨268, true, (43129/200000)⟩, ⟨236, true, (81809/500000)⟩, ⟨36, true, (158149/1000000)⟩, ⟨689, true, (285531/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [89, 10, 64, 117, 89], ⟨68, false, (26297/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [90, 100, 57, 70, 46, 21], ⟨157, true, (72671/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [91, 101, 58, 71, 31, 79], ⟨178, false, (243499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 102, 59, 72, 118, 103, 58], ⟨179, true, (182079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [88, 105, 47, 116, 123, 122, 68], ⟨67, true, (51907/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [85, 78, 115, 116, 73, 114, 27], ⟨346, true, (203241/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [84, 47, 107, 56, 74, 22, 120], ⟨237, true, (20967/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [83, 105, 66, 106, 46, 56, 45], ⟨27, true, (37819/200000)⟩⟩]
def state75 : List Endpoint := [⟨27, true, (37819/200000)⟩, ⟨237, true, (20967/125000)⟩, ⟨346, true, (203241/500000)⟩, ⟨67, true, (51907/500000)⟩, ⟨179, true, (182079/1000000)⟩, ⟨178, false, (243499/1000000)⟩, ⟨157, true, (72671/250000)⟩, ⟨68, false, (26297/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨27, true, (37819/200000)⟩, ⟨237, true, (20967/125000)⟩, ⟨346, true, (203241/500000)⟩, ⟨67, true, (51907/500000)⟩, ⟨179, true, (182079/1000000)⟩, ⟨178, false, (243499/1000000)⟩, ⟨157, true, (72671/250000)⟩, ⟨68, false, (26297/100000)⟩, ⟨689, false, (19707/40000)⟩, ⟨356, false, (284113/500000)⟩, ⟨256, false, (407873/1000000)⟩, ⟨146, false, (51173/100000)⟩, ⟨268, true, (43129/200000)⟩, ⟨236, true, (81809/500000)⟩, ⟨36, true, (158149/1000000)⟩, ⟨689, true, (285531/1000000)⟩, ⟨679, true, (108643/500000)⟩, ⟨457, true, (12927/125000)⟩, ⟨568, true, (519051/1000000)⟩, ⟨567, true, (145733/500000)⟩, ⟨468, true, (358937/1000000)⟩, ⟨356, true, (397819/1000000)⟩, ⟨135, false, (355471/500000)⟩, ⟨134, false, (171647/200000)⟩, ⟨123, true, (176321/500000)⟩, ⟨569, true, (36529/200000)⟩, ⟨145, true, (28353/200000)⟩, ⟨589, true, (456451/1000000)⟩, ⟨125, true, (110659/250000)⟩, ⟨39, true, (236093/500000)⟩, ⟨35, true, (79837/125000)⟩, ⟨25, true, (354889/1000000)⟩, ⟨178, true, (30081/250000)⟩, ⟨259, true, (16319/50000)⟩, ⟨359, true, (48487/125000)⟩, ⟨15, true, (17233/100000)⟩, ⟨156, true, (180747/1000000)⟩, ⟨168, true, (137069/1000000)⟩, ⟨47, true, (141441/1000000)⟩, ⟨369, true, (107247/500000)⟩, ⟨139, false, (557817/1000000)⟩, ⟨69, true, (50271/500000)⟩, ⟨38, true, (130371/1000000)⟩, ⟨579, true, (270451/1000000)⟩, ⟨68, true, (168367/1000000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨125, false, (407556237777/500000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨37, false, (69390319171/125000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 43, 44, 47, 49, 50, 52, 53, 54, 55, 59, 60, 61, 62, 66, 67, 72, 75, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 68, 43, 69, 30, 42, 29], ⟨37, true, (253479/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 69, 44, 70, 37, 38, 47], ⟨167, true, (137371/1000000)⟩⟩, ⟨.polynomial 58, [1, 40, 80], ⟨34, true, (6099/12500)⟩⟩, ⟨.polynomial 82, [17, 90, 24], ⟨35, true, (81121/125000)⟩⟩, ⟨.polynomial 83, [18, 45, 43], ⟨39, true, (94637/200000)⟩⟩, ⟨.polynomial 84, [92, 8, 24], ⟨57, true, (12207/25000)⟩⟩, ⟨.polynomial 101, [93, 50, 24], ⟨58, true, (390209/500000)⟩⟩, ⟨.polynomial 61, [67, 1, 76], ⟨78, false, (293741/1000000)⟩⟩]
def state76 : List Endpoint := [⟨78, false, (293741/1000000)⟩, ⟨58, true, (390209/500000)⟩, ⟨57, true, (12207/25000)⟩, ⟨39, true, (94637/200000)⟩, ⟨35, true, (81121/125000)⟩, ⟨34, true, (6099/12500)⟩, ⟨167, true, (137371/1000000)⟩, ⟨37, true, (253479/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 102, [94, 11, 6], ⟨17, true, (66837/200000)⟩⟩, ⟨.polynomial 63, [12, 50, 25], ⟨79, true, (210821/500000)⟩⟩, ⟨.polynomial 64, [54, 51, 25], ⟨89, true, (13861/25000)⟩⟩, ⟨.polynomial 65, [12, 93, 89], ⟨234, true, (44217/125000)⟩⟩, ⟨.polynomial 68, [93, 24, 49], ⟨128, true, (222857/500000)⟩⟩, ⟨.polynomial 119, [91, 89, 30], ⟨345, true, (36177/125000)⟩⟩, ⟨.polynomial 1, [20, 83, 46], ⟨158, true, (63001/125000)⟩⟩, ⟨.polynomial 2, [105, 8, 46, 57, 79], ⟨28, true, (34167/250000)⟩⟩]
def state77 : List Endpoint := [⟨28, true, (34167/250000)⟩, ⟨158, true, (63001/125000)⟩, ⟨345, true, (36177/125000)⟩, ⟨128, true, (222857/500000)⟩, ⟨234, true, (44217/125000)⟩, ⟨89, true, (13861/25000)⟩, ⟨79, true, (210821/500000)⟩, ⟨17, true, (66837/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 4, [13, 103, 12, 104, 77], ⟨36, true, (160577/1000000)⟩⟩, ⟨.polynomial 7, [5, 94, 41, 3, 40], ⟨235, true, (84613/250000)⟩⟩, ⟨.polynomial 112, [14, 88, 53, 52, 40], ⟨59, true, (178917/1000000)⟩⟩, ⟨.polynomial 93, [15, 46, 0, 94, 79], ⟨359, true, (395579/1000000)⟩⟩, ⟨.polynomial 13, [55, 47, 13, 90, 69], ⟨59, true, (18407/100000)⟩⟩, ⟨.polynomial 17, [45, 91, 66, 98, 75], ⟨139, true, (60569/250000)⟩⟩, ⟨.polynomial 73, [101, 92, 0, 48, 44], ⟨149, true, (2359/20000)⟩⟩, ⟨.polynomial 94, [111, 41, 110, 43, 70], ⟨68, true, (5401/31250)⟩⟩]
def state78 : List Endpoint := [⟨68, true, (5401/31250)⟩, ⟨149, true, (2359/20000)⟩, ⟨139, true, (60569/250000)⟩, ⟨59, true, (18407/100000)⟩, ⟨359, true, (395579/1000000)⟩, ⟨59, true, (178917/1000000)⟩, ⟨235, true, (84613/250000)⟩, ⟨36, true, (160577/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 94, [112, 42, 111, 44, 31], ⟨456, true, (155251/500000)⟩⟩, ⟨.polynomial 95, [63, 101, 19, 103, 87], ⟨457, true, (105497/1000000)⟩⟩, ⟨.polynomial 98, [64, 94, 16, 97, 18], ⟨479, true, (7131/40000)⟩⟩, ⟨.polynomial 103, [21, 59, 18, 96, 19], ⟨157, true, (305817/1000000)⟩⟩, ⟨.polynomial 74, [22, 96, 18, 97, 20], ⟨579, true, (144043/500000)⟩⟩, ⟨.polynomial 21, [13, 104, 22, 113, 82], ⟨38, true, (33601/250000)⟩⟩, ⟨.polynomial 22, [0, 57, 19, 105, 90], ⟨389, true, (123447/500000)⟩⟩, ⟨.polynomial 23, [24, 99, 20, 100, 79], ⟨78, true, (1933/10000)⟩⟩]
def state79 : List Endpoint := [⟨78, true, (1933/10000)⟩, ⟨389, true, (123447/500000)⟩, ⟨38, true, (33601/250000)⟩, ⟨579, true, (144043/500000)⟩, ⟨157, true, (305817/1000000)⟩, ⟨479, true, (7131/40000)⟩, ⟨457, true, (105497/1000000)⟩, ⟨456, true, (155251/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 113, [116, 17, 19, 107, 85], ⟨138, true, (103937/500000)⟩⟩, ⟨.polynomial 105, [103, 16, 11, 120, 13, 119, 55], ⟨69, true, (26111/250000)⟩⟩, ⟨.polynomial 120, [111, 114, 104, 47, 14, 115, 44], ⟨139, true, (4979/20000)⟩⟩, ⟨.polynomial 120, [112, 115, 105, 48, 15, 116, 75], ⟨256, true, (182031/1000000)⟩⟩, ⟨.polynomial 85, [21, 116, 63, 117, 106, 48, 46], ⟨189, true, (134083/500000)⟩⟩, ⟨.polynomial 75, [120, 17, 14, 19, 82, 23, 59], ⟨249, true, (239379/500000)⟩⟩, ⟨.polynomial 76, [46, 60, 65, 112, 63, 5, 56], ⟨139, false, (129971/250000)⟩⟩, ⟨.polynomial 76, [57, 4, 66, 113, 64, 6, 61], ⟨689, true, (294869/1000000)⟩⟩]
def state80 : List Endpoint := [⟨689, true, (294869/1000000)⟩, ⟨139, false, (129971/250000)⟩, ⟨249, true, (239379/500000)⟩, ⟨189, true, (134083/500000)⟩, ⟨256, true, (182031/1000000)⟩, ⟨139, true, (4979/20000)⟩, ⟨69, true, (26111/250000)⟩, ⟨138, true, (103937/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨689, true, (294869/1000000)⟩, ⟨139, false, (129971/250000)⟩, ⟨249, true, (239379/500000)⟩, ⟨189, true, (134083/500000)⟩, ⟨256, true, (182031/1000000)⟩, ⟨139, true, (4979/20000)⟩, ⟨69, true, (26111/250000)⟩, ⟨78, true, (1933/10000)⟩, ⟨389, true, (123447/500000)⟩, ⟨38, true, (33601/250000)⟩, ⟨579, true, (144043/500000)⟩, ⟨157, true, (305817/1000000)⟩, ⟨479, true, (7131/40000)⟩, ⟨457, true, (105497/1000000)⟩, ⟨456, true, (155251/500000)⟩, ⟨68, true, (5401/31250)⟩, ⟨149, true, (2359/20000)⟩, ⟨59, true, (18407/100000)⟩, ⟨235, true, (84613/250000)⟩, ⟨36, true, (160577/1000000)⟩, ⟨28, true, (34167/250000)⟩, ⟨234, true, (44217/125000)⟩, ⟨79, true, (210821/500000)⟩, ⟨78, false, (293741/1000000)⟩, ⟨58, true, (390209/500000)⟩, ⟨57, true, (12207/25000)⟩, ⟨39, true, (94637/200000)⟩, ⟨35, true, (81121/125000)⟩, ⟨34, true, (6099/12500)⟩, ⟨37, true, (253479/1000000)⟩, ⟨27, true, (37819/200000)⟩, ⟨346, true, (203241/500000)⟩, ⟨67, true, (51907/500000)⟩, ⟨179, true, (182079/1000000)⟩, ⟨178, false, (243499/1000000)⟩, ⟨689, false, (19707/40000)⟩, ⟨356, false, (284113/500000)⟩, ⟨146, false, (51173/100000)⟩, ⟨268, true, (43129/200000)⟩, ⟨236, true, (81809/500000)⟩, ⟨568, true, (519051/1000000)⟩, ⟨356, true, (397819/1000000)⟩, ⟨135, false, (355471/500000)⟩, ⟨123, true, (176321/500000)⟩, ⟨589, true, (456451/1000000)⟩, ⟨125, true, (110659/250000)⟩, ⟨25, true, (354889/1000000)⟩, ⟨178, true, (30081/250000)⟩, ⟨259, true, (16319/50000)⟩, ⟨156, true, (180747/1000000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 28, 30, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 48, 49, 51, 52, 53, 58, 61, 62, 64, 67, 68, 71, 72, 73, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 77, [16, 39, 50, 31, 2, 77, 60], ⟨369, true, (218807/1000000)⟩⟩, ⟨.polynomial 34, [47, 75, 25, 85, 21, 14, 59], ⟨47, true, (29137/200000)⟩⟩, ⟨.polynomial 86, [82, 86, 47, 83, 45, 15, 64], ⟨147, true, (171887/1000000)⟩⟩, ⟨.polynomial 106, [94, 17, 24, 91, 31, 7, 39], ⟨24, true, (265019/1000000)⟩⟩, ⟨.polynomial 107, [95, 44, 89, 92, 13, 8, 40], ⟨28, true, (35807/250000)⟩⟩, ⟨.polynomial 96, [96, 18, 26, 30, 1, 84, 73], ⟨257, true, (633/2500)⟩⟩, ⟨.polynomial 37, [84, 93, 30, 83, 15, 55, 73], ⟨168, true, (141237/1000000)⟩⟩, ⟨.polynomial 78, [31, 58, 51, 94, 24, 0, 70], ⟨156, true, (188099/1000000)⟩⟩]
def state81 : List Endpoint := [⟨156, true, (188099/1000000)⟩, ⟨168, true, (141237/1000000)⟩, ⟨257, true, (633/2500)⟩, ⟨28, true, (35807/250000)⟩, ⟨24, true, (265019/1000000)⟩, ⟨147, true, (171887/1000000)⟩, ⟨47, true, (29137/200000)⟩, ⟨369, true, (218807/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 87, [81, 23, 94, 48, 25, 1, 43], ⟨15, true, (183371/1000000)⟩⟩, ⟨.polynomial 114, [82, 47, 59, 49, 57, 2, 44], ⟨125, true, (460019/1000000)⟩⟩, ⟨.polynomial 88, [37, 81, 27, 86, 36, 82, 33], ⟨359, true, (413557/1000000)⟩⟩, ⟨.polynomial 89, [29, 58, 1, 87, 54, 83, 53], ⟨278, true, (163587/1000000)⟩⟩, ⟨.polynomial 108, [2, 83, 85, 0, 62, 84, 46], ⟨259, true, (178133/500000)⟩⟩, ⟨.polynomial 108, [3, 84, 86, 1, 63, 85, 70], ⟨178, true, (62459/500000)⟩⟩, ⟨.polynomial 42, [41, 85, 92, 36, 23, 24, 78], ⟨379, true, (15479/62500)⟩⟩, ⟨.polynomial 121, [33, 48, 5, 0, 58, 25, 57], ⟨279, true, (389829/1000000)⟩⟩]
def state82 : List Endpoint := [⟨279, true, (389829/1000000)⟩, ⟨379, true, (15479/62500)⟩, ⟨178, true, (62459/500000)⟩, ⟨259, true, (178133/500000)⟩, ⟨278, true, (163587/1000000)⟩, ⟨359, true, (413557/1000000)⟩, ⟨125, true, (460019/1000000)⟩, ⟨15, true, (183371/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 44, [106, 104, 20], ⟨25, true, (368031/1000000)⟩⟩, ⟨.polynomial 115, [107, 23, 99], ⟨29, true, (72611/250000)⟩⟩, ⟨.polynomial 79, [47, 16, 99], ⟨34, true, (123041/250000)⟩⟩, ⟨.polynomial 90, [38, 107, 60], ⟨35, true, (162849/250000)⟩⟩, ⟨.polynomial 45, [39, 26, 19], ⟨39, true, (120957/250000)⟩⟩, ⟨.polynomial 46, [110, 109, 35], ⟨45, true, (248251/500000)⟩⟩, ⟨.polynomial 48, [20, 29, 96], ⟨48, true, (86397/200000)⟩⟩, ⟨.polynomial 109, [111, 38, 63], ⟨58, true, (784883/1000000)⟩⟩]
def state83 : List Endpoint := [⟨58, true, (784883/1000000)⟩, ⟨48, true, (86397/200000)⟩, ⟨45, true, (248251/500000)⟩, ⟨39, true, (120957/250000)⟩, ⟨35, true, (162849/250000)⟩, ⟨34, true, (123041/250000)⟩, ⟨29, true, (72611/250000)⟩, ⟨25, true, (368031/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 109, [112, 88, 39], ⟨568, false, (609189/1000000)⟩⟩, ⟨.polynomial 116, [89, 32, 97], ⟨57, false, (588721/1000000)⟩⟩, ⟨.polynomial 100, [113, 41, 19], ⟨18, true, (407069/1000000)⟩⟩, ⟨.polynomial 49, [42, 33, 27], ⟨89, true, (114429/200000)⟩⟩, ⟨.polynomial 51, [112, 16, 102], ⟨248, true, (349587/1000000)⟩⟩, ⟨.polynomial 52, [23, 17, 101], ⟨258, true, (509787/1000000)⟩⟩, ⟨.polynomial 97, [111, 109, 43], ⟨345, true, (291497/1000000)⟩⟩, ⟨.polynomial 91, [105, 43, 102], ⟨489, true, (14571/40000)⟩⟩]
def state84 : List Endpoint := [⟨489, true, (14571/40000)⟩, ⟨345, true, (291497/1000000)⟩, ⟨258, true, (509787/1000000)⟩, ⟨248, true, (349587/1000000)⟩, ⟨89, true, (114429/200000)⟩, ⟨18, true, (407069/1000000)⟩, ⟨57, false, (588721/1000000)⟩, ⟨568, false, (609189/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨489, true, (14571/40000)⟩, ⟨345, true, (291497/1000000)⟩, ⟨258, true, (509787/1000000)⟩, ⟨248, true, (349587/1000000)⟩, ⟨89, true, (114429/200000)⟩, ⟨18, true, (407069/1000000)⟩, ⟨57, false, (588721/1000000)⟩, ⟨568, false, (609189/1000000)⟩, ⟨58, true, (784883/1000000)⟩, ⟨48, true, (86397/200000)⟩, ⟨45, true, (248251/500000)⟩, ⟨39, true, (120957/250000)⟩, ⟨35, true, (162849/250000)⟩, ⟨34, true, (123041/250000)⟩, ⟨29, true, (72611/250000)⟩, ⟨25, true, (368031/1000000)⟩, ⟨279, true, (389829/1000000)⟩, ⟨379, true, (15479/62500)⟩, ⟨178, true, (62459/500000)⟩, ⟨259, true, (178133/500000)⟩, ⟨278, true, (163587/1000000)⟩, ⟨359, true, (413557/1000000)⟩, ⟨15, true, (183371/1000000)⟩, ⟨156, true, (188099/1000000)⟩, ⟨168, true, (141237/1000000)⟩, ⟨257, true, (633/2500)⟩, ⟨28, true, (35807/250000)⟩, ⟨147, true, (171887/1000000)⟩, ⟨47, true, (29137/200000)⟩, ⟨369, true, (218807/1000000)⟩, ⟨139, false, (129971/250000)⟩, ⟨189, true, (134083/500000)⟩, ⟨256, true, (182031/1000000)⟩, ⟨139, true, (4979/20000)⟩, ⟨69, true, (26111/250000)⟩, ⟨78, true, (1933/10000)⟩, ⟨389, true, (123447/500000)⟩, ⟨38, true, (33601/250000)⟩, ⟨579, true, (144043/500000)⟩, ⟨157, true, (305817/1000000)⟩, ⟨456, true, (155251/500000)⟩, ⟨68, true, (5401/31250)⟩, ⟨235, true, (84613/250000)⟩, ⟨36, true, (160577/1000000)⟩, ⟨234, true, (44217/125000)⟩, ⟨57, true, (12207/25000)⟩, ⟨37, true, (253479/1000000)⟩, ⟨27, true, (37819/200000)⟩, ⟨67, true, (51907/500000)⟩, ⟨146, false, (51173/100000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 50, 51, 53, 57, 61, 62, 64, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 111, [39, 72, 18], ⟨158, true, (104747/200000)⟩⟩, ⟨.polynomial 54, [73, 39, 72], ⟨589, true, (237043/500000)⟩⟩, ⟨.polynomial 117, [42, 51], ⟨145, true, (155181/1000000)⟩⟩, ⟨.polynomial 81, [1, 10], ⟨569, true, (191771/1000000)⟩⟩, ⟨.polynomial 55, [48], ⟨123, true, (44217/125000)⟩⟩, ⟨.polynomial 118, [2], ⟨134, false, (844819/1000000)⟩⟩, ⟨.polynomial 56, [7], ⟨135, false, (708503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 89, 41, 97, 19, 49, 28], ⟨356, true, (16319/40000)⟩⟩]
def state85 : List Endpoint := [⟨356, true, (16319/40000)⟩, ⟨135, false, (708503/1000000)⟩, ⟨134, false, (844819/1000000)⟩, ⟨123, true, (44217/125000)⟩, ⟨569, true, (191771/1000000)⟩, ⟨145, true, (155181/1000000)⟩, ⟨589, true, (237043/500000)⟩, ⟨158, true, (104747/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [77, 90, 42, 98, 17, 11, 8], ⟨468, true, (366981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 91, 43, 99, 54, 34, 47], ⟨567, true, (301567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [79, 92, 44, 100, 18, 12, 8], ⟨568, true, (67119/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [80, 93, 45, 101, 46, 31, 82], ⟨678, true, (31293/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [80, 93, 40, 58, 22, 13], ⟨457, true, (108331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [79, 90, 100, 56, 17, 49, 44], ⟨689, true, (29913/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [79, 54, 102, 103, 27, 26], ⟨36, true, (161519/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [80, 55, 103, 104, 106, 59, 57], ⟨236, true, (32899/200000)⟩⟩]
def state86 : List Endpoint := [⟨236, true, (32899/200000)⟩, ⟨36, true, (161519/1000000)⟩, ⟨689, true, (29913/100000)⟩, ⟨457, true, (108331/1000000)⟩, ⟨678, true, (31293/250000)⟩, ⟨568, true, (67119/125000)⟩, ⟨567, true, (301567/1000000)⟩, ⟨468, true, (366981/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [81, 56, 104, 105, 42, 19, 18], ⟨268, true, (56037/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [23, 7, 65, 105, 32, 64], ⟨26, true, (94769/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [24, 8, 66, 106, 88, 43], ⟨256, false, (80653/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [25, 9, 67, 107, 86, 98], ⟨356, false, (17631/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [26, 10, 68, 108, 83, 18, 91], ⟨689, false, (96841/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [85, 10, 62, 109, 85], ⟨56, false, (165237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [86, 11, 63, 110, 86], ⟨68, false, (245069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [87, 95, 58, 68, 45, 22], ⟨157, true, (4871/15625)⟩⟩]
def state87 : List Endpoint := [⟨157, true, (4871/15625)⟩, ⟨68, false, (245069/1000000)⟩, ⟨56, false, (165237/1000000)⟩, ⟨689, false, (96841/200000)⟩, ⟨356, false, (17631/31250)⟩, ⟨256, false, (80653/200000)⟩, ⟨26, true, (94769/1000000)⟩, ⟨268, true, (56037/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 96, 59, 69, 110, 97, 55], ⟨179, true, (95373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 102, 108, 9, 41, 42, 0], ⟨679, true, (28461/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [85, 100, 46, 110, 8, 115, 67], ⟨67, true, (104709/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [82, 45, 101, 54, 71, 22, 112], ⟨237, true, (42417/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, false⟩, [35, 16, 100, 18, 6, 92], ⟨57, false, (586871/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [82, 100, 67, 101, 44, 55, 43], ⟨27, true, (197099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 101, 68, 102, 42, 67, 41], ⟨37, true, (259869/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [84, 102, 69, 103, 39, 35], ⟨78, true, (19651/100000)⟩⟩]
def state88 : List Endpoint := [⟨78, true, (19651/100000)⟩, ⟨37, true, (259869/1000000)⟩, ⟨27, true, (197099/1000000)⟩, ⟨57, false, (586871/1000000)⟩, ⟨237, true, (42417/250000)⟩, ⟨67, true, (104709/1000000)⟩, ⟨679, true, (28461/125000)⟩, ⟨179, true, (95373/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨78, true, (19651/100000)⟩, ⟨37, true, (259869/1000000)⟩, ⟨27, true, (197099/1000000)⟩, ⟨57, false, (586871/1000000)⟩, ⟨237, true, (42417/250000)⟩, ⟨67, true, (104709/1000000)⟩, ⟨679, true, (28461/125000)⟩, ⟨157, true, (4871/15625)⟩, ⟨68, false, (245069/1000000)⟩, ⟨689, false, (96841/200000)⟩, ⟨356, false, (17631/31250)⟩, ⟨256, false, (80653/200000)⟩, ⟨26, true, (94769/1000000)⟩, ⟨268, true, (56037/250000)⟩, ⟨236, true, (32899/200000)⟩, ⟨36, true, (161519/1000000)⟩, ⟨689, true, (29913/100000)⟩, ⟨457, true, (108331/1000000)⟩, ⟨568, true, (67119/125000)⟩, ⟨567, true, (301567/1000000)⟩, ⟨468, true, (366981/1000000)⟩, ⟨356, true, (16319/40000)⟩, ⟨135, false, (708503/1000000)⟩, ⟨134, false, (844819/1000000)⟩, ⟨123, true, (44217/125000)⟩, ⟨569, true, (191771/1000000)⟩, ⟨589, true, (237043/500000)⟩, ⟨258, true, (509787/1000000)⟩, ⟨18, true, (407069/1000000)⟩, ⟨279, true, (389829/1000000)⟩, ⟨178, true, (62459/500000)⟩, ⟨259, true, (178133/500000)⟩, ⟨359, true, (413557/1000000)⟩, ⟨15, true, (183371/1000000)⟩, ⟨156, true, (188099/1000000)⟩, ⟨168, true, (141237/1000000)⟩, ⟨28, true, (35807/250000)⟩, ⟨47, true, (29137/200000)⟩, ⟨369, true, (218807/1000000)⟩, ⟨139, false, (129971/250000)⟩, ⟨256, true, (182031/1000000)⟩, ⟨139, true, (4979/20000)⟩, ⟨69, true, (26111/250000)⟩, ⟨579, true, (144043/500000)⟩, ⟨68, true, (5401/31250)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨456, false, (11811/25000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨158, false, (41081737893/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 37, 48, 50, 51, 53, 54, 55, 56, 58, 60, 61, 62, 64, 65, 66, 70, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 65, 43, 66, 34, 35, 46], ⟨167, true, (70343/500000)⟩⟩, ⟨.polynomial 122, [13, 83, 41], ⟨25, true, (1849/5000)⟩⟩, ⟨.polynomial 58, [3, 39, 77], ⟨34, true, (249277/500000)⟩⟩, ⟨.polynomial 82, [18, 85, 24], ⟨35, true, (331247/500000)⟩⟩, ⟨.polynomial 123, [19, 85, 75], ⟨13, true, (347519/1000000)⟩⟩, ⟨.polynomial 83, [20, 47, 43], ⟨39, true, (48477/100000)⟩⟩, ⟨.polynomial 84, [88, 11, 25], ⟨57, true, (124819/250000)⟩⟩, ⟨.polynomial 84, [10, 89, 12], ⟨567, false, (194581/500000)⟩⟩]
def state89 : List Endpoint := [⟨567, false, (194581/500000)⟩, ⟨57, true, (124819/250000)⟩, ⟨39, true, (48477/100000)⟩, ⟨13, true, (347519/1000000)⟩, ⟨35, true, (331247/500000)⟩, ⟨34, true, (249277/500000)⟩, ⟨25, true, (1849/5000)⟩, ⟨167, true, (70343/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 101, [90, 52, 26], ⟨58, true, (25087/31250)⟩⟩, ⟨.polynomial 61, [68, 9, 75], ⟨57, false, (585511/1000000)⟩⟩, ⟨.polynomial 61, [69, 3, 76], ⟨78, false, (56549/200000)⟩⟩, ⟨.polynomial 102, [92, 16, 10], ⟨17, true, (67679/200000)⟩⟩, ⟨.polynomial 63, [17, 54, 18], ⟨79, true, (436841/1000000)⟩⟩, ⟨.polynomial 64, [57, 55, 29], ⟨89, true, (288203/500000)⟩⟩, ⟨.polynomial 65, [18, 92, 89], ⟨234, true, (88917/250000)⟩⟩, ⟨.polynomial 68, [92, 28, 50], ⟨128, true, (91677/200000)⟩⟩]
def state90 : List Endpoint := [⟨128, true, (91677/200000)⟩, ⟨234, true, (88917/250000)⟩, ⟨89, true, (288203/500000)⟩, ⟨79, true, (436841/1000000)⟩, ⟨17, true, (67679/200000)⟩, ⟨78, false, (56549/200000)⟩, ⟨57, false, (585511/1000000)⟩, ⟨58, true, (25087/31250)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 119, [91, 89, 33], ⟨345, true, (294331/1000000)⟩⟩, ⟨.polynomial 1, [24, 83, 47], ⟨158, true, (264831/500000)⟩⟩, ⟨.polynomial 124, [16, 23, 20, 100, 8], ⟨26, true, (48719/500000)⟩⟩, ⟨.polynomial 4, [16, 101, 15, 102, 79], ⟨36, true, (163989/1000000)⟩⟩, ⟨.polynomial 7, [5, 94, 44, 3, 43], ⟨235, true, (347477/1000000)⟩⟩, ⟨.polynomial 112, [17, 88, 54, 53, 43], ⟨59, true, (38799/200000)⟩⟩, ⟨.polynomial 93, [18, 48, 0, 94, 81], ⟨359, true, (210397/500000)⟩⟩, ⟨.polynomial 13, [56, 49, 14, 90, 72], ⟨59, true, (196671/1000000)⟩⟩]
def state91 : List Endpoint := [⟨59, true, (196671/1000000)⟩, ⟨359, true, (210397/500000)⟩, ⟨59, true, (38799/200000)⟩, ⟨235, true, (347477/1000000)⟩, ⟨36, true, (163989/1000000)⟩, ⟨26, true, (48719/500000)⟩, ⟨158, true, (264831/500000)⟩, ⟨345, true, (294331/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 94, [107, 42, 106, 44, 71], ⟨68, true, (177939/1000000)⟩⟩, ⟨.polynomial 94, [108, 43, 107, 45, 33], ⟨456, true, (85757/250000)⟩⟩, ⟨.polynomial 125, [44, 72, 51, 61, 35], ⟨156, true, (24069/125000)⟩⟩, ⟨.polynomial 98, [64, 92, 14, 95, 16], ⟨479, true, (191603/1000000)⟩⟩, ⟨.polynomial 103, [21, 58, 16, 94, 17], ⟨157, true, (165943/500000)⟩⟩, ⟨.polynomial 74, [22, 94, 16, 95, 18], ⟨579, true, (61581/200000)⟩⟩, ⟨.polynomial 21, [66, 102, 21, 109, 83], ⟨38, true, (139151/1000000)⟩⟩, ⟨.polynomial 23, [22, 96, 17, 97, 79], ⟨78, true, (199719/1000000)⟩⟩]
def state92 : List Endpoint := [⟨78, true, (199719/1000000)⟩, ⟨38, true, (139151/1000000)⟩, ⟨579, true, (61581/200000)⟩, ⟨157, true, (165943/500000)⟩, ⟨479, true, (191603/1000000)⟩, ⟨156, true, (24069/125000)⟩, ⟨456, true, (85757/250000)⟩, ⟨68, true, (177939/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 113, [111, 14, 16, 104, 85], ⟨138, true, (107531/500000)⟩⟩, ⟨.polynomial 105, [100, 13, 74, 115, 10, 114, 55], ⟨69, true, (54719/500000)⟩⟩, ⟨.polynomial 126, [100, 117, 102, 116, 103, 39, 42], ⟨457, true, (110319/1000000)⟩⟩, ⟨.polynomial 127, [102, 71, 80, 26, 66, 63, 93], ⟨125, true, (46463/100000)⟩⟩, ⟨.polynomial 120, [110, 112, 103, 50, 13, 113, 47], ⟨139, true, (64453/250000)⟩⟩, ⟨.polynomial 120, [111, 113, 104, 51, 14, 114, 76], ⟨256, true, (9999/50000)⟩⟩, ⟨.polynomial 85, [20, 114, 64, 115, 105, 51, 49], ⟨189, true, (141587/500000)⟩⟩, ⟨.polynomial 128, [121, 68, 44, 70, 32, 115, 31], ⟨29, true, (308331/1000000)⟩⟩]
def state93 : List Endpoint := [⟨29, true, (308331/1000000)⟩, ⟨189, true, (141587/500000)⟩, ⟨256, true, (9999/50000)⟩, ⟨139, true, (64453/250000)⟩, ⟨125, true, (46463/100000)⟩, ⟨457, true, (110319/1000000)⟩, ⟨69, true, (54719/500000)⟩, ⟨138, true, (107531/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨29, true, (308331/1000000)⟩, ⟨189, true, (141587/500000)⟩, ⟨256, true, (9999/50000)⟩, ⟨139, true, (64453/250000)⟩, ⟨125, true, (46463/100000)⟩, ⟨457, true, (110319/1000000)⟩, ⟨69, true, (54719/500000)⟩, ⟨138, true, (107531/500000)⟩, ⟨78, true, (199719/1000000)⟩, ⟨38, true, (139151/1000000)⟩, ⟨579, true, (61581/200000)⟩, ⟨157, true, (165943/500000)⟩, ⟨479, true, (191603/1000000)⟩, ⟨156, true, (24069/125000)⟩, ⟨456, true, (85757/250000)⟩, ⟨68, true, (177939/1000000)⟩, ⟨59, true, (196671/1000000)⟩, ⟨235, true, (347477/1000000)⟩, ⟨36, true, (163989/1000000)⟩, ⟨26, true, (48719/500000)⟩, ⟨234, true, (88917/250000)⟩, ⟨79, true, (436841/1000000)⟩, ⟨78, false, (56549/200000)⟩, ⟨58, true, (25087/31250)⟩, ⟨57, true, (124819/250000)⟩, ⟨39, true, (48477/100000)⟩, ⟨13, true, (347519/1000000)⟩, ⟨35, true, (331247/500000)⟩, ⟨34, true, (249277/500000)⟩, ⟨25, true, (1849/5000)⟩, ⟨37, true, (259869/1000000)⟩, ⟨27, true, (197099/1000000)⟩, ⟨67, true, (104709/1000000)⟩, ⟨689, false, (96841/200000)⟩, ⟨356, false, (17631/31250)⟩, ⟨268, true, (56037/250000)⟩, ⟨568, true, (67119/125000)⟩, ⟨468, true, (366981/1000000)⟩, ⟨356, true, (16319/40000)⟩, ⟨135, false, (708503/1000000)⟩, ⟨123, true, (44217/125000)⟩, ⟨569, true, (191771/1000000)⟩, ⟨589, true, (237043/500000)⟩, ⟨258, true, (509787/1000000)⟩, ⟨178, true, (62459/500000)⟩, ⟨259, true, (178133/500000)⟩, ⟨28, true, (35807/250000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨259, false, (138891/200000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 27, 29, 31, 33, 34, 35, 36, 37, 38, 41, 42, 45, 49, 50, 53, 58, 60, 61, 62, 64, 65, 66, 67, 70, 71, 76, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 76, [33, 39, 42, 70, 41, 7, 36], ⟨139, false, (29999/62500)⟩⟩, ⟨.polynomial 76, [37, 4, 43, 71, 42, 8, 40], ⟨689, true, (78957/250000)⟩⟩, ⟨.polynomial 129, [31, 39, 45, 84, 48, 16, 61], ⟨246, true, (265423/1000000)⟩⟩, ⟨.polynomial 34, [32, 71, 26, 80, 49, 8, 56], ⟨47, true, (37893/250000)⟩⟩, ⟨.polynomial 86, [77, 81, 8, 78, 44, 9, 61], ⟨147, true, (177083/1000000)⟩⟩, ⟨.polynomial 106, [88, 19, 25, 86, 33, 7, 39], ⟨24, true, (58377/200000)⟩⟩, ⟨.polynomial 107, [89, 42, 84, 87, 15, 8, 40], ⟨28, true, (76581/500000)⟩⟩, ⟨.polynomial 96, [90, 12, 27, 31, 1, 79, 69], ⟨257, true, (131367/500000)⟩⟩]
def state94 : List Endpoint := [⟨257, true, (131367/500000)⟩, ⟨28, true, (76581/500000)⟩, ⟨24, true, (58377/200000)⟩, ⟨147, true, (177083/1000000)⟩, ⟨47, true, (37893/250000)⟩, ⟨246, true, (265423/1000000)⟩, ⟨689, true, (78957/250000)⟩, ⟨139, false, (29999/62500)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 37, [79, 88, 31, 78, 17, 21, 69], ⟨168, true, (18313/125000)⟩⟩, ⟨.polynomial 130, [33, 10, 75, 88, 17, 76, 68], ⟨179, true, (96343/500000)⟩⟩, ⟨.polynomial 87, [77, 25, 89, 46, 26, 1, 43], ⟨15, true, (196813/1000000)⟩⟩, ⟨.polynomial 114, [78, 46, 58, 47, 56, 2, 44], ⟨125, true, (246861/500000)⟩⟩, ⟨.polynomial 131, [51, 34, 1, 81, 38, 78, 39], ⟨178, false, (225969/1000000)⟩⟩, ⟨.polynomial 88, [40, 78, 29, 82, 38, 79, 35], ⟨359, true, (110511/250000)⟩⟩, ⟨.polynomial 89, [31, 58, 2, 83, 54, 80, 53], ⟨278, true, (21563/125000)⟩⟩, ⟨.polynomial 108, [3, 80, 82, 0, 62, 81, 2], ⟨259, true, (80289/200000)⟩⟩]
def state95 : List Endpoint := [⟨259, true, (80289/200000)⟩, ⟨278, true, (21563/125000)⟩, ⟨359, true, (110511/250000)⟩, ⟨178, false, (225969/1000000)⟩, ⟨125, true, (246861/500000)⟩, ⟨15, true, (196813/1000000)⟩, ⟨179, true, (96343/500000)⟩, ⟨168, true, (18313/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 108, [4, 81, 83, 1, 63, 82, 68], ⟨178, true, (65313/500000)⟩⟩, ⟨.polynomial 42, [44, 82, 88, 38, 26, 27, 76], ⟨379, true, (258663/1000000)⟩⟩, ⟨.polynomial 121, [35, 8, 6, 0, 58, 28, 57], ⟨279, true, (214239/500000)⟩⟩, ⟨.polynomial 44, [38, 100, 21], ⟨25, true, (195209/500000)⟩⟩, ⟨.polynomial 79, [50, 16, 94], ⟨34, true, (504441/1000000)⟩⟩, ⟨.polynomial 90, [39, 102, 59], ⟨35, true, (166241/250000)⟩⟩, ⟨.polynomial 46, [104, 103, 36], ⟨45, true, (132257/250000)⟩⟩, ⟨.polynomial 48, [19, 31, 91], ⟨48, true, (444291/1000000)⟩⟩]
def state96 : List Endpoint := [⟨48, true, (444291/1000000)⟩, ⟨45, true, (132257/250000)⟩, ⟨35, true, (166241/250000)⟩, ⟨34, true, (504441/1000000)⟩, ⟨25, true, (195209/500000)⟩, ⟨279, true, (214239/500000)⟩, ⟨379, true, (258663/1000000)⟩, ⟨178, true, (65313/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨48, true, (444291/1000000)⟩, ⟨45, true, (132257/250000)⟩, ⟨35, true, (166241/250000)⟩, ⟨34, true, (504441/1000000)⟩, ⟨25, true, (195209/500000)⟩, ⟨279, true, (214239/500000)⟩, ⟨379, true, (258663/1000000)⟩, ⟨178, true, (65313/500000)⟩, ⟨259, true, (80289/200000)⟩, ⟨278, true, (21563/125000)⟩, ⟨359, true, (110511/250000)⟩, ⟨15, true, (196813/1000000)⟩, ⟨168, true, (18313/125000)⟩, ⟨257, true, (131367/500000)⟩, ⟨28, true, (76581/500000)⟩, ⟨147, true, (177083/1000000)⟩, ⟨246, true, (265423/1000000)⟩, ⟨689, true, (78957/250000)⟩, ⟨139, false, (29999/62500)⟩, ⟨29, true, (308331/1000000)⟩, ⟨189, true, (141587/500000)⟩, ⟨256, true, (9999/50000)⟩, ⟨139, true, (64453/250000)⟩, ⟨457, true, (110319/1000000)⟩, ⟨69, true, (54719/500000)⟩, ⟨78, true, (199719/1000000)⟩, ⟨579, true, (61581/200000)⟩, ⟨157, true, (165943/500000)⟩, ⟨479, true, (191603/1000000)⟩, ⟨456, true, (85757/250000)⟩, ⟨68, true, (177939/1000000)⟩, ⟨235, true, (347477/1000000)⟩, ⟨26, true, (48719/500000)⟩, ⟨234, true, (88917/250000)⟩, ⟨78, false, (56549/200000)⟩, ⟨57, true, (124819/250000)⟩, ⟨27, true, (197099/1000000)⟩, ⟨67, true, (104709/1000000)⟩, ⟨568, true, (67119/125000)⟩, ⟨468, true, (366981/1000000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨148, false, (46319/62500)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨25, false, (332933604979/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 35, 36, 38, 39, 41, 43, 44, 46, 48, 55, 56, 60, 61, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 109, [71, 30, 38], ⟨58, true, (807891/1000000)⟩⟩, ⟨.polynomial 109, [72, 51, 31], ⟨568, false, (302041/500000)⟩⟩, ⟨.polynomial 116, [52, 27, 58], ⟨57, false, (291151/500000)⟩⟩, ⟨.polynomial 100, [73, 33, 15], ⟨18, true, (417443/1000000)⟩⟩, ⟨.polynomial 49, [34, 28, 21], ⟨89, true, (120641/200000)⟩⟩, ⟨.polynomial 132, [52, 21, 71], ⟨146, false, (25383/50000)⟩⟩, ⟨.polynomial 51, [73, 15, 64], ⟨248, true, (44813/125000)⟩⟩, ⟨.polynomial 52, [20, 16, 63], ⟨258, true, (264119/500000)⟩⟩]
def state97 : List Endpoint := [⟨258, true, (264119/500000)⟩, ⟨248, true, (44813/125000)⟩, ⟨146, false, (25383/50000)⟩, ⟨89, true, (120641/200000)⟩, ⟨18, true, (417443/1000000)⟩, ⟨57, false, (291151/500000)⟩, ⟨568, false, (302041/500000)⟩, ⟨58, true, (807891/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 97, [72, 70, 31], ⟨345, true, (296319/1000000)⟩⟩, ⟨.polynomial 133, [38, 48, 7], ⟨458, true, (105927/1000000)⟩⟩, ⟨.polynomial 91, [68, 38, 65], ⟨489, true, (377603/1000000)⟩⟩, ⟨.polynomial 111, [38, 67, 18], ⟨158, true, (69439/125000)⟩⟩, ⟨.polynomial 54, [68, 38, 67], ⟨589, true, (98781/200000)⟩⟩, ⟨.polynomial 117, [42, 7], ⟨145, true, (172801/1000000)⟩⟩, ⟨.polynomial 81, [1, 12], ⟨569, true, (202253/1000000)⟩⟩, ⟨.polynomial 55, [48], ⟨123, true, (88917/250000)⟩⟩]
def state98 : List Endpoint := [⟨123, true, (88917/250000)⟩, ⟨569, true, (202253/1000000)⟩, ⟨145, true, (172801/1000000)⟩, ⟨589, true, (98781/200000)⟩, ⟨158, true, (69439/125000)⟩, ⟨489, true, (377603/1000000)⟩, ⟨458, true, (105927/1000000)⟩, ⟨345, true, (296319/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 118, [2], ⟨134, false, (827199/1000000)⟩⟩, ⟨.polynomial 56, [8], ⟨135, false, (703681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 83, 42, 50, 20, 49, 28], ⟨356, true, (422109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [72, 84, 43, 51, 19, 12, 8], ⟨468, true, (188729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 85, 44, 52, 55, 33, 46], ⟨567, true, (39199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [74, 86, 45, 53, 20, 13, 8], ⟨568, true, (557397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 87, 46, 54, 47, 31, 77], ⟨678, true, (128881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [74, 52, 94, 95, 26, 25], ⟨36, true, (16517/100000)⟩⟩]
def state99 : List Endpoint := [⟨36, true, (16517/100000)⟩, ⟨678, true, (128881/1000000)⟩, ⟨568, true, (557397/1000000)⟩, ⟨567, true, (39199/125000)⟩, ⟨468, true, (188729/500000)⟩, ⟨356, true, (422109/1000000)⟩, ⟨135, false, (703681/1000000)⟩, ⟨134, false, (827199/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [75, 53, 95, 96, 97, 57, 55], ⟨236, true, (166043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [76, 54, 96, 97, 39, 18, 17], ⟨268, true, (117571/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [23, 5, 63, 97, 30, 62], ⟨26, true, (101683/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [24, 6, 64, 98, 81, 40], ⟨256, false, (6216/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [25, 7, 65, 99, 80, 90], ⟨356, false, (559489/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 7,8, false⟩, [26, 8, 66, 100, 63, 85], ⟨678, false, (85011/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [27, 9, 67, 101, 79, 17, 85], ⟨689, false, (474259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [81, 9, 61, 102, 81], ⟨56, false, (27937/200000)⟩⟩]
def state100 : List Endpoint := [⟨56, false, (27937/200000)⟩, ⟨689, false, (474259/1000000)⟩, ⟨678, false, (85011/500000)⟩, ⟨356, false, (559489/1000000)⟩, ⟨256, false, (6216/15625)⟩, ⟨26, true, (101683/1000000)⟩, ⟨268, true, (117571/500000)⟩, ⟨236, true, (166043/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [82, 10, 62, 103, 82], ⟨68, false, (14039/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [83, 89, 58, 68, 34, 23], ⟨457, true, (116667/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [84, 90, 59, 69, 45, 22], ⟨157, true, (168943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 91, 60, 70, 104, 92, 55], ⟨179, true, (20151/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 96, 102, 11, 41, 42, 0], ⟨679, true, (24251/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [83, 95, 46, 104, 10, 109, 67], ⟨67, true, (53217/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [81, 45, 96, 53, 71, 22, 106], ⟨237, true, (172259/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, false⟩, [37, 16, 95, 18, 7, 89], ⟨57, false, (575129/1000000)⟩⟩]
def state101 : List Endpoint := [⟨57, false, (575129/1000000)⟩, ⟨237, true, (172259/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨679, true, (24251/100000)⟩, ⟨179, true, (20151/100000)⟩, ⟨157, true, (168943/500000)⟩, ⟨457, true, (116667/1000000)⟩, ⟨68, false, (14039/62500)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨57, false, (575129/1000000)⟩, ⟨237, true, (172259/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨679, true, (24251/100000)⟩, ⟨157, true, (168943/500000)⟩, ⟨457, true, (116667/1000000)⟩, ⟨68, false, (14039/62500)⟩, ⟨689, false, (474259/1000000)⟩, ⟨678, false, (85011/500000)⟩, ⟨356, false, (559489/1000000)⟩, ⟨256, false, (6216/15625)⟩, ⟨26, true, (101683/1000000)⟩, ⟨268, true, (117571/500000)⟩, ⟨236, true, (166043/1000000)⟩, ⟨36, true, (16517/100000)⟩, ⟨678, true, (128881/1000000)⟩, ⟨568, true, (557397/1000000)⟩, ⟨567, true, (39199/125000)⟩, ⟨468, true, (188729/500000)⟩, ⟨356, true, (422109/1000000)⟩, ⟨135, false, (703681/1000000)⟩, ⟨134, false, (827199/1000000)⟩, ⟨123, true, (88917/250000)⟩, ⟨569, true, (202253/1000000)⟩, ⟨589, true, (98781/200000)⟩, ⟨458, true, (105927/1000000)⟩, ⟨89, true, (120641/200000)⟩, ⟨18, true, (417443/1000000)⟩, ⟨568, false, (302041/500000)⟩, ⟨25, true, (195209/500000)⟩, ⟨178, true, (65313/500000)⟩, ⟨259, true, (80289/200000)⟩, ⟨278, true, (21563/125000)⟩, ⟨359, true, (110511/250000)⟩, ⟨15, true, (196813/1000000)⟩, ⟨168, true, (18313/125000)⟩, ⟨28, true, (76581/500000)⟩, ⟨689, true, (78957/250000)⟩, ⟨139, false, (29999/62500)⟩, ⟨29, true, (308331/1000000)⟩, ⟨256, true, (9999/50000)⟩, ⟨139, true, (64453/250000)⟩, ⟨69, true, (54719/500000)⟩, ⟨579, true, (61581/200000)⟩, ⟨68, true, (177939/1000000)⟩, ⟨129, true, (61839/200000)⟩, ⟨169, true, (24639/200000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 35, 36, 38, 44, 47, 48, 49, 50, 51, 52, 54, 57, 58, 59, 61, 62, 64, 66, 70, 80, 81, 82, 84, 85, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,5, false⟩, [28, 15, 55, 17, 40, 49], ⟨257, false, (7662/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [48, 55, 44, 56, 30, 37, 40], ⟨27, true, (52497/250000)⟩⟩, ⟨.polynomial 122, [13, 71, 42], ⟨25, true, (394663/1000000)⟩⟩, ⟨.polynomial 82, [17, 72, 22], ⟨35, true, (680279/1000000)⟩⟩, ⟨.polynomial 84, [73, 6, 21], ⟨57, true, (256513/500000)⟩⟩, ⟨.polynomial 84, [5, 74, 7], ⟨567, false, (75139/200000)⟩⟩, ⟨.polynomial 101, [75, 50, 22], ⟨58, true, (51771/62500)⟩⟩, ⟨.polynomial 61, [58, 2, 62], ⟨78, false, (53799/200000)⟩⟩]
def state102 : List Endpoint := [⟨78, false, (53799/200000)⟩, ⟨58, true, (51771/62500)⟩, ⟨567, false, (75139/200000)⟩, ⟨57, true, (256513/500000)⟩, ⟨35, true, (680279/1000000)⟩, ⟨25, true, (394663/1000000)⟩, ⟨27, true, (52497/250000)⟩, ⟨257, false, (7662/15625)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 63, [10, 50, 11], ⟨79, true, (229191/500000)⟩⟩, ⟨.polynomial 65, [10, 75, 72], ⟨234, true, (358259/1000000)⟩⟩, ⟨.polynomial 68, [75, 22, 45], ⟨128, true, (237323/500000)⟩⟩, ⟨.polynomial 119, [74, 72, 16], ⟨345, true, (302667/1000000)⟩⟩, ⟨.polynomial 1, [16, 67, 42], ⟨158, true, (70189/125000)⟩⟩, ⟨.polynomial 124, [10, 15, 11, 82, 13], ⟨26, true, (6687/62500)⟩⟩, ⟨.polynomial 7, [4, 76, 36, 2, 35], ⟨235, true, (360819/1000000)⟩⟩, ⟨.polynomial 134, [0, 56, 37, 48, 35], ⟨239, true, (355621/1000000)⟩⟩]
def state103 : List Endpoint := [⟨239, true, (355621/1000000)⟩, ⟨235, true, (360819/1000000)⟩, ⟨26, true, (6687/62500)⟩, ⟨158, true, (70189/125000)⟩, ⟨345, true, (302667/1000000)⟩, ⟨128, true, (237323/500000)⟩, ⟨234, true, (358259/1000000)⟩, ⟨79, true, (229191/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 112, [12, 72, 50, 49, 36], ⟨59, true, (106771/500000)⟩⟩, ⟨.polynomial 93, [13, 41, 0, 77, 68], ⟨359, true, (45207/100000)⟩⟩, ⟨.polynomial 94, [88, 34, 87, 36, 24], ⟨456, true, (387053/1000000)⟩⟩, ⟨.polynomial 135, [88, 34, 21, 35, 13], ⟨68, true, (189813/1000000)⟩⟩, ⟨.polynomial 136, [89, 23, 22, 43, 14], ⟨69, true, (117329/1000000)⟩⟩, ⟨.polynomial 125, [37, 67, 44, 56, 28], ⟨156, true, (207269/1000000)⟩⟩, ⟨.polynomial 74, [17, 76, 13, 77, 14], ⟨579, true, (167923/500000)⟩⟩, ⟨.polynomial 21, [59, 83, 16, 90, 72], ⟨38, true, (145401/1000000)⟩⟩]
def state104 : List Endpoint := [⟨38, true, (145401/1000000)⟩, ⟨579, true, (167923/500000)⟩, ⟨156, true, (207269/1000000)⟩, ⟨69, true, (117329/1000000)⟩, ⟨68, true, (189813/1000000)⟩, ⟨456, true, (387053/1000000)⟩, ⟨359, true, (45207/100000)⟩, ⟨59, true, (106771/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨38, true, (145401/1000000)⟩, ⟨579, true, (167923/500000)⟩, ⟨156, true, (207269/1000000)⟩, ⟨69, true, (117329/1000000)⟩, ⟨68, true, (189813/1000000)⟩, ⟨456, true, (387053/1000000)⟩, ⟨359, true, (45207/100000)⟩, ⟨239, true, (355621/1000000)⟩, ⟨235, true, (360819/1000000)⟩, ⟨26, true, (6687/62500)⟩, ⟨158, true, (70189/125000)⟩, ⟨128, true, (237323/500000)⟩, ⟨234, true, (358259/1000000)⟩, ⟨78, false, (53799/200000)⟩, ⟨58, true, (51771/62500)⟩, ⟨567, false, (75139/200000)⟩, ⟨57, true, (256513/500000)⟩, ⟨257, false, (7662/15625)⟩, ⟨67, true, (53217/500000)⟩, ⟨68, false, (14039/62500)⟩, ⟨689, false, (474259/1000000)⟩, ⟨678, false, (85011/500000)⟩, ⟨356, false, (559489/1000000)⟩, ⟨256, false, (6216/15625)⟩, ⟨236, true, (166043/1000000)⟩, ⟨568, true, (557397/1000000)⟩, ⟨468, true, (188729/500000)⟩, ⟨135, false, (703681/1000000)⟩, ⟨123, true, (88917/250000)⟩, ⟨569, true, (202253/1000000)⟩, ⟨458, true, (105927/1000000)⟩, ⟨89, true, (120641/200000)⟩, ⟨18, true, (417443/1000000)⟩, ⟨568, false, (302041/500000)⟩, ⟨178, true, (65313/500000)⟩, ⟨259, true, (80289/200000)⟩, ⟨278, true, (21563/125000)⟩, ⟨28, true, (76581/500000)⟩, ⟨689, true, (78957/250000)⟩, ⟨139, false, (29999/62500)⟩, ⟨129, true, (61839/200000)⟩, ⟨589, false, (32111138603/50000000000)⟩, ⟨349, false, (388231599851/500000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 23, 26, 30, 31, 32, 33, 34, 37, 40, 42, 44, 46, 47, 49, 50, 51, 52, 54, 55, 56, 60, 61, 62, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 137, [0, 10, 32, 53, 44], ⟨138, true, (226407/1000000)⟩⟩, ⟨.polynomial 23, [15, 48, 32, 49, 42], ⟨78, true, (2073/10000)⟩⟩, ⟨.polynomial 23, [16, 49, 33, 50, 15], ⟨589, true, (30933/62500)⟩⟩, ⟨.polynomial 138, [29, 50, 53, 41, 24], ⟨489, true, (379219/1000000)⟩⟩, ⟨.polynomial 126, [52, 66, 54, 65, 34, 22, 23], ⟨457, true, (159/1250)⟩⟩, ⟨.polynomial 25, [34, 42, 61, 19, 40, 9, 48], ⟨256, true, (210523/1000000)⟩⟩, ⟨.polynomial 139, [16, 30, 5, 0, 59, 63, 33], ⟨268, true, (14819/62500)⟩⟩, ⟨.polynomial 120, [62, 63, 56, 31, 13, 64, 46], ⟨256, true, (55741/250000)⟩⟩]
def state105 : List Endpoint := [⟨256, true, (55741/250000)⟩, ⟨268, true, (14819/62500)⟩, ⟨256, true, (210523/1000000)⟩, ⟨457, true, (159/1250)⟩, ⟨489, true, (379219/1000000)⟩, ⟨589, true, (30933/62500)⟩, ⟨78, true, (2073/10000)⟩, ⟨138, true, (226407/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 85, [18, 64, 5, 65, 57, 1, 31], ⟨189, true, (151197/500000)⟩⟩, ⟨.polynomial 140, [20, 15, 0, 17, 49, 62, 36], ⟨289, true, (36411/62500)⟩⟩, ⟨.polynomial 107, [73, 35, 69, 71, 10, 2, 32], ⟨28, true, (33211/200000)⟩⟩, ⟨.polynomial 141, [69, 36, 61, 3, 47, 16, 26], ⟨248, true, (37089/100000)⟩⟩, ⟨.polynomial 142, [0, 41, 8, 4, 2, 17, 45], ⟨249, true, (637419/1000000)⟩⟩, ⟨.polynomial 143, [76, 61, 72, 29, 2, 67, 30], ⟨38, true, (146427/1000000)⟩⟩, ⟨.polynomial 144, [26, 15, 1, 68, 21, 9, 56], ⟨257, true, (144781/500000)⟩⟩, ⟨.polynomial 37, [68, 75, 29, 67, 1, 17, 60], ⟨168, true, (76663/500000)⟩⟩]
def state106 : List Endpoint := [⟨168, true, (76663/500000)⟩, ⟨257, true, (144781/500000)⟩, ⟨38, true, (146427/1000000)⟩, ⟨249, true, (637419/1000000)⟩, ⟨248, true, (37089/100000)⟩, ⟨28, true, (33211/200000)⟩, ⟨289, true, (36411/62500)⟩, ⟨189, true, (151197/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨168, true, (76663/500000)⟩, ⟨257, true, (144781/500000)⟩, ⟨268, true, (14819/62500)⟩, ⟨78, true, (2073/10000)⟩, ⟨579, true, (167923/500000)⟩, ⟨69, true, (117329/1000000)⟩, ⟨68, true, (189813/1000000)⟩, ⟨235, true, (360819/1000000)⟩, ⟨26, true, (6687/62500)⟩, ⟨67, true, (53217/500000)⟩, ⟨689, false, (474259/1000000)⟩, ⟨568, true, (557397/1000000)⟩, ⟨135, false, (703681/1000000)⟩, ⟨123, true, (88917/250000)⟩, ⟨178, true, (65313/500000)⟩, ⟨259, true, (80289/200000)⟩, ⟨129, true, (61839/200000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨29, false, (5709921525593/11000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 9, 14, 17, 19, 20, 24, 25, 34, 36, 41, 43, 44, 50, 51, 56, 60, 62, 63, 64, 65, 67, 72, 77] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 114, [21, 2, 16, 11, 15, 0, 10], ⟨125, true, (539677/1000000)⟩⟩, ⟨.polynomial 89, [8, 15, 0, 23, 14, 21, 13], ⟨278, true, (18531/100000)⟩⟩, ⟨.polynomial 109, [26, 8, 13], ⟨58, true, (84021/100000)⟩⟩, ⟨.polynomial 116, [20, 6, 23], ⟨57, false, (574721/1000000)⟩⟩, ⟨.polynomial 52, [5, 2, 24], ⟨258, true, (8873/15625)⟩⟩, ⟨.polynomial 54, [25, 9, 24], ⟨589, true, (260923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [24, 29, 11, 14, 3, 1, 0], ⟨568, true, (589287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,7, true⟩, [24, 0, 13, 31, 3, 10], ⟨67, false, (104557/1000000)⟩⟩]
def state107 : List Endpoint := [⟨67, false, (104557/1000000)⟩, ⟨568, true, (589287/1000000)⟩, ⟨589, true, (260923/500000)⟩, ⟨258, true, (8873/15625)⟩, ⟨57, false, (574721/1000000)⟩, ⟨58, true, (84021/100000)⟩, ⟨278, true, (18531/100000)⟩, ⟨125, true, (539677/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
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
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 17) (u := 0) (low := (53217/500000)) (high := (104557/1000000))
    hstate107 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpmpmmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpmm
