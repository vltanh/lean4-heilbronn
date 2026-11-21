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

/-! The scalar contradiction of the HA/RE route Rmpmpmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨18, false, (46319/62500)⟩, ⟨58, false, (875021/1000000)⟩, ⟨48, false, (46319/62500)⟩, ⟨14, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (12737201907/62500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (52527375491/500000000000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (266650866693/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (106856983859/200000000000)⟩, ⟨34, true, (85848619981/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5501981499/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,8) true (46319/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((46319/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (46763480769/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((46763480769/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (93089741813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93089741813/200000000000))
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
    cap_seed hs (2,5,8) false (823702912361/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((823702912361/1000000000000))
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
    cap_seed hs (2,4,5) true (131641152567/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((131641152567/200000000000))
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
    cap_seed hs (0,1,8) false (46319/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((46319/62500))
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
    cap_seed hs (0,3,9) true (1832268958409/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1832268958409/2200000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (342730094547/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-342730094547/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 4 7 8 9
def clause : Clause := [[(-1,[478, 359]), (-1,[789, 345]), (-1,[489, 357]), (1,[479, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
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
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (-1,[78, 589]), (1,[89, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 69, 39], ⟨45, true, (145527/500000)⟩⟩, ⟨.polynomial 1, [35, 33, 30], ⟨158, true, (77959/200000)⟩⟩, ⟨.polynomial 2, [82, 62, 77, 74, 23], ⟨28, true, (108649/1000000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 74, 23], ⟨36, true, (61983/500000)⟩⟩, ⟨.polynomial 4, [75, 71, 74, 73, 24], ⟨68, true, (137429/1000000)⟩⟩, ⟨.polynomial 5, [64, 52, 63, 56, 10], ⟨235, true, (261459/1000000)⟩⟩, ⟨.polynomial 6, [65, 52, 0, 55, 12], ⟨237, true, (13443/125000)⟩⟩, ⟨.polynomial 7, [57, 53, 56, 54, 13], ⟨137, true, (2649/12500)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (2649/12500)⟩, ⟨237, true, (13443/125000)⟩, ⟨235, true, (261459/1000000)⟩, ⟨68, true, (137429/1000000)⟩, ⟨36, true, (61983/500000)⟩, ⟨28, true, (108649/1000000)⟩, ⟨158, true, (77959/200000)⟩, ⟨45, true, (145527/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 48, 64, 59, 13], ⟨245, true, (214937/1000000)⟩⟩, ⟨.polynomial 9, [65, 58, 64, 59, 23], ⟨147, true, (153783/1000000)⟩⟩, ⟨.polynomial 10, [77, 46, 76, 47, 30], ⟨589, true, (55579/500000)⟩⟩, ⟨.polynomial 11, [2, 44, 65, 47, 13], ⟨259, true, (22181/200000)⟩⟩, ⟨.polynomial 12, [63, 45, 59, 48, 14], ⟨359, true, (161411/1000000)⟩⟩, ⟨.polynomial 13, [67, 57, 66, 60, 25], ⟨156, true, (126321/1000000)⟩⟩, ⟨.polynomial 14, [11, 59, 81, 71, 22], ⟨38, true, (28789/250000)⟩⟩, ⟨.polynomial 15, [85, 4, 75, 52, 32], ⟨489, true, (109203/1000000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (109203/1000000)⟩, ⟨38, true, (28789/250000)⟩, ⟨156, true, (126321/1000000)⟩, ⟨359, true, (161411/1000000)⟩, ⟨259, true, (22181/200000)⟩, ⟨589, true, (55579/500000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨245, true, (214937/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 41, 76, 45, 16], ⟨78, true, (131143/1000000)⟩⟩, ⟨.polynomial 17, [80, 6, 77, 50, 17], ⟨59, true, (108521/1000000)⟩⟩, ⟨.polynomial 18, [76, 89, 62, 97, 71, 92, 37], ⟨236, true, (100197/1000000)⟩⟩, ⟨.polynomial 19, [66, 14, 5, 4, 63, 86, 35], ⟨356, true, (205487/1000000)⟩⟩, ⟨.polynomial 20, [66, 80, 51, 5, 7, 3, 37], ⟨379, true, (11019/100000)⟩⟩, ⟨.polynomial 21, [68, 73, 54, 2, 8, 74, 24], ⟨256, true, (107049/1000000)⟩⟩, ⟨.polynomial 22, [57, 9, 47, 73, 6, 68, 26], ⟨479, true, (13727/125000)⟩⟩, ⟨.polynomial 23, [52, 10, 48, 70, 51, 69, 27], ⟨179, true, (194421/1000000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (194421/1000000)⟩, ⟨479, true, (13727/125000)⟩, ⟨256, true, (107049/1000000)⟩, ⟨379, true, (11019/100000)⟩, ⟨356, true, (205487/1000000)⟩, ⟨236, true, (100197/1000000)⟩, ⟨59, true, (108521/1000000)⟩, ⟨78, true, (131143/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [51, 11, 49, 4, 50, 70, 28], ⟨679, true, (25811/200000)⟩⟩, ⟨.polynomial 25, [24, 69, 94, 75, 96, 72, 47], ⟨456, true, (195687/1000000)⟩⟩, ⟨.polynomial 26, [95, 18, 88, 73, 94, 70, 48], ⟨567, true, (29541/200000)⟩⟩, ⟨.polynomial 27, [55, 23, 87, 71, 90, 70, 43], ⟨369, true, (36357/250000)⟩⟩, ⟨.polynomial 28, [106, 63, 95, 83, 25, 66, 36], ⟨47, true, (122123/1000000)⟩⟩, ⟨.polynomial 29, [14, 59, 70, 94, 89, 73, 50], ⟨168, true, (30377/250000)⟩⟩, ⟨.polynomial 30, [89, 59, 86, 72, 88, 65, 35], ⟨278, true, (117183/1000000)⟩⟩, ⟨.polynomial 31, [107, 100, 9], ⟨25, true, (293049/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (293049/1000000)⟩, ⟨278, true, (117183/1000000)⟩, ⟨168, true, (30377/250000)⟩, ⟨47, true, (122123/1000000)⟩, ⟨369, true, (36357/250000)⟩, ⟨567, true, (29541/200000)⟩, ⟨456, true, (195687/1000000)⟩, ⟨679, true, (25811/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (293049/1000000)⟩, ⟨278, true, (117183/1000000)⟩, ⟨168, true, (30377/250000)⟩, ⟨47, true, (122123/1000000)⟩, ⟨369, true, (36357/250000)⟩, ⟨567, true, (29541/200000)⟩, ⟨456, true, (195687/1000000)⟩, ⟨679, true, (25811/200000)⟩, ⟨179, true, (194421/1000000)⟩, ⟨479, true, (13727/125000)⟩, ⟨379, true, (11019/100000)⟩, ⟨59, true, (108521/1000000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨38, true, (28789/250000)⟩, ⟨359, true, (161411/1000000)⟩, ⟨259, true, (22181/200000)⟩, ⟨147, true, (153783/1000000)⟩, ⟨137, true, (2649/12500)⟩, ⟨237, true, (13443/125000)⟩, ⟨235, true, (261459/1000000)⟩, ⟨68, true, (137429/1000000)⟩, ⟨36, true, (61983/500000)⟩, ⟨158, true, (77959/200000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨345, false, (93473540783/200000000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨48, false, (46319/62500)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨34, false, (81824496899/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (133917/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 61, 64, 65, 67, 68, 69, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 92, 93, 94, 95, 97, 99, 101, 103, 107, 108, 109, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 74, 6], ⟨45, true, (381687/1000000)⟩⟩, ⟨.polynomial 33, [4, 13, 51], ⟨48, true, (173133/500000)⟩⟩, ⟨.polynomial 34, [76, 72, 7], ⟨57, true, (66741/200000)⟩⟩, ⟨.polynomial 35, [75, 23, 5], ⟨18, true, (351937/1000000)⟩⟩, ⟨.polynomial 36, [74, 73, 11], ⟨79, true, (63011/200000)⟩⟩, ⟨.polynomial 37, [23, 71, 65], ⟨234, true, (36693/125000)⟩⟩, ⟨.polynomial 38, [60, 16, 52], ⟨389, true, (29619/100000)⟩⟩, ⟨.polynomial 39, [54, 15, 53], ⟨189, true, (380421/1000000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (380421/1000000)⟩, ⟨389, true, (29619/100000)⟩, ⟨234, true, (36693/125000)⟩, ⟨79, true, (63011/200000)⟩, ⟨18, true, (351937/1000000)⟩, ⟨57, true, (66741/200000)⟩, ⟨48, true, (173133/500000)⟩, ⟨45, true, (381687/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [2], ⟨123, true, (36693/125000)⟩⟩, ⟨.polynomial 41, [71], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 65, 82, 31, 83, 66, 32], ⟨568, true, (360199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 66, 83, 32, 23, 65, 58], ⟨678, true, (12313/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [55, 67, 84, 33, 80, 5, 4], ⟨689, true, (369799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 19, 87, 88, 11, 86], ⟨68, true, (14693/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 20, 88, 89, 93, 8, 33], ⟨236, true, (145119/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [56, 21, 89, 90, 60, 44], ⟨346, false, (130623/200000)⟩⟩]
def state5 : List Endpoint := [⟨346, false, (130623/200000)⟩, ⟨236, true, (145119/1000000)⟩, ⟨68, true, (14693/100000)⟩, ⟨689, true, (369799/1000000)⟩, ⟨678, true, (12313/125000)⟩, ⟨568, true, (360199/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (36693/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [56, 66, 28, 19, 95, 10, 83], ⟨237, true, (128487/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [56, 6, 3, 91, 88, 66, 9], ⟨169, true, (30887/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 66, 30, 15, 89, 67, 10], ⟨179, true, (202613/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [57, 6, 88, 5, 18, 71, 70], ⟨456, true, (53751/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 66, 15, 32, 19, 72, 71], ⟨457, true, (61841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [58, 81, 87, 4, 86, 79, 74], ⟨157, true, (221587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 77, 86, 7, 37, 36, 71], ⟨569, true, (6591/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [55, 73, 24, 89, 23, 22, 96], ⟨57, true, (36661/100000)⟩⟩]
def state6 : List Endpoint := [⟨57, true, (36661/100000)⟩, ⟨569, true, (6591/62500)⟩, ⟨157, true, (221587/1000000)⟩, ⟨457, true, (61841/500000)⟩, ⟨456, true, (53751/250000)⟩, ⟨179, true, (202613/1000000)⟩, ⟨169, true, (30887/250000)⟩, ⟨237, true, (128487/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 74, 25, 90, 101, 99, 10], ⟨67, true, (50369/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [55, 7, 88, 89, 8, 42, 35], ⟨367, true, (131103/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [56, 8, 89, 90, 92, 42, 35], ⟨467, true, (26469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [11, 0, 1, 87, 41, 78, 4], ⟨579, true, (105863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [55, 76, 82, 85, 32, 5, 15], ⟨679, true, (8313/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 76, 79, 45, 23, 20, 96], ⟨237, true, (143331/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [53, 76, 11, 77, 26, 98], ⟨78, true, (70487/500000)⟩⟩, ⟨.polynomial 42, [6, 19], ⟨58, true, (176523/250000)⟩⟩]
def state7 : List Endpoint := [⟨58, true, (176523/250000)⟩, ⟨78, true, (70487/500000)⟩, ⟨237, true, (143331/1000000)⟩, ⟨679, true, (8313/50000)⟩, ⟨579, true, (105863/1000000)⟩, ⟨467, true, (26469/250000)⟩, ⟨367, true, (131103/1000000)⟩, ⟨67, true, (50369/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨58, true, (176523/250000)⟩, ⟨78, true, (70487/500000)⟩, ⟨237, true, (143331/1000000)⟩, ⟨679, true, (8313/50000)⟩, ⟨579, true, (105863/1000000)⟩, ⟨67, true, (50369/500000)⟩, ⟨57, true, (36661/100000)⟩, ⟨569, true, (6591/62500)⟩, ⟨157, true, (221587/1000000)⟩, ⟨457, true, (61841/500000)⟩, ⟨456, true, (53751/250000)⟩, ⟨179, true, (202613/1000000)⟩, ⟨169, true, (30887/250000)⟩, ⟨346, false, (130623/200000)⟩, ⟨236, true, (145119/1000000)⟩, ⟨68, true, (14693/100000)⟩, ⟨689, true, (369799/1000000)⟩, ⟨678, true, (12313/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨389, true, (29619/100000)⟩, ⟨25, true, (293049/1000000)⟩, ⟨168, true, (30377/250000)⟩, ⟨47, true, (122123/1000000)⟩, ⟨59, true, (108521/1000000)⟩, ⟨38, true, (28789/250000)⟩, ⟨137, true, (2649/12500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨35, false, (173919/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 32, 34, 35, 43, 45, 49, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 103, 104, 106, 107, 108, 109, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [5, 17], ⟨89, true, (176523/250000)⟩⟩, ⟨.polynomial 0, [69, 68, 11], ⟨45, true, (100251/250000)⟩⟩, ⟨.polynomial 44, [24, 3, 51], ⟨48, true, (356097/1000000)⟩⟩, ⟨.polynomial 45, [69, 18, 24], ⟨18, true, (180719/500000)⟩⟩, ⟨.polynomial 46, [6, 67, 62], ⟨234, true, (329331/1000000)⟩⟩, ⟨.polynomial 47, [19, 66, 58], ⟨123, true, (331119/1000000)⟩⟩, ⟨.polynomial 48, [64, 61, 15], ⟨345, true, (154841/500000)⟩⟩, ⟨.polynomial 49, [54, 18, 53], ⟨189, true, (388613/1000000)⟩⟩]
def state8 : List Endpoint := [⟨189, true, (388613/1000000)⟩, ⟨345, true, (154841/500000)⟩, ⟨123, true, (331119/1000000)⟩, ⟨234, true, (329331/1000000)⟩, ⟨18, true, (180719/500000)⟩, ⟨48, true, (356097/1000000)⟩, ⟨45, true, (100251/250000)⟩, ⟨89, true, (176523/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [80, 7, 77, 32, 51], ⟨28, true, (58711/500000)⟩⟩, ⟨.polynomial 4, [77, 9, 6, 76, 51], ⟨68, true, (75013/500000)⟩⟩, ⟨.polynomial 50, [77, 9, 33, 0, 51], ⟨69, true, (23413/250000)⟩⟩, ⟨.polynomial 5, [6, 67, 5, 4, 42], ⟨235, true, (80233/250000)⟩⟩, ⟨.polynomial 51, [32, 5, 10, 0, 57], ⟨245, true, (50471/200000)⟩⟩, ⟨.polynomial 10, [13, 63, 36, 64, 55], ⟨589, true, (57529/500000)⟩⟩, ⟨.polynomial 11, [1, 62, 76, 64, 42], ⟨259, true, (59173/500000)⟩⟩, ⟨.polynomial 12, [8, 63, 71, 65, 43], ⟨359, true, (167513/1000000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (167513/1000000)⟩, ⟨259, true, (59173/500000)⟩, ⟨589, true, (57529/500000)⟩, ⟨245, true, (50471/200000)⟩, ⟨235, true, (80233/250000)⟩, ⟨69, true, (23413/250000)⟩, ⟨68, true, (75013/500000)⟩, ⟨28, true, (58711/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [7, 70, 16, 80, 49], ⟨38, true, (119493/1000000)⟩⟩, ⟨.polynomial 52, [17, 63, 18, 3, 57], ⟨578, true, (46791/500000)⟩⟩, ⟨.polynomial 16, [14, 64, 17, 65, 44], ⟨78, true, (35971/250000)⟩⟩, ⟨.polynomial 17, [84, 5, 18, 67, 45], ⟨59, true, (27669/250000)⟩⟩, ⟨.polynomial 53, [15, 87, 13, 90, 8, 88, 56], ⟨36, true, (135633/1000000)⟩⟩, ⟨.polynomial 20, [76, 20, 25, 4, 5, 2, 62], ⟨379, true, (117047/1000000)⟩⟩, ⟨.polynomial 21, [78, 82, 70, 36, 6, 83, 51], ⟨256, true, (56963/500000)⟩⟩, ⟨.polynomial 23, [70, 7, 69, 79, 15, 78, 53], ⟨179, true, (217541/1000000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (217541/1000000)⟩, ⟨256, true, (56963/500000)⟩, ⟨379, true, (117047/1000000)⟩, ⟨36, true, (135633/1000000)⟩, ⟨59, true, (27669/250000)⟩, ⟨78, true, (35971/250000)⟩, ⟨578, true, (46791/500000)⟩, ⟨38, true, (119493/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [44, 73, 24, 87, 15, 33, 57], ⟨47, true, (130439/1000000)⟩⟩, ⟨.polynomial 54, [11, 0, 24, 34, 5, 74, 66], ⟨479, true, (64359/500000)⟩⟩, ⟨.polynomial 55, [82, 89, 88, 84, 20, 35, 64], ⟨147, true, (164441/1000000)⟩⟩, ⟨.polynomial 29, [10, 39, 46, 93, 26, 80, 70], ⟨168, true, (25929/200000)⟩⟩, ⟨.polynomial 56, [26, 44, 79, 17, 25, 35, 69], ⟨469, true, (222341/1000000)⟩⟩, ⟨.polynomial 57, [24, 41, 88, 89, 23, 0, 64], ⟨369, true, (189149/1000000)⟩⟩, ⟨.polynomial 58, [18, 77, 92, 82, 24, 12, 48], ⟨278, true, (128581/1000000)⟩⟩, ⟨.polynomial 31, [101, 98, 8], ⟨25, true, (149963/500000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (149963/500000)⟩, ⟨278, true, (128581/1000000)⟩, ⟨369, true, (189149/1000000)⟩, ⟨469, true, (222341/1000000)⟩, ⟨168, true, (25929/200000)⟩, ⟨147, true, (164441/1000000)⟩, ⟨479, true, (64359/500000)⟩, ⟨47, true, (130439/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [7, 13, 81], ⟨48, true, (367323/1000000)⟩⟩, ⟨.polynomial 35, [99, 23, 5], ⟨18, true, (372671/1000000)⟩⟩, ⟨.polynomial 36, [39, 23, 37], ⟨79, true, (7213/20000)⟩⟩, ⟨.polynomial 59, [90, 87, 17], ⟨358, true, (139791/500000)⟩⟩, ⟨.polynomial 38, [88, 14, 82], ⟨389, true, (303047/1000000)⟩⟩, ⟨.polynomial 60, [45, 19, 84], ⟨158, true, (408169/1000000)⟩⟩, ⟨.polynomial 39, [85, 14, 84], ⟨189, true, (403541/1000000)⟩⟩, ⟨.polynomial 41, [32], ⟨135, false, (345159/500000)⟩⟩]
def state12 : List Endpoint := [⟨135, false, (345159/500000)⟩, ⟨189, true, (403541/1000000)⟩, ⟨158, true, (408169/1000000)⟩, ⟨389, true, (303047/1000000)⟩, ⟨358, true, (139791/500000)⟩, ⟨79, true, (7213/20000)⟩, ⟨18, true, (372671/1000000)⟩, ⟨48, true, (367323/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨135, false, (345159/500000)⟩, ⟨189, true, (403541/1000000)⟩, ⟨158, true, (408169/1000000)⟩, ⟨389, true, (303047/1000000)⟩, ⟨358, true, (139791/500000)⟩, ⟨79, true, (7213/20000)⟩, ⟨18, true, (372671/1000000)⟩, ⟨48, true, (367323/1000000)⟩, ⟨25, true, (149963/500000)⟩, ⟨278, true, (128581/1000000)⟩, ⟨369, true, (189149/1000000)⟩, ⟨168, true, (25929/200000)⟩, ⟨147, true, (164441/1000000)⟩, ⟨479, true, (64359/500000)⟩, ⟨47, true, (130439/1000000)⟩, ⟨379, true, (117047/1000000)⟩, ⟨36, true, (135633/1000000)⟩, ⟨59, true, (27669/250000)⟩, ⟨78, true, (35971/250000)⟩, ⟨578, true, (46791/500000)⟩, ⟨38, true, (119493/1000000)⟩, ⟨359, true, (167513/1000000)⟩, ⟨259, true, (59173/500000)⟩, ⟨589, true, (57529/500000)⟩, ⟨235, true, (80233/250000)⟩, ⟨123, true, (331119/1000000)⟩, ⟨234, true, (329331/1000000)⟩, ⟨45, true, (100251/250000)⟩, ⟨89, true, (176523/250000)⟩, ⟨58, true, (176523/250000)⟩, ⟨237, true, (143331/1000000)⟩, ⟨57, true, (36661/100000)⟩, ⟨456, true, (53751/250000)⟩, ⟨346, false, (130623/200000)⟩, ⟨137, true, (2649/12500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨129, false, (6165199227059/11000000000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 34, 35, 38, 39, 40, 42, 46, 50, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 61, 73, 16, 29, 4, 2], ⟨568, true, (5753/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 62, 74, 17, 19, 61, 56], ⟨678, true, (50171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [55, 63, 75, 18, 30, 5, 3], ⟨689, true, (382359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 35, 77, 78, 10, 32], ⟨68, true, (37903/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 36, 78, 79, 82, 30, 28], ⟨236, true, (158573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [55, 4, 1, 79, 22, 33], ⟨69, true, (47111/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [56, 5, 2, 80, 78, 62, 7], ⟨169, true, (25201/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 26, 25, 38, 79, 63, 8], ⟨179, true, (55777/250000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (55777/250000)⟩, ⟨169, true, (25201/200000)⟩, ⟨69, true, (47111/500000)⟩, ⟨236, true, (158573/1000000)⟩, ⟨68, true, (37903/250000)⟩, ⟨689, true, (382359/1000000)⟩, ⟨678, true, (50171/500000)⟩, ⟨568, true, (5753/15625)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [57, 5, 2, 4, 35, 67, 66], ⟨456, true, (56897/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 63, 14, 27, 36, 68, 67], ⟨457, true, (25147/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [59, 64, 15, 28, 39, 33], ⟨578, true, (18793/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 72, 79, 6, 33, 32, 67], ⟨569, true, (10741/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [55, 69, 21, 82, 20, 39, 41], ⟨57, true, (189131/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 70, 22, 83, 89, 88, 9], ⟨67, true, (10141/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [55, 7, 81, 82, 44, 48, 29], ⟨367, true, (69349/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [56, 8, 82, 83, 85, 27, 28], ⟨467, true, (110781/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (110781/1000000)⟩, ⟨367, true, (69349/500000)⟩, ⟨67, true, (10141/100000)⟩, ⟨57, true, (189131/500000)⟩, ⟨569, true, (10741/100000)⟩, ⟨578, true, (18793/200000)⟩, ⟨457, true, (25147/200000)⟩, ⟨456, true, (56897/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [49, 0, 1, 81, 37, 74, 4], ⟨579, true, (10769/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [56, 6, 77, 79, 27, 5, 14], ⟨679, true, (5589/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [54, 73, 75, 30, 44, 43, 89], ⟨237, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [54, 73, 11, 74, 25, 47], ⟨78, true, (72699/500000)⟩⟩, ⟨.polynomial 42, [6, 18], ⟨58, true, (354301/500000)⟩⟩, ⟨.polynomial 43, [7, 19], ⟨89, true, (354301/500000)⟩⟩, ⟨.polynomial 61, [98, 16, 89], ⟨29, true, (140111/500000)⟩⟩, ⟨.polynomial 0, [98, 97, 14], ⟨45, true, (103397/250000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (103397/250000)⟩, ⟨29, true, (140111/500000)⟩, ⟨89, true, (354301/500000)⟩, ⟨58, true, (354301/500000)⟩, ⟨78, true, (72699/500000)⟩, ⟨237, true, (76269/500000)⟩, ⟨679, true, (5589/31250)⟩, ⟨579, true, (10769/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨45, true, (103397/250000)⟩, ⟨29, true, (140111/500000)⟩, ⟨89, true, (354301/500000)⟩, ⟨58, true, (354301/500000)⟩, ⟨78, true, (72699/500000)⟩, ⟨237, true, (76269/500000)⟩, ⟨679, true, (5589/31250)⟩, ⟨579, true, (10769/100000)⟩, ⟨67, true, (10141/100000)⟩, ⟨57, true, (189131/500000)⟩, ⟨569, true, (10741/100000)⟩, ⟨578, true, (18793/200000)⟩, ⟨457, true, (25147/200000)⟩, ⟨456, true, (56897/250000)⟩, ⟨179, true, (55777/250000)⟩, ⟨169, true, (25201/200000)⟩, ⟨236, true, (158573/1000000)⟩, ⟨68, true, (37903/250000)⟩, ⟨689, true, (382359/1000000)⟩, ⟨135, false, (345159/500000)⟩, ⟨389, true, (303047/1000000)⟩, ⟨25, true, (149963/500000)⟩, ⟨168, true, (25929/200000)⟩, ⟨47, true, (130439/1000000)⟩, ⟨59, true, (27669/250000)⟩, ⟨38, true, (119493/1000000)⟩, ⟨359, true, (167513/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 27, 32, 35, 38, 41, 44, 45, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [23, 4, 48], ⟨48, true, (368837/1000000)⟩⟩, ⟨.polynomial 45, [65, 18, 23], ⟨18, true, (374257/1000000)⟩⟩, ⟨.polynomial 46, [7, 63, 58], ⟨234, true, (169269/500000)⟩⟩, ⟨.polynomial 47, [19, 62, 55], ⟨123, true, (344573/1000000)⟩⟩, ⟨.polynomial 48, [60, 57, 16], ⟨345, true, (62347/200000)⟩⟩, ⟨.polynomial 62, [58, 56, 16], ⟨358, true, (55993/200000)⟩⟩, ⟨.polynomial 49, [52, 20, 51], ⟨189, true, (102277/250000)⟩⟩, ⟨.polynomial 2, [76, 9, 8, 32, 50], ⟨28, true, (11933/100000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (11933/100000)⟩, ⟨189, true, (102277/250000)⟩, ⟨358, true, (55993/200000)⟩, ⟨345, true, (62347/200000)⟩, ⟨123, true, (344573/1000000)⟩, ⟨234, true, (169269/500000)⟩, ⟨18, true, (374257/1000000)⟩, ⟨48, true, (368837/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [74, 11, 7, 73, 50], ⟨68, true, (7609/50000)⟩⟩, ⟨.polynomial 50, [74, 11, 33, 0, 50], ⟨69, true, (591/6250)⟩⟩, ⟨.polynomial 5, [7, 64, 6, 5, 42], ⟨235, true, (332221/1000000)⟩⟩, ⟨.polynomial 10, [14, 60, 35, 61, 53], ⟨589, true, (115717/1000000)⟩⟩, ⟨.polynomial 63, [1, 59, 72, 38, 31], ⟨259, true, (31981/250000)⟩⟩, ⟨.polynomial 12, [8, 60, 67, 62, 42], ⟨359, true, (167921/1000000)⟩⟩, ⟨.polynomial 14, [6, 8, 17, 76, 47], ⟨38, true, (120563/1000000)⟩⟩, ⟨.polynomial 52, [18, 60, 19, 3, 55], ⟨578, true, (4727/50000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (4727/50000)⟩, ⟨38, true, (120563/1000000)⟩, ⟨359, true, (167921/1000000)⟩, ⟨259, true, (31981/250000)⟩, ⟨589, true, (115717/1000000)⟩, ⟨235, true, (332221/1000000)⟩, ⟨69, true, (591/6250)⟩, ⟨68, true, (7609/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [14, 61, 18, 62, 43], ⟨78, true, (2919/20000)⟩⟩, ⟨.polynomial 17, [80, 5, 19, 64, 44], ⟨59, true, (111103/1000000)⟩⟩, ⟨.polynomial 53, [15, 83, 13, 85, 7, 84, 54], ⟨36, true, (138819/1000000)⟩⟩, ⟨.polynomial 20, [72, 21, 26, 4, 5, 2, 60], ⟨379, true, (59079/500000)⟩⟩, ⟨.polynomial 21, [74, 78, 67, 36, 6, 79, 50], ⟨256, true, (23159/200000)⟩⟩, ⟨.polynomial 28, [42, 69, 24, 82, 13, 33, 54], ⟨47, true, (66041/500000)⟩⟩, ⟨.polynomial 55, [76, 83, 82, 78, 18, 34, 60], ⟨147, true, (41907/250000)⟩⟩, ⟨.polynomial 64, [21, 30, 16, 32, 86, 7, 63], ⟨157, true, (232961/1000000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (232961/1000000)⟩, ⟨147, true, (41907/250000)⟩, ⟨47, true, (66041/500000)⟩, ⟨256, true, (23159/200000)⟩, ⟨379, true, (59079/500000)⟩, ⟨36, true, (138819/1000000)⟩, ⟨59, true, (111103/1000000)⟩, ⟨78, true, (2919/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [9, 39, 44, 88, 26, 76, 67], ⟨168, true, (65603/500000)⟩⟩, ⟨.polynomial 56, [25, 43, 75, 15, 24, 35, 66], ⟨469, true, (236051/1000000)⟩⟩, ⟨.polynomial 57, [23, 41, 83, 84, 22, 0, 61], ⟨369, true, (50083/250000)⟩⟩, ⟨.polynomial 58, [16, 73, 87, 78, 23, 11, 46], ⟨278, true, (138119/1000000)⟩⟩, ⟨.polynomial 31, [95, 93, 7], ⟨25, true, (60359/200000)⟩⟩, ⟨.polynomial 33, [7, 12, 77], ⟨48, true, (46379/125000)⟩⟩, ⟨.polynomial 35, [94, 21, 5], ⟨18, true, (188193/500000)⟩⟩, ⟨.polynomial 36, [39, 21, 37], ⟨79, true, (187409/500000)⟩⟩]
def state19 : List Endpoint := [⟨79, true, (187409/500000)⟩, ⟨18, true, (188193/500000)⟩, ⟨48, true, (46379/125000)⟩, ⟨25, true, (60359/200000)⟩, ⟨278, true, (138119/1000000)⟩, ⟨369, true, (50083/250000)⟩, ⟨469, true, (236051/1000000)⟩, ⟨168, true, (65603/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [85, 83, 16], ⟨358, true, (14027/50000)⟩⟩, ⟨.polynomial 38, [84, 13, 78], ⟨389, true, (152079/500000)⟩⟩, ⟨.polynomial 60, [10, 18, 80], ⟨158, true, (420501/1000000)⟩⟩, ⟨.polynomial 41, [30], ⟨135, false, (137653/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 88, 100, 17, 39, 3, 1], ⟨568, true, (18623/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 89, 101, 18, 20, 88, 83], ⟨678, true, (100641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 90, 102, 19, 40, 4, 31], ⟨689, true, (48141/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 52, 104, 105, 9, 42], ⟨68, true, (15249/100000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (15249/100000)⟩, ⟨689, true, (48141/125000)⟩, ⟨678, true, (100641/1000000)⟩, ⟨568, true, (18623/50000)⟩, ⟨135, false, (137653/200000)⟩, ⟨158, true, (420501/1000000)⟩, ⟨389, true, (152079/500000)⟩, ⟨358, true, (14027/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨68, true, (15249/100000)⟩, ⟨689, true, (48141/125000)⟩, ⟨678, true, (100641/1000000)⟩, ⟨568, true, (18623/50000)⟩, ⟨135, false, (137653/200000)⟩, ⟨389, true, (152079/500000)⟩, ⟨79, true, (187409/500000)⟩, ⟨18, true, (188193/500000)⟩, ⟨25, true, (60359/200000)⟩, ⟨278, true, (138119/1000000)⟩, ⟨369, true, (50083/250000)⟩, ⟨168, true, (65603/500000)⟩, ⟨147, true, (41907/250000)⟩, ⟨47, true, (66041/500000)⟩, ⟨59, true, (111103/1000000)⟩, ⟨78, true, (2919/20000)⟩, ⟨578, true, (4727/50000)⟩, ⟨38, true, (120563/1000000)⟩, ⟨359, true, (167921/1000000)⟩, ⟨259, true, (31981/250000)⟩, ⟨589, true, (115717/1000000)⟩, ⟨235, true, (332221/1000000)⟩, ⟨189, true, (102277/250000)⟩, ⟨123, true, (344573/1000000)⟩, ⟨234, true, (169269/500000)⟩, ⟨45, true, (103397/250000)⟩, ⟨89, true, (354301/500000)⟩, ⟨58, true, (354301/500000)⟩, ⟨237, true, (76269/500000)⟩, ⟨57, true, (189131/500000)⟩, ⟨456, true, (56897/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 15, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 33, 36, 37, 40, 42, 43, 45, 49, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [46, 30, 69, 70, 73, 24, 21], ⟨236, true, (40367/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [46, 4, 1, 70, 15, 27], ⟨69, true, (47337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [47, 5, 2, 71, 69, 53, 24], ⟨169, true, (31649/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [48, 19, 18, 32, 70, 54, 25], ⟨179, true, (4593/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [48, 5, 2, 4, 29, 58, 57], ⟨456, true, (117051/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 54, 11, 20, 30, 59, 58], ⟨457, true, (127073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [50, 55, 12, 21, 33, 26], ⟨578, true, (94613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [50, 67, 72, 35, 26, 25, 60], ⟨579, true, (108851/1000000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (108851/1000000)⟩, ⟨578, true, (94613/1000000)⟩, ⟨457, true, (127073/1000000)⟩, ⟨456, true, (117051/500000)⟩, ⟨179, true, (4593/20000)⟩, ⟨169, true, (31649/250000)⟩, ⟨69, true, (47337/500000)⟩, ⟨236, true, (40367/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [49, 64, 71, 7, 27, 26, 59], ⟨569, true, (108851/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [47, 61, 18, 74, 17, 34, 36], ⟨57, true, (191997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [48, 62, 19, 75, 81, 80, 10], ⟨67, true, (3173/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [46, 4, 66, 68, 21, 2, 12], ⟨679, true, (22831/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 62, 64, 24, 36, 35, 78], ⟨237, true, (155381/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [44, 62, 9, 63, 20, 39], ⟨78, true, (146237/1000000)⟩⟩, ⟨.polynomial 42, [3, 16], ⟨58, true, (709027/1000000)⟩⟩, ⟨.polynomial 43, [4, 17], ⟨89, true, (709027/1000000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (709027/1000000)⟩, ⟨58, true, (709027/1000000)⟩, ⟨78, true, (146237/1000000)⟩, ⟨237, true, (155381/1000000)⟩, ⟨679, true, (22831/125000)⟩, ⟨67, true, (3173/31250)⟩, ⟨57, true, (191997/500000)⟩, ⟨569, true, (108851/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [87, 14, 78], ⟨29, true, (140337/500000)⟩⟩, ⟨.polynomial 0, [87, 86, 12], ⟨45, true, (210051/500000)⟩⟩, ⟨.polynomial 44, [31, 4, 70], ⟨48, true, (371319/1000000)⟩⟩, ⟨.polynomial 45, [87, 19, 30], ⟨18, true, (47087/125000)⟩⟩, ⟨.polynomial 46, [7, 85, 80], ⟨234, true, (341381/1000000)⟩⟩, ⟨.polynomial 47, [20, 84, 77], ⟨123, true, (86867/250000)⟩⟩, ⟨.polynomial 48, [82, 79, 16], ⟨345, true, (313073/1000000)⟩⟩, ⟨.polynomial 62, [80, 78, 16], ⟨358, true, (280613/1000000)⟩⟩]
def state23 : List Endpoint := [⟨358, true, (280613/1000000)⟩, ⟨345, true, (313073/1000000)⟩, ⟨123, true, (86867/250000)⟩, ⟨234, true, (341381/1000000)⟩, ⟨18, true, (47087/125000)⟩, ⟨48, true, (371319/1000000)⟩, ⟨45, true, (210051/500000)⟩, ⟨29, true, (140337/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [74, 20, 73], ⟨189, true, (8313/20000)⟩⟩, ⟨.polynomial 2, [98, 9, 8, 42, 72], ⟨28, true, (119803/1000000)⟩⟩, ⟨.polynomial 4, [96, 11, 7, 95, 72], ⟨68, true, (152591/1000000)⟩⟩, ⟨.polynomial 50, [96, 11, 41, 0, 72], ⟨69, true, (23683/250000)⟩⟩, ⟨.polynomial 5, [7, 86, 6, 5, 64], ⟨235, true, (335549/1000000)⟩⟩, ⟨.polynomial 10, [14, 82, 43, 83, 75], ⟨589, true, (115837/1000000)⟩⟩, ⟨.polynomial 63, [1, 81, 94, 48, 34], ⟨259, true, (64479/500000)⟩⟩, ⟨.polynomial 12, [8, 82, 89, 84, 64], ⟨359, true, (42047/250000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (42047/250000)⟩, ⟨259, true, (64479/500000)⟩, ⟨589, true, (115837/1000000)⟩, ⟨235, true, (335549/1000000)⟩, ⟨69, true, (23683/250000)⟩, ⟨68, true, (152591/1000000)⟩, ⟨28, true, (119803/1000000)⟩, ⟨189, true, (8313/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [6, 8, 17, 98, 69], ⟨38, true, (60433/500000)⟩⟩, ⟨.polynomial 52, [18, 82, 19, 3, 77], ⟨578, true, (23679/250000)⟩⟩, ⟨.polynomial 16, [14, 83, 18, 84, 65], ⟨78, true, (4573/31250)⟩⟩, ⟨.polynomial 17, [102, 5, 19, 86, 66], ⟨59, true, (111177/1000000)⟩⟩, ⟨.polynomial 53, [15, 105, 13, 107, 7, 106, 76], ⟨36, true, (3497/25000)⟩⟩, ⟨.polynomial 20, [94, 21, 29, 4, 5, 2, 82], ⟨379, true, (2963/25000)⟩⟩, ⟨.polynomial 21, [96, 100, 89, 37, 6, 101, 72], ⟨256, true, (116221/1000000)⟩⟩, ⟨.polynomial 28, [47, 91, 24, 104, 13, 33, 76], ⟨47, true, (2072/15625)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (2072/15625)⟩, ⟨256, true, (116221/1000000)⟩, ⟨379, true, (2963/25000)⟩, ⟨36, true, (3497/25000)⟩, ⟨59, true, (111177/1000000)⟩, ⟨78, true, (4573/31250)⟩, ⟨578, true, (23679/250000)⟩, ⟨38, true, (60433/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨47, true, (2072/15625)⟩, ⟨256, true, (116221/1000000)⟩, ⟨379, true, (2963/25000)⟩, ⟨36, true, (3497/25000)⟩, ⟨59, true, (111177/1000000)⟩, ⟨78, true, (4573/31250)⟩, ⟨578, true, (23679/250000)⟩, ⟨38, true, (60433/500000)⟩, ⟨359, true, (42047/250000)⟩, ⟨259, true, (64479/500000)⟩, ⟨589, true, (115837/1000000)⟩, ⟨235, true, (335549/1000000)⟩, ⟨69, true, (23683/250000)⟩, ⟨68, true, (152591/1000000)⟩, ⟨189, true, (8313/20000)⟩, ⟨345, true, (313073/1000000)⟩, ⟨123, true, (86867/250000)⟩, ⟨234, true, (341381/1000000)⟩, ⟨18, true, (47087/125000)⟩, ⟨48, true, (371319/1000000)⟩, ⟨45, true, (210051/500000)⟩, ⟨89, true, (709027/1000000)⟩, ⟨58, true, (709027/1000000)⟩, ⟨237, true, (155381/1000000)⟩, ⟨679, true, (22831/125000)⟩, ⟨67, true, (3173/31250)⟩, ⟨57, true, (191997/500000)⟩, ⟨569, true, (108851/1000000)⟩, ⟨579, true, (108851/1000000)⟩, ⟨457, true, (127073/1000000)⟩, ⟨456, true, (117051/500000)⟩, ⟨169, true, (31649/250000)⟩, ⟨689, true, (48141/125000)⟩, ⟨135, false, (137653/200000)⟩, ⟨389, true, (152079/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 37, 41, 44, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [62, 69, 68, 64, 16, 29, 46], ⟨147, true, (84371/500000)⟩⟩, ⟨.polynomial 64, [19, 29, 15, 27, 72, 7, 49], ⟨157, true, (23933/100000)⟩⟩, ⟨.polynomial 29, [9, 33, 36, 74, 23, 62, 53], ⟨168, true, (131509/1000000)⟩⟩, ⟨.polynomial 56, [23, 35, 61, 15, 22, 30, 52], ⟨469, true, (241161/1000000)⟩⟩, ⟨.polynomial 57, [21, 35, 69, 70, 20, 0, 47], ⟨369, true, (203817/1000000)⟩⟩, ⟨.polynomial 58, [16, 59, 73, 64, 21, 11, 38], ⟨278, true, (139467/1000000)⟩⟩, ⟨.polynomial 31, [81, 79, 7], ⟨25, true, (302221/1000000)⟩⟩, ⟨.polynomial 33, [7, 12, 63], ⟨48, true, (46493/125000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (46493/125000)⟩, ⟨25, true, (302221/1000000)⟩, ⟨278, true, (139467/1000000)⟩, ⟨369, true, (203817/1000000)⟩, ⟨469, true, (241161/1000000)⟩, ⟨168, true, (131509/1000000)⟩, ⟨157, true, (23933/100000)⟩, ⟨147, true, (84371/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [80, 21, 5], ⟨18, true, (3771/10000)⟩⟩, ⟨.polynomial 36, [34, 21, 33], ⟨79, true, (94729/250000)⟩⟩, ⟨.polynomial 59, [71, 69, 16], ⟨358, true, (70179/250000)⟩⟩, ⟨.polynomial 38, [70, 13, 64], ⟨389, true, (7613/25000)⟩⟩, ⟨.polynomial 60, [10, 18, 66], ⟨158, true, (213523/500000)⟩⟩, ⟨.polynomial 41, [28], ⟨135, false, (686927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 74, 86, 17, 36, 3, 1], ⟨568, true, (74857/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 75, 87, 18, 20, 74, 69], ⟨678, true, (12587/125000)⟩⟩]
def state27 : List Endpoint := [⟨678, true, (12587/125000)⟩, ⟨568, true, (74857/200000)⟩, ⟨135, false, (686927/1000000)⟩, ⟨158, true, (213523/500000)⟩, ⟨389, true, (7613/25000)⟩, ⟨358, true, (70179/250000)⟩, ⟨79, true, (94729/250000)⟩, ⟨18, true, (3771/10000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 76, 88, 19, 37, 4, 30], ⟨689, true, (387013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 47, 90, 91, 9, 39], ⟨68, true, (152679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [68, 48, 91, 92, 95, 35, 29], ⟨236, true, (8117/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [68, 4, 1, 92, 23, 40], ⟨69, true, (23689/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 5, 2, 93, 91, 75, 34], ⟨169, true, (31823/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 27, 26, 47, 92, 76, 35], ⟨179, true, (234591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 5, 2, 4, 42, 80, 79], ⟨456, true, (237673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 76, 13, 28, 43, 81, 80], ⟨457, true, (25553/200000)⟩⟩]
def state28 : List Endpoint := [⟨457, true, (25553/200000)⟩, ⟨456, true, (237673/1000000)⟩, ⟨179, true, (234591/1000000)⟩, ⟨169, true, (31823/250000)⟩, ⟨69, true, (23689/250000)⟩, ⟨236, true, (8117/50000)⟩, ⟨68, true, (152679/1000000)⟩, ⟨689, true, (387013/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [72, 77, 14, 29, 46, 34], ⟨578, true, (94729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 89, 94, 48, 34, 33, 82], ⟨579, true, (109039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 86, 93, 7, 35, 34, 81], ⟨569, true, (109039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [69, 83, 21, 96, 20, 47, 49], ⟨57, true, (192981/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [70, 84, 22, 97, 103, 102, 10], ⟨67, true, (101563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [68, 4, 88, 90, 24, 2, 12], ⟨679, true, (183869/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [66, 84, 86, 29, 47, 46, 100], ⟨237, true, (156101/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [66, 84, 9, 85, 22, 52], ⟨78, true, (146391/1000000)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (146391/1000000)⟩, ⟨237, true, (156101/1000000)⟩, ⟨679, true, (183869/1000000)⟩, ⟨67, true, (101563/1000000)⟩, ⟨57, true, (192981/500000)⟩, ⟨569, true, (109039/1000000)⟩, ⟨579, true, (109039/1000000)⟩, ⟨578, true, (94729/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨78, true, (146391/1000000)⟩, ⟨237, true, (156101/1000000)⟩, ⟨679, true, (183869/1000000)⟩, ⟨67, true, (101563/1000000)⟩, ⟨57, true, (192981/500000)⟩, ⟨569, true, (109039/1000000)⟩, ⟨579, true, (109039/1000000)⟩, ⟨578, true, (94729/1000000)⟩, ⟨457, true, (25553/200000)⟩, ⟨456, true, (237673/1000000)⟩, ⟨179, true, (234591/1000000)⟩, ⟨169, true, (31823/250000)⟩, ⟨69, true, (23689/250000)⟩, ⟨236, true, (8117/50000)⟩, ⟨68, true, (152679/1000000)⟩, ⟨689, true, (387013/1000000)⟩, ⟨678, true, (12587/125000)⟩, ⟨135, false, (686927/1000000)⟩, ⟨389, true, (7613/25000)⟩, ⟨25, true, (302221/1000000)⟩, ⟨168, true, (131509/1000000)⟩, ⟨47, true, (2072/15625)⟩, ⟨59, true, (111177/1000000)⟩, ⟨38, true, (60433/500000)⟩, ⟨359, true, (42047/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 25, 29, 32, 36, 39, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [3, 16], ⟨58, true, (709109/1000000)⟩⟩, ⟨.polynomial 43, [4, 17], ⟨89, true, (709109/1000000)⟩⟩, ⟨.polynomial 61, [67, 14, 58], ⟨29, true, (70189/250000)⟩⟩, ⟨.polynomial 0, [67, 66, 12], ⟨45, true, (423673/1000000)⟩⟩, ⟨.polynomial 44, [25, 4, 50], ⟨48, true, (371999/1000000)⟩⟩, ⟨.polynomial 45, [67, 19, 25], ⟨18, true, (94297/250000)⟩⟩, ⟨.polynomial 46, [7, 65, 60], ⟨234, true, (342101/1000000)⟩⟩, ⟨.polynomial 47, [20, 64, 57], ⟨123, true, (17417/50000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (17417/50000)⟩, ⟨234, true, (342101/1000000)⟩, ⟨18, true, (94297/250000)⟩, ⟨48, true, (371999/1000000)⟩, ⟨45, true, (423673/1000000)⟩, ⟨29, true, (70189/250000)⟩, ⟨89, true, (709109/1000000)⟩, ⟨58, true, (709109/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [62, 59, 16], ⟨345, true, (62753/200000)⟩⟩, ⟨.polynomial 62, [60, 58, 16], ⟨358, true, (280729/1000000)⟩⟩, ⟨.polynomial 49, [54, 20, 53], ⟨189, true, (420591/1000000)⟩⟩, ⟨.polynomial 2, [78, 9, 8, 34, 52], ⟨28, true, (59963/500000)⟩⟩, ⟨.polynomial 4, [76, 11, 7, 75, 52], ⟨68, true, (76349/500000)⟩⟩, ⟨.polynomial 50, [76, 11, 35, 0, 52], ⟨69, true, (94767/1000000)⟩⟩, ⟨.polynomial 5, [7, 66, 6, 5, 44], ⟨235, true, (67317/200000)⟩⟩, ⟨.polynomial 10, [14, 62, 37, 63, 55], ⟨589, true, (115859/1000000)⟩⟩]
def state31 : List Endpoint := [⟨589, true, (115859/1000000)⟩, ⟨235, true, (67317/200000)⟩, ⟨69, true, (94767/1000000)⟩, ⟨68, true, (76349/500000)⟩, ⟨28, true, (59963/500000)⟩, ⟨189, true, (420591/1000000)⟩, ⟨358, true, (280729/1000000)⟩, ⟨345, true, (62753/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [1, 61, 74, 40, 33], ⟨259, true, (129483/1000000)⟩⟩, ⟨.polynomial 12, [8, 62, 69, 64, 44], ⟨359, true, (6733/40000)⟩⟩, ⟨.polynomial 14, [6, 8, 17, 78, 49], ⟨38, true, (60467/500000)⟩⟩, ⟨.polynomial 52, [18, 62, 19, 3, 57], ⟨578, true, (94749/1000000)⟩⟩, ⟨.polynomial 16, [14, 63, 18, 64, 45], ⟨78, true, (146413/1000000)⟩⟩, ⟨.polynomial 17, [82, 5, 19, 66, 46], ⟨59, true, (111191/1000000)⟩⟩, ⟨.polynomial 53, [15, 85, 13, 87, 7, 86, 56], ⟨36, true, (70113/500000)⟩⟩, ⟨.polynomial 20, [74, 21, 29, 4, 5, 2, 62], ⟨379, true, (118601/1000000)⟩⟩]
def state32 : List Endpoint := [⟨379, true, (118601/1000000)⟩, ⟨36, true, (70113/500000)⟩, ⟨59, true, (111191/1000000)⟩, ⟨78, true, (146413/1000000)⟩, ⟨578, true, (94749/1000000)⟩, ⟨38, true, (60467/500000)⟩, ⟨359, true, (6733/40000)⟩, ⟨259, true, (129483/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [76, 80, 69, 37, 6, 81, 52], ⟨256, true, (116357/1000000)⟩⟩, ⟨.polynomial 28, [44, 71, 24, 84, 13, 33, 56], ⟨47, true, (26557/200000)⟩⟩, ⟨.polynomial 55, [78, 85, 84, 80, 18, 34, 62], ⟨147, true, (33843/200000)⟩⟩, ⟨.polynomial 64, [21, 33, 16, 31, 88, 7, 65], ⟨157, true, (24259/100000)⟩⟩, ⟨.polynomial 29, [9, 39, 46, 90, 26, 78, 69], ⟨168, true, (13167/100000)⟩⟩, ⟨.polynomial 56, [25, 44, 77, 15, 24, 34, 68], ⟨469, true, (121907/500000)⟩⟩, ⟨.polynomial 57, [23, 41, 85, 86, 22, 0, 63], ⟨369, true, (205507/1000000)⟩⟩, ⟨.polynomial 58, [16, 75, 89, 80, 23, 11, 48], ⟨278, true, (8751/62500)⟩⟩]
def state33 : List Endpoint := [⟨278, true, (8751/62500)⟩, ⟨369, true, (205507/1000000)⟩, ⟨469, true, (121907/500000)⟩, ⟨168, true, (13167/100000)⟩, ⟨157, true, (24259/100000)⟩, ⟨147, true, (33843/200000)⟩, ⟨47, true, (26557/200000)⟩, ⟨256, true, (116357/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [97, 95, 7], ⟨25, true, (302357/1000000)⟩⟩, ⟨.polynomial 33, [7, 12, 79], ⟨48, true, (186099/500000)⟩⟩, ⟨.polynomial 35, [96, 21, 5], ⟨18, true, (47171/125000)⟩⟩, ⟨.polynomial 36, [38, 21, 37], ⟨79, true, (380199/1000000)⟩⟩, ⟨.polynomial 59, [87, 85, 16], ⟨358, true, (280749/1000000)⟩⟩, ⟨.polynomial 38, [86, 13, 80], ⟨389, true, (304601/1000000)⟩⟩, ⟨.polynomial 60, [10, 18, 82], ⟨158, true, (430339/1000000)⟩⟩, ⟨.polynomial 41, [30], ⟨135, false, (137247/200000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (137247/200000)⟩, ⟨158, true, (430339/1000000)⟩, ⟨389, true, (304601/1000000)⟩, ⟨358, true, (280749/1000000)⟩, ⟨79, true, (380199/1000000)⟩, ⟨18, true, (47171/125000)⟩, ⟨48, true, (186099/500000)⟩, ⟨25, true, (302357/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨135, false, (137247/200000)⟩, ⟨158, true, (430339/1000000)⟩, ⟨389, true, (304601/1000000)⟩, ⟨358, true, (280749/1000000)⟩, ⟨79, true, (380199/1000000)⟩, ⟨18, true, (47171/125000)⟩, ⟨48, true, (186099/500000)⟩, ⟨25, true, (302357/1000000)⟩, ⟨278, true, (8751/62500)⟩, ⟨369, true, (205507/1000000)⟩, ⟨168, true, (13167/100000)⟩, ⟨147, true, (33843/200000)⟩, ⟨47, true, (26557/200000)⟩, ⟨256, true, (116357/1000000)⟩, ⟨36, true, (70113/500000)⟩, ⟨59, true, (111191/1000000)⟩, ⟨78, true, (146413/1000000)⟩, ⟨578, true, (94749/1000000)⟩, ⟨38, true, (60467/500000)⟩, ⟨359, true, (6733/40000)⟩, ⟨259, true, (129483/1000000)⟩, ⟨589, true, (115859/1000000)⟩, ⟨235, true, (67317/200000)⟩, ⟨189, true, (420591/1000000)⟩, ⟨123, true, (17417/50000)⟩, ⟨234, true, (342101/1000000)⟩, ⟨45, true, (423673/1000000)⟩, ⟨89, true, (709109/1000000)⟩, ⟨58, true, (709109/1000000)⟩, ⟨237, true, (156101/1000000)⟩, ⟨57, true, (192981/500000)⟩, ⟨456, true, (237673/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 32, 33, 36, 38, 39, 41, 44, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [49, 57, 69, 14, 28, 3, 1], ⟨568, true, (375113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 58, 70, 15, 17, 57, 52], ⟨678, true, (100707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [51, 59, 71, 16, 29, 4, 25], ⟨689, true, (97053/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 34, 73, 74, 9, 31], ⟨68, true, (152727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [51, 35, 74, 75, 78, 29, 26], ⟨236, true, (40647/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [51, 4, 1, 75, 20, 32], ⟨69, true, (94773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [52, 5, 2, 76, 74, 58, 29], ⟨169, true, (127817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 24, 23, 37, 75, 59, 30], ⟨179, true, (29687/125000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (29687/125000)⟩, ⟨169, true, (127817/1000000)⟩, ⟨69, true, (94773/1000000)⟩, ⟨236, true, (40647/250000)⟩, ⟨68, true, (152727/1000000)⟩, ⟨689, true, (97053/250000)⟩, ⟨678, true, (100707/1000000)⟩, ⟨568, true, (375113/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 5, 2, 4, 34, 63, 62], ⟨456, true, (119853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [54, 59, 13, 25, 35, 64, 63], ⟨457, true, (8009/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [55, 60, 14, 26, 38, 31], ⟨578, true, (2961/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 72, 77, 40, 31, 30, 65], ⟨579, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 69, 76, 7, 32, 31, 64], ⟨569, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [52, 66, 21, 79, 20, 39, 41], ⟨57, true, (386933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [53, 67, 22, 80, 86, 85, 10], ⟨67, true, (10157/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [54, 68, 23, 81, 28, 6, 14], ⟨567, true, (36027/200000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (36027/200000)⟩, ⟨67, true, (10157/100000)⟩, ⟨57, true, (386933/1000000)⟩, ⟨569, true, (54567/500000)⟩, ⟨579, true, (54567/500000)⟩, ⟨578, true, (2961/31250)⟩, ⟨457, true, (8009/62500)⟩, ⟨456, true, (119853/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [52, 5, 72, 74, 25, 3, 13], ⟨679, true, (92257/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 68, 70, 28, 42, 41, 84], ⟨237, true, (156301/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [50, 68, 10, 69, 23, 45], ⟨78, true, (73219/500000)⟩⟩, ⟨.polynomial 42, [4, 17], ⟨58, true, (709127/1000000)⟩⟩, ⟨.polynomial 43, [5, 18], ⟨89, true, (709127/1000000)⟩⟩, ⟨.polynomial 61, [93, 15, 84], ⟨29, true, (280773/1000000)⟩⟩, ⟨.polynomial 0, [93, 92, 13], ⟨45, true, (212853/500000)⟩⟩, ⟨.polynomial 44, [35, 4, 76], ⟨48, true, (372223/1000000)⟩⟩]
def state37 : List Endpoint := [⟨48, true, (372223/1000000)⟩, ⟨45, true, (212853/500000)⟩, ⟨29, true, (280773/1000000)⟩, ⟨89, true, (709127/1000000)⟩, ⟨58, true, (709127/1000000)⟩, ⟨78, true, (73219/500000)⟩, ⟨237, true, (156301/1000000)⟩, ⟨679, true, (92257/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [93, 20, 34], ⟨18, true, (377397/1000000)⟩⟩, ⟨.polynomial 46, [7, 91, 86], ⟨234, true, (342301/1000000)⟩⟩, ⟨.polynomial 47, [21, 90, 83], ⟨123, true, (87147/250000)⟩⟩, ⟨.polynomial 48, [88, 85, 17], ⟨345, true, (9817/31250)⟩⟩, ⟨.polynomial 62, [86, 84, 17], ⟨358, true, (17547/62500)⟩⟩, ⟨.polynomial 49, [80, 21, 79], ⟨189, true, (52937/125000)⟩⟩, ⟨.polynomial 2, [104, 9, 8, 48, 78], ⟨28, true, (59977/500000)⟩⟩, ⟨.polynomial 4, [102, 11, 7, 101, 78], ⟨68, true, (152733/1000000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (152733/1000000)⟩, ⟨28, true, (59977/500000)⟩, ⟨189, true, (52937/125000)⟩, ⟨358, true, (17547/62500)⟩, ⟨345, true, (9817/31250)⟩, ⟨123, true, (87147/250000)⟩, ⟨234, true, (342301/1000000)⟩, ⟨18, true, (377397/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨68, true, (152733/1000000)⟩, ⟨28, true, (59977/500000)⟩, ⟨189, true, (52937/125000)⟩, ⟨358, true, (17547/62500)⟩, ⟨345, true, (9817/31250)⟩, ⟨123, true, (87147/250000)⟩, ⟨234, true, (342301/1000000)⟩, ⟨18, true, (377397/1000000)⟩, ⟨48, true, (372223/1000000)⟩, ⟨45, true, (212853/500000)⟩, ⟨89, true, (709127/1000000)⟩, ⟨58, true, (709127/1000000)⟩, ⟨78, true, (73219/500000)⟩, ⟨237, true, (156301/1000000)⟩, ⟨679, true, (92257/500000)⟩, ⟨567, true, (36027/200000)⟩, ⟨67, true, (10157/100000)⟩, ⟨57, true, (386933/1000000)⟩, ⟨569, true, (54567/500000)⟩, ⟨579, true, (54567/500000)⟩, ⟨457, true, (8009/62500)⟩, ⟨456, true, (119853/500000)⟩, ⟨169, true, (127817/1000000)⟩, ⟨236, true, (40647/250000)⟩, ⟨689, true, (97053/250000)⟩, ⟨678, true, (100707/1000000)⟩, ⟨135, false, (137247/200000)⟩, ⟨389, true, (304601/1000000)⟩, ⟨25, true, (302357/1000000)⟩, ⟨59, true, (111191/1000000)⟩, ⟨359, true, (6733/40000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 29, 30, 32, 34, 39, 47, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 50, [69, 10, 29, 0, 45], ⟨69, true, (11847/125000)⟩⟩, ⟨.polynomial 5, [7, 59, 6, 5, 37], ⟨235, true, (6739/20000)⟩⟩, ⟨.polynomial 10, [13, 55, 31, 56, 48], ⟨589, true, (14483/125000)⟩⟩, ⟨.polynomial 63, [1, 54, 67, 33, 29], ⟨259, true, (129731/1000000)⟩⟩, ⟨.polynomial 12, [8, 55, 62, 57, 37], ⟨359, true, (168401/1000000)⟩⟩, ⟨.polynomial 14, [6, 8, 16, 71, 42], ⟨38, true, (120949/1000000)⟩⟩, ⟨.polynomial 52, [17, 55, 18, 3, 50], ⟨578, true, (47379/500000)⟩⟩, ⟨.polynomial 16, [14, 56, 17, 57, 38], ⟨78, true, (36611/250000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (36611/250000)⟩, ⟨578, true, (47379/500000)⟩, ⟨38, true, (120949/1000000)⟩, ⟨359, true, (168401/1000000)⟩, ⟨259, true, (129731/1000000)⟩, ⟨589, true, (14483/125000)⟩, ⟨235, true, (6739/20000)⟩, ⟨69, true, (11847/125000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [75, 5, 18, 59, 39], ⟨59, true, (55597/500000)⟩⟩, ⟨.polynomial 53, [15, 78, 13, 80, 7, 79, 49], ⟨36, true, (140359/1000000)⟩⟩, ⟨.polynomial 20, [67, 20, 29, 4, 5, 2, 55], ⟨379, true, (29659/250000)⟩⟩, ⟨.polynomial 21, [69, 73, 62, 34, 6, 74, 45], ⟨256, true, (116401/1000000)⟩⟩, ⟨.polynomial 28, [40, 64, 23, 77, 13, 32, 49], ⟨47, true, (66431/500000)⟩⟩, ⟨.polynomial 55, [71, 78, 77, 73, 18, 33, 55], ⟨147, true, (33887/200000)⟩⟩, ⟨.polynomial 29, [8, 36, 41, 82, 24, 70, 61], ⟨168, true, (131759/1000000)⟩⟩, ⟨.polynomial 56, [24, 39, 69, 14, 23, 33, 60], ⟨469, true, (122683/500000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (122683/500000)⟩, ⟨168, true, (131759/1000000)⟩, ⟨147, true, (33887/200000)⟩, ⟨47, true, (66431/500000)⟩, ⟨256, true, (116401/1000000)⟩, ⟨379, true, (29659/250000)⟩, ⟨36, true, (140359/1000000)⟩, ⟨59, true, (55597/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [22, 38, 77, 78, 21, 0, 55], ⟨369, true, (206439/1000000)⟩⟩, ⟨.polynomial 58, [15, 67, 81, 72, 22, 10, 43], ⟨278, true, (70123/500000)⟩⟩, ⟨.polynomial 31, [89, 87, 6], ⟨25, true, (302401/1000000)⟩⟩, ⟨.polynomial 33, [6, 11, 71], ⟨48, true, (186153/500000)⟩⟩, ⟨.polynomial 35, [88, 20, 5], ⟨18, true, (94373/250000)⟩⟩, ⟨.polynomial 36, [37, 20, 35], ⟨79, true, (19043/50000)⟩⟩, ⟨.polynomial 38, [77, 11, 71], ⟨389, true, (76159/250000)⟩⟩, ⟨.polynomial 65, [38, 16, 48], ⟨568, true, (939/2500)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (939/2500)⟩, ⟨389, true, (76159/250000)⟩, ⟨79, true, (19043/50000)⟩, ⟨18, true, (94373/250000)⟩, ⟨48, true, (186153/500000)⟩, ⟨25, true, (302401/1000000)⟩, ⟨278, true, (70123/500000)⟩, ⟨369, true, (206439/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [28], ⟨135, false, (21433/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 81, 93, 15, 17, 80, 75], ⟨678, true, (12589/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 82, 94, 16, 36, 3, 28], ⟨689, true, (388893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 48, 96, 97, 7, 38], ⟨68, true, (19093/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 49, 97, 98, 101, 34, 26], ⟨236, true, (40667/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [74, 5, 1, 98, 20, 39], ⟨69, true, (47389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 6, 2, 99, 97, 81, 32], ⟨169, true, (64063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 24, 23, 48, 98, 82, 33], ⟨179, true, (29893/125000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (29893/125000)⟩, ⟨169, true, (64063/500000)⟩, ⟨69, true, (47389/500000)⟩, ⟨236, true, (40667/250000)⟩, ⟨68, true, (19093/125000)⟩, ⟨689, true, (388893/1000000)⟩, ⟨678, true, (12589/125000)⟩, ⟨135, false, (21433/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨179, true, (29893/125000)⟩, ⟨169, true, (64063/500000)⟩, ⟨69, true, (47389/500000)⟩, ⟨236, true, (40667/250000)⟩, ⟨68, true, (19093/125000)⟩, ⟨689, true, (388893/1000000)⟩, ⟨678, true, (12589/125000)⟩, ⟨135, false, (21433/31250)⟩, ⟨568, true, (939/2500)⟩, ⟨389, true, (76159/250000)⟩, ⟨79, true, (19043/50000)⟩, ⟨18, true, (94373/250000)⟩, ⟨25, true, (302401/1000000)⟩, ⟨278, true, (70123/500000)⟩, ⟨369, true, (206439/1000000)⟩, ⟨168, true, (131759/1000000)⟩, ⟨147, true, (33887/200000)⟩, ⟨47, true, (66431/500000)⟩, ⟨256, true, (116401/1000000)⟩, ⟨59, true, (55597/500000)⟩, ⟨78, true, (36611/250000)⟩, ⟨38, true, (120949/1000000)⟩, ⟨359, true, (168401/1000000)⟩, ⟨259, true, (129731/1000000)⟩, ⟨589, true, (14483/125000)⟩, ⟨123, true, (87147/250000)⟩, ⟨234, true, (342301/1000000)⟩, ⟨45, true, (212853/500000)⟩, ⟨89, true, (709127/1000000)⟩, ⟨58, true, (709127/1000000)⟩, ⟨237, true, (156301/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 37, 38, 41, 42, 43, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [44, 5, 2, 4, 27, 54, 53], ⟨456, true, (240867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [45, 50, 11, 21, 28, 55, 54], ⟨457, true, (128361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [46, 51, 12, 22, 31, 26], ⟨578, true, (94759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [46, 63, 68, 33, 26, 25, 56], ⟨579, true, (109181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [45, 60, 67, 7, 27, 26, 55], ⟨569, true, (109181/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [43, 57, 18, 70, 17, 32, 34], ⟨57, true, (193723/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [44, 58, 19, 71, 77, 76, 10], ⟨67, true, (25393/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [45, 59, 20, 72, 25, 6, 15], ⟨567, true, (11283/62500)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (11283/62500)⟩, ⟨67, true, (25393/250000)⟩, ⟨57, true, (193723/500000)⟩, ⟨569, true, (109181/1000000)⟩, ⟨579, true, (109181/1000000)⟩, ⟨578, true, (94759/1000000)⟩, ⟨457, true, (128361/1000000)⟩, ⟨456, true, (240867/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [43, 5, 63, 65, 22, 3, 13], ⟨679, true, (184869/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 59, 61, 25, 35, 34, 75], ⟨237, true, (156357/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [41, 59, 10, 60, 21, 38], ⟨78, true, (146457/1000000)⟩⟩, ⟨.polynomial 42, [4, 17], ⟨58, true, (354567/500000)⟩⟩, ⟨.polynomial 43, [5, 18], ⟨89, true, (354567/500000)⟩⟩, ⟨.polynomial 61, [84, 15, 75], ⟨29, true, (140389/500000)⟩⟩, ⟨.polynomial 0, [84, 83, 13], ⟨45, true, (426867/1000000)⟩⟩, ⟨.polynomial 44, [32, 4, 67], ⟨48, true, (372319/1000000)⟩⟩]
def state44 : List Endpoint := [⟨48, true, (372319/1000000)⟩, ⟨45, true, (426867/1000000)⟩, ⟨29, true, (140389/500000)⟩, ⟨89, true, (354567/500000)⟩, ⟨58, true, (354567/500000)⟩, ⟨78, true, (146457/1000000)⟩, ⟨237, true, (156357/1000000)⟩, ⟨679, true, (184869/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [84, 20, 31], ⟨18, true, (377503/1000000)⟩⟩, ⟨.polynomial 46, [7, 82, 77], ⟨234, true, (342357/1000000)⟩⟩, ⟨.polynomial 47, [21, 81, 74], ⟨123, true, (87167/250000)⟩⟩, ⟨.polynomial 48, [79, 76, 17], ⟨345, true, (314361/1000000)⟩⟩, ⟨.polynomial 62, [77, 75, 17], ⟨358, true, (280759/1000000)⟩⟩, ⟨.polynomial 49, [71, 21, 70], ⟨189, true, (53143/125000)⟩⟩, ⟨.polynomial 2, [95, 9, 8, 43, 69], ⟨28, true, (2999/25000)⟩⟩, ⟨.polynomial 4, [93, 11, 7, 92, 69], ⟨68, true, (152747/1000000)⟩⟩]
def state45 : List Endpoint := [⟨68, true, (152747/1000000)⟩, ⟨28, true, (2999/25000)⟩, ⟨189, true, (53143/125000)⟩, ⟨358, true, (280759/1000000)⟩, ⟨345, true, (314361/1000000)⟩, ⟨123, true, (87167/250000)⟩, ⟨234, true, (342357/1000000)⟩, ⟨18, true, (377503/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [93, 11, 43, 0, 69], ⟨69, true, (94779/1000000)⟩⟩, ⟨.polynomial 5, [7, 83, 6, 5, 61], ⟨235, true, (337101/1000000)⟩⟩, ⟨.polynomial 10, [14, 79, 45, 80, 72], ⟨589, true, (23173/200000)⟩⟩, ⟨.polynomial 63, [1, 78, 91, 49, 34], ⟨259, true, (129861/1000000)⟩⟩, ⟨.polynomial 12, [8, 79, 86, 81, 61], ⟨359, true, (42111/250000)⟩⟩, ⟨.polynomial 14, [6, 8, 17, 95, 66], ⟨38, true, (15119/125000)⟩⟩, ⟨.polynomial 52, [18, 79, 19, 3, 74], ⟨578, true, (94761/1000000)⟩⟩, ⟨.polynomial 16, [14, 80, 18, 81, 62], ⟨78, true, (146459/1000000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (146459/1000000)⟩, ⟨578, true, (94761/1000000)⟩, ⟨38, true, (15119/125000)⟩, ⟨359, true, (42111/250000)⟩, ⟨259, true, (129861/1000000)⟩, ⟨589, true, (23173/200000)⟩, ⟨235, true, (337101/1000000)⟩, ⟨69, true, (94779/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 17, [99, 5, 19, 83, 63], ⟨59, true, (22239/200000)⟩⟩, ⟨.polynomial 53, [15, 102, 13, 104, 7, 103, 73], ⟨36, true, (140419/1000000)⟩⟩, ⟨.polynomial 20, [91, 21, 30, 4, 5, 2, 79], ⟨379, true, (59327/500000)⟩⟩, ⟨.polynomial 21, [93, 97, 86, 38, 6, 98, 69], ⟨256, true, (116417/1000000)⟩⟩, ⟨.polynomial 28, [48, 88, 24, 101, 13, 34, 73], ⟨47, true, (1329/10000)⟩⟩, ⟨.polynomial 55, [95, 102, 101, 97, 18, 35, 79], ⟨147, true, (3391/20000)⟩⟩, ⟨.polynomial 29, [8, 39, 47, 106, 25, 94, 85], ⟨168, true, (131809/1000000)⟩⟩, ⟨.polynomial 56, [24, 44, 93, 14, 23, 34, 84], ⟨469, true, (49249/200000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (49249/200000)⟩, ⟨168, true, (131809/1000000)⟩, ⟨147, true, (3391/20000)⟩, ⟨47, true, (1329/10000)⟩, ⟨256, true, (116417/1000000)⟩, ⟨379, true, (59327/500000)⟩, ⟨36, true, (140419/1000000)⟩, ⟨59, true, (22239/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨469, true, (49249/200000)⟩, ⟨168, true, (131809/1000000)⟩, ⟨147, true, (3391/20000)⟩, ⟨47, true, (1329/10000)⟩, ⟨256, true, (116417/1000000)⟩, ⟨379, true, (59327/500000)⟩, ⟨36, true, (140419/1000000)⟩, ⟨59, true, (22239/200000)⟩, ⟨78, true, (146459/1000000)⟩, ⟨578, true, (94761/1000000)⟩, ⟨38, true, (15119/125000)⟩, ⟨359, true, (42111/250000)⟩, ⟨259, true, (129861/1000000)⟩, ⟨589, true, (23173/200000)⟩, ⟨235, true, (337101/1000000)⟩, ⟨69, true, (94779/1000000)⟩, ⟨68, true, (152747/1000000)⟩, ⟨189, true, (53143/125000)⟩, ⟨345, true, (314361/1000000)⟩, ⟨123, true, (87167/250000)⟩, ⟨234, true, (342357/1000000)⟩, ⟨45, true, (426867/1000000)⟩, ⟨89, true, (354567/500000)⟩, ⟨58, true, (354567/500000)⟩, ⟨237, true, (156357/1000000)⟩, ⟨679, true, (184869/1000000)⟩, ⟨567, true, (11283/62500)⟩, ⟨67, true, (25393/250000)⟩, ⟨57, true, (193723/500000)⟩, ⟨456, true, (240867/1000000)⟩, ⟨169, true, (64063/500000)⟩, ⟨678, true, (12589/125000)⟩, ⟨135, false, (21433/31250)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 27, 28, 30, 31, 32, 33, 34, 39, 41, 46, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [20, 30, 63, 64, 19, 0, 41], ⟨369, true, (103473/500000)⟩⟩, ⟨.polynomial 58, [15, 53, 67, 58, 20, 10, 33], ⟨278, true, (35089/250000)⟩⟩, ⟨.polynomial 31, [75, 73, 6], ⟨25, true, (302417/1000000)⟩⟩, ⟨.polynomial 33, [6, 11, 57], ⟨48, true, (372359/1000000)⟩⟩, ⟨.polynomial 35, [74, 20, 5], ⟨18, true, (94389/250000)⟩⟩, ⟨.polynomial 36, [32, 20, 30], ⟨79, true, (19061/50000)⟩⟩, ⟨.polynomial 38, [63, 11, 57], ⟨389, true, (152327/500000)⟩⟩, ⟨.polynomial 65, [33, 16, 38], ⟨568, true, (376001/1000000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (376001/1000000)⟩, ⟨389, true, (152327/500000)⟩, ⟨79, true, (19061/50000)⟩, ⟨18, true, (94389/250000)⟩, ⟨48, true, (372359/1000000)⟩, ⟨25, true, (302417/1000000)⟩, ⟨278, true, (35089/250000)⟩, ⟨369, true, (103473/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [26], ⟨135, false, (685639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 67, 79, 15, 17, 66, 61], ⟨678, true, (50357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [60, 68, 80, 16, 32, 3, 27], ⟨689, true, (97319/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [59, 40, 82, 83, 7, 34], ⟨68, true, (152753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 41, 83, 84, 87, 32, 26], ⟨236, true, (162697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [60, 5, 1, 84, 20, 35], ⟨69, true, (4739/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [61, 6, 2, 85, 83, 67, 31], ⟨169, true, (128301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 24, 23, 43, 84, 68, 32], ⟨179, true, (60017/250000)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (60017/250000)⟩, ⟨169, true, (128301/1000000)⟩, ⟨69, true, (4739/50000)⟩, ⟨236, true, (162697/1000000)⟩, ⟨68, true, (152753/1000000)⟩, ⟨689, true, (97319/250000)⟩, ⟨678, true, (50357/500000)⟩, ⟨135, false, (685639/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 5, 2, 4, 37, 72, 71], ⟨456, true, (241529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [63, 68, 11, 25, 38, 73, 72], ⟨457, true, (32121/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [64, 69, 12, 26, 41, 31], ⟨578, true, (47381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [64, 81, 86, 43, 31, 30, 74], ⟨579, true, (54603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 78, 85, 7, 32, 31, 73], ⟨569, true, (54603/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [61, 75, 19, 88, 18, 42, 44], ⟨57, true, (38773/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [62, 76, 20, 89, 95, 94, 10], ⟨67, true, (50787/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [63, 77, 21, 90, 27, 6, 15], ⟨567, true, (4519/25000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (4519/25000)⟩, ⟨67, true, (50787/500000)⟩, ⟨57, true, (38773/100000)⟩, ⟨569, true, (54603/500000)⟩, ⟨579, true, (54603/500000)⟩, ⟨578, true, (47381/500000)⟩, ⟨457, true, (32121/250000)⟩, ⟨456, true, (241529/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [61, 5, 81, 83, 23, 3, 13], ⟨679, true, (37013/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 77, 79, 27, 45, 44, 93], ⟨237, true, (78187/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [59, 77, 10, 78, 21, 48], ⟨78, true, (73233/500000)⟩⟩, ⟨.polynomial 42, [4, 17], ⟨58, true, (354569/500000)⟩⟩, ⟨.polynomial 43, [5, 18], ⟨89, true, (354569/500000)⟩⟩, ⟨.polynomial 61, [102, 15, 93], ⟨29, true, (14039/50000)⟩⟩, ⟨.polynomial 0, [102, 101, 13], ⟨45, true, (427529/1000000)⟩⟩, ⟨.polynomial 44, [34, 4, 85], ⟨48, true, (186183/500000)⟩⟩]
def state51 : List Endpoint := [⟨48, true, (186183/500000)⟩, ⟨45, true, (427529/1000000)⟩, ⟨29, true, (14039/50000)⟩, ⟨89, true, (354569/500000)⟩, ⟨58, true, (354569/500000)⟩, ⟨78, true, (73233/500000)⟩, ⟨237, true, (78187/500000)⟩, ⟨679, true, (37013/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨48, true, (186183/500000)⟩, ⟨45, true, (427529/1000000)⟩, ⟨29, true, (14039/50000)⟩, ⟨89, true, (354569/500000)⟩, ⟨58, true, (354569/500000)⟩, ⟨78, true, (73233/500000)⟩, ⟨237, true, (78187/500000)⟩, ⟨679, true, (37013/200000)⟩, ⟨567, true, (4519/25000)⟩, ⟨67, true, (50787/500000)⟩, ⟨57, true, (38773/100000)⟩, ⟨569, true, (54603/500000)⟩, ⟨579, true, (54603/500000)⟩, ⟨578, true, (47381/500000)⟩, ⟨457, true, (32121/250000)⟩, ⟨456, true, (241529/1000000)⟩, ⟨179, true, (60017/250000)⟩, ⟨169, true, (128301/1000000)⟩, ⟨69, true, (4739/50000)⟩, ⟨236, true, (162697/1000000)⟩, ⟨68, true, (152753/1000000)⟩, ⟨689, true, (97319/250000)⟩, ⟨678, true, (50357/500000)⟩, ⟨135, false, (685639/1000000)⟩, ⟨389, true, (152327/500000)⟩, ⟨25, true, (302417/1000000)⟩, ⟨168, true, (131809/1000000)⟩, ⟨59, true, (22239/200000)⟩, ⟨38, true, (15119/125000)⟩, ⟨359, true, (42111/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨124, false, (866083/1000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53236519231/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 33, 39, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 45, [67, 20, 26], ⟨18, true, (188781/500000)⟩⟩, ⟨.polynomial 66, [10, 19, 8], ⟨79, true, (381419/1000000)⟩⟩, ⟨.polynomial 46, [8, 66, 61], ⟨234, true, (171187/500000)⟩⟩, ⟨.polynomial 47, [22, 65, 58], ⟨123, true, (348697/1000000)⟩⟩, ⟨.polynomial 48, [63, 60, 18], ⟨345, true, (78621/250000)⟩⟩, ⟨.polynomial 62, [61, 59, 18], ⟨358, true, (140381/500000)⟩⟩, ⟨.polynomial 49, [55, 22, 54], ⟨189, true, (106517/250000)⟩⟩, ⟨.polynomial 2, [79, 10, 9, 35, 53], ⟨28, true, (59981/500000)⟩⟩]
def state52 : List Endpoint := [⟨28, true, (59981/500000)⟩, ⟨189, true, (106517/250000)⟩, ⟨358, true, (140381/500000)⟩, ⟨345, true, (78621/250000)⟩, ⟨123, true, (348697/1000000)⟩, ⟨234, true, (171187/500000)⟩, ⟨79, true, (381419/1000000)⟩, ⟨18, true, (188781/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [77, 12, 8, 76, 53], ⟨68, true, (76377/500000)⟩⟩, ⟨.polynomial 5, [6, 66, 5, 4, 44], ⟨235, true, (84293/250000)⟩⟩, ⟨.polynomial 10, [14, 62, 37, 63, 55], ⟨589, true, (57933/500000)⟩⟩, ⟨.polynomial 63, [1, 61, 74, 40, 34], ⟨259, true, (64967/500000)⟩⟩, ⟨.polynomial 12, [7, 62, 69, 64, 44], ⟨359, true, (42117/250000)⟩⟩, ⟨.polynomial 14, [5, 7, 17, 78, 49], ⟨38, true, (60477/500000)⟩⟩, ⟨.polynomial 52, [18, 62, 19, 3, 57], ⟨578, true, (94763/1000000)⟩⟩, ⟨.polynomial 16, [14, 63, 18, 64, 45], ⟨78, true, (36617/250000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (36617/250000)⟩, ⟨578, true, (94763/1000000)⟩, ⟨38, true, (60477/500000)⟩, ⟨359, true, (42117/250000)⟩, ⟨259, true, (64967/500000)⟩, ⟨589, true, (57933/500000)⟩, ⟨235, true, (84293/250000)⟩, ⟨68, true, (76377/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 17, [82, 5, 19, 66, 46], ⟨59, true, (27799/250000)⟩⟩, ⟨.polynomial 53, [14, 85, 12, 87, 7, 86, 56], ⟨36, true, (140449/1000000)⟩⟩, ⟨.polynomial 20, [74, 21, 30, 4, 5, 2, 62], ⟨379, true, (14833/125000)⟩⟩, ⟨.polynomial 21, [76, 80, 69, 38, 6, 81, 52], ⟨256, true, (14553/125000)⟩⟩, ⟨.polynomial 28, [45, 71, 24, 84, 12, 34, 56], ⟨47, true, (132921/1000000)⟩⟩, ⟨.polynomial 55, [78, 85, 84, 80, 17, 35, 62], ⟨147, true, (169613/1000000)⟩⟩, ⟨.polynomial 29, [8, 39, 46, 89, 25, 77, 68], ⟨168, true, (131837/1000000)⟩⟩, ⟨.polynomial 56, [24, 44, 76, 41, 23, 34, 67], ⟨469, true, (246743/1000000)⟩⟩]
def state54 : List Endpoint := [⟨469, true, (246743/1000000)⟩, ⟨168, true, (131837/1000000)⟩, ⟨147, true, (169613/1000000)⟩, ⟨47, true, (132921/1000000)⟩, ⟨256, true, (14553/125000)⟩, ⟨379, true, (14833/125000)⟩, ⟨36, true, (140449/1000000)⟩, ⟨59, true, (27799/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [21, 41, 84, 85, 20, 0, 62], ⟨369, true, (103613/500000)⟩⟩, ⟨.polynomial 58, [15, 74, 88, 79, 21, 10, 48], ⟨278, true, (28083/200000)⟩⟩, ⟨.polynomial 31, [96, 94, 6], ⟨25, true, (37803/125000)⟩⟩, ⟨.polynomial 33, [6, 11, 78], ⟨48, true, (372389/1000000)⟩⟩, ⟨.polynomial 35, [95, 19, 5], ⟨18, true, (377591/1000000)⟩⟩, ⟨.polynomial 38, [83, 10, 77], ⟨389, true, (38083/125000)⟩⟩, ⟨.polynomial 65, [38, 15, 52], ⟨568, true, (376237/1000000)⟩⟩, ⟨.polynomial 41, [26], ⟨135, false, (171379/250000)⟩⟩]
def state55 : List Endpoint := [⟨135, false, (171379/250000)⟩, ⟨568, true, (376237/1000000)⟩, ⟨389, true, (38083/125000)⟩, ⟨18, true, (377591/1000000)⟩, ⟨48, true, (372389/1000000)⟩, ⟨25, true, (37803/125000)⟩, ⟨278, true, (28083/200000)⟩, ⟨369, true, (103613/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨135, false, (171379/250000)⟩, ⟨568, true, (376237/1000000)⟩, ⟨389, true, (38083/125000)⟩, ⟨18, true, (377591/1000000)⟩, ⟨48, true, (372389/1000000)⟩, ⟨25, true, (37803/125000)⟩, ⟨278, true, (28083/200000)⟩, ⟨369, true, (103613/500000)⟩, ⟨147, true, (169613/1000000)⟩, ⟨256, true, (14553/125000)⟩, ⟨36, true, (140449/1000000)⟩, ⟨59, true, (27799/250000)⟩, ⟨78, true, (36617/250000)⟩, ⟨578, true, (94763/1000000)⟩, ⟨38, true, (60477/500000)⟩, ⟨359, true, (42117/250000)⟩, ⟨259, true, (64967/500000)⟩, ⟨589, true, (57933/500000)⟩, ⟨235, true, (84293/250000)⟩, ⟨189, true, (106517/250000)⟩, ⟨123, true, (348697/1000000)⟩, ⟨234, true, (171187/500000)⟩, ⟨79, true, (381419/1000000)⟩, ⟨45, true, (427529/1000000)⟩, ⟨89, true, (354569/500000)⟩, ⟨58, true, (354569/500000)⟩, ⟨237, true, (78187/500000)⟩, ⟨67, true, (50787/500000)⟩, ⟨57, true, (38773/100000)⟩, ⟨456, true, (241529/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (93089741813/200000000000)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨123, false, (644458422881/1000000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨234, false, (644458422881/1000000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 33, 35, 36, 38, 41, 42, 47, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [46, 54, 65, 10, 12, 53, 48], ⟨678, true, (20143/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [47, 55, 66, 11, 25, 3, 20], ⟨689, true, (38949/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [46, 31, 68, 69, 6, 27], ⟨68, true, (76379/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [47, 32, 69, 70, 73, 24, 21], ⟨236, true, (162709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [47, 5, 1, 70, 15, 28], ⟨69, true, (94781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [48, 6, 2, 71, 69, 54, 24], ⟨169, true, (128399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [49, 19, 18, 34, 70, 55, 25], ⟨179, true, (48117/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [49, 5, 2, 4, 30, 59, 58], ⟨456, true, (48381/200000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (48381/200000)⟩, ⟨179, true, (48117/200000)⟩, ⟨169, true, (128399/1000000)⟩, ⟨69, true, (94781/1000000)⟩, ⟨236, true, (162709/1000000)⟩, ⟨68, true, (76379/500000)⟩, ⟨689, true, (38949/100000)⟩, ⟨678, true, (20143/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [50, 55, 30, 20, 31, 60, 59], ⟨457, true, (64277/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [51, 56, 31, 21, 34, 26], ⟨578, true, (23691/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [51, 68, 72, 36, 26, 25, 61], ⟨579, true, (5461/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 65, 71, 7, 27, 26, 60], ⟨569, true, (5461/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [49, 62, 18, 74, 17, 35, 37], ⟨57, true, (38789/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [50, 63, 19, 75, 22, 5, 14], ⟨567, true, (45223/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [48, 4, 67, 69, 21, 2, 12], ⟨679, true, (185173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [46, 63, 65, 23, 36, 35, 78], ⟨237, true, (7819/50000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (7819/50000)⟩, ⟨679, true, (185173/1000000)⟩, ⟨567, true, (45223/250000)⟩, ⟨57, true, (38789/100000)⟩, ⟨569, true, (5461/50000)⟩, ⟨579, true, (5461/50000)⟩, ⟨578, true, (23691/250000)⟩, ⟨457, true, (64277/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [46, 63, 9, 64, 19, 40], ⟨78, true, (18309/125000)⟩⟩, ⟨.polynomial 42, [44, 16], ⟨58, true, (709139/1000000)⟩⟩, ⟨.polynomial 43, [45, 17], ⟨89, true, (709139/1000000)⟩⟩, ⟨.polynomial 61, [87, 14, 78], ⟨29, true, (280781/1000000)⟩⟩, ⟨.polynomial 0, [87, 86, 12], ⟨45, true, (85581/200000)⟩⟩, ⟨.polynomial 66, [48, 16, 6], ⟨79, true, (47691/125000)⟩⟩, ⟨.polynomial 46, [6, 84, 80], ⟨234, true, (17119/50000)⟩⟩, ⟨.polynomial 47, [19, 83, 77], ⟨123, true, (348709/1000000)⟩⟩]
def state58 : List Endpoint := [⟨123, true, (348709/1000000)⟩, ⟨234, true, (17119/50000)⟩, ⟨79, true, (47691/125000)⟩, ⟨45, true, (85581/200000)⟩, ⟨29, true, (280781/1000000)⟩, ⟨89, true, (709139/1000000)⟩, ⟨58, true, (709139/1000000)⟩, ⟨78, true, (18309/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨123, true, (348709/1000000)⟩, ⟨234, true, (17119/50000)⟩, ⟨79, true, (47691/125000)⟩, ⟨45, true, (85581/200000)⟩, ⟨29, true, (280781/1000000)⟩, ⟨89, true, (709139/1000000)⟩, ⟨58, true, (709139/1000000)⟩, ⟨78, true, (18309/125000)⟩, ⟨567, true, (45223/250000)⟩, ⟨57, true, (38789/100000)⟩, ⟨579, true, (5461/50000)⟩, ⟨578, true, (23691/250000)⟩, ⟨457, true, (64277/500000)⟩, ⟨456, true, (48381/200000)⟩, ⟨179, true, (48117/200000)⟩, ⟨169, true, (128399/1000000)⟩, ⟨69, true, (94781/1000000)⟩, ⟨236, true, (162709/1000000)⟩, ⟨68, true, (76379/500000)⟩, ⟨678, true, (20143/200000)⟩, ⟨135, false, (171379/250000)⟩, ⟨389, true, (38083/125000)⟩, ⟨25, true, (37803/125000)⟩, ⟨38, true, (60477/500000)⟩, ⟨589, true, (57933/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (46319/62500)⟩, ⟨145, false, (46763480769/100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨248, false, (2531657583/3906250000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨235, false, (744107/1000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨13, false, (8055754161/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 38, 41, 54, 55, 56, 57, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [50, 47, 12], ⟨345, true, (157277/500000)⟩⟩, ⟨.polynomial 62, [48, 46, 12], ⟨358, true, (70191/250000)⟩⟩, ⟨.polynomial 67, [10, 13, 21], ⟨568, true, (376371/1000000)⟩⟩, ⟨.polynomial 49, [43, 17, 42], ⟨189, true, (85317/200000)⟩⟩, ⟨.polynomial 2, [66, 9, 8, 27, 41], ⟨28, true, (119963/1000000)⟩⟩, ⟨.polynomial 5, [6, 53, 5, 4, 34], ⟨235, true, (42151/125000)⟩⟩, ⟨.polynomial 12, [5, 47, 54, 49, 33], ⟨359, true, (84241/500000)⟩⟩, ⟨.polynomial 14, [2, 5, 13, 62, 37], ⟨38, true, (24191/200000)⟩⟩]
def state59 : List Endpoint := [⟨38, true, (24191/200000)⟩, ⟨359, true, (84241/500000)⟩, ⟨235, true, (42151/125000)⟩, ⟨28, true, (119963/1000000)⟩, ⟨189, true, (85317/200000)⟩, ⟨568, true, (376371/1000000)⟩, ⟨358, true, (70191/250000)⟩, ⟨345, true, (157277/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [9, 66, 7, 68, 2, 67, 40], ⟨36, true, (28093/200000)⟩⟩, ⟨.polynomial 20, [56, 14, 19, 1, 2, 16, 44], ⟨379, true, (118669/1000000)⟩⟩, ⟨.polynomial 21, [58, 61, 51, 27, 3, 62, 38], ⟨256, true, (29107/250000)⟩⟩, ⟨.polynomial 28, [33, 53, 17, 65, 6, 23, 41], ⟨47, true, (33233/250000)⟩⟩, ⟨.polynomial 55, [60, 66, 65, 62, 12, 24, 45], ⟨147, true, (10603/62500)⟩⟩, ⟨.polynomial 29, [5, 28, 34, 70, 18, 59, 50], ⟨168, true, (131853/1000000)⟩⟩, ⟨.polynomial 58, [8, 54, 67, 59, 14, 25, 34], ⟨278, true, (140447/1000000)⟩⟩, ⟨.polynomial 31, [75, 73, 4], ⟨25, true, (75607/250000)⟩⟩]
def state60 : List Endpoint := [⟨25, true, (75607/250000)⟩, ⟨278, true, (140447/1000000)⟩, ⟨168, true, (131853/1000000)⟩, ⟨147, true, (10603/62500)⟩, ⟨47, true, (33233/250000)⟩, ⟨256, true, (29107/250000)⟩, ⟨379, true, (118669/1000000)⟩, ⟨36, true, (28093/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 33, [4, 23, 58], ⟨48, true, (93101/250000)⟩⟩, ⟨.polynomial 35, [74, 35, 3], ⟨18, true, (377611/1000000)⟩⟩, ⟨.polynomial 38, [63, 8, 57], ⟨389, true, (304669/1000000)⟩⟩, ⟨.polynomial 41, [18], ⟨135, false, (342723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 66, 77, 11, 27, 65, 60], ⟨678, true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 67, 78, 12, 26, 2, 17], ⟨689, true, (389609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 35, 80, 81, 5, 28], ⟨68, true, (3819/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 36, 81, 82, 85, 24, 17], ⟨236, true, (32543/200000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (32543/200000)⟩, ⟨68, true, (3819/25000)⟩, ⟨689, true, (389609/1000000)⟩, ⟨678, true, (25179/250000)⟩, ⟨135, false, (342723/500000)⟩, ⟨389, true, (304669/1000000)⟩, ⟨18, true, (377611/1000000)⟩, ⟨48, true, (93101/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [59, 21, 1, 82, 80, 65, 20], ⟨169, true, (64227/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 36, 32, 34, 81, 66, 21], ⟨179, true, (1927/8000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [60, 4, 42, 3, 29, 70, 69], ⟨456, true, (121059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 66, 29, 34, 30, 71, 70], ⟨457, true, (64297/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [59, 70, 13, 82, 12, 31, 34], ⟨57, true, (19399/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [60, 71, 14, 83, 89, 88, 6], ⟨67, true, (4063/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 70, 72, 17, 31, 30, 85], ⟨237, true, (78191/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [56, 70, 5, 71, 13, 36], ⟨78, true, (5859/40000)⟩⟩]
def state62 : List Endpoint := [⟨78, true, (5859/40000)⟩, ⟨237, true, (78191/500000)⟩, ⟨67, true, (4063/40000)⟩, ⟨57, true, (19399/50000)⟩, ⟨457, true, (64297/500000)⟩, ⟨456, true, (121059/500000)⟩, ⟨179, true, (1927/8000)⟩, ⟨169, true, (64227/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨78, true, (5859/40000)⟩, ⟨237, true, (78191/500000)⟩, ⟨67, true, (4063/40000)⟩, ⟨57, true, (19399/50000)⟩, ⟨457, true, (64297/500000)⟩, ⟨456, true, (121059/500000)⟩, ⟨179, true, (1927/8000)⟩, ⟨169, true, (64227/500000)⟩, ⟨236, true, (32543/200000)⟩, ⟨678, true, (25179/250000)⟩, ⟨135, false, (342723/500000)⟩, ⟨389, true, (304669/1000000)⟩, ⟨25, true, (75607/250000)⟩, ⟨47, true, (33233/250000)⟩, ⟨38, true, (24191/200000)⟩, ⟨29, true, (280781/1000000)⟩, ⟨589, true, (57933/500000)⟩, ⟨189, false, (69/100)⟩, ⟨134, false, (866083/1000000)⟩, ⟨258, false, (823702912361/1000000000000)⟩, ⟨245, false, (131641152567/200000000000)⟩, ⟨89, false, (875021/1000000)⟩, ⟨58, false, (875021/1000000)⟩, ⟨45, false, (329219721253/500000000000)⟩, ⟨39, false, (1832268958409/2200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106526459217/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (342730094547/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 16, 20, 24, 36, 56, 57, 61, 62, 64, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 42, [2, 9], ⟨58, true, (709141/1000000)⟩⟩, ⟨.polynomial 43, [3, 10], ⟨89, true, (709141/1000000)⟩⟩, ⟨.polynomial 44, [15, 2, 30], ⟨48, true, (372407/1000000)⟩⟩, ⟨.polynomial 46, [4, 41, 37], ⟨234, true, (171191/500000)⟩⟩, ⟨.polynomial 47, [12, 40, 34], ⟨123, true, (69743/200000)⟩⟩, ⟨.polynomial 68, [41, 40, 12], ⟨129, true, (157227/500000)⟩⟩, ⟨.polynomial 48, [40, 37, 10], ⟨345, true, (157297/500000)⟩⟩, ⟨.polynomial 49, [33, 13, 32], ⟨189, true, (683/1600)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (683/1600)⟩, ⟨345, true, (157297/500000)⟩, ⟨129, true, (157227/500000)⟩, ⟨123, true, (69743/200000)⟩, ⟨234, true, (171191/500000)⟩, ⟨48, true, (372407/1000000)⟩, ⟨89, true, (709141/1000000)⟩, ⟨58, true, (709141/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 2, [54, 6, 23, 22, 32], ⟨28, true, (29991/250000)⟩⟩, ⟨.polynomial 4, [52, 8, 6, 51, 32], ⟨68, true, (152761/1000000)⟩⟩, ⟨.polynomial 5, [6, 42, 5, 3, 28], ⟨235, true, (337227/1000000)⟩⟩, ⟨.polynomial 52, [10, 36, 11, 27, 32], ⟨578, true, (18953/200000)⟩⟩, ⟨.polynomial 53, [8, 54, 5, 56, 1, 55, 32], ⟨36, true, (70237/500000)⟩⟩, ⟨.polynomial 28, [25, 41, 12, 51, 4, 17, 32], ⟨47, true, (132939/1000000)⟩⟩, ⟨.polynomial 29, [28, 21, 25, 55, 12, 44, 38], ⟨168, true, (65931/500000)⟩⟩, ⟨.polynomial 58, [4, 41, 52, 44, 10, 3, 25], ⟨278, true, (70233/500000)⟩⟩]
def state64 : List Endpoint := [⟨278, true, (70233/500000)⟩, ⟨168, true, (65931/500000)⟩, ⟨47, true, (132939/1000000)⟩, ⟨36, true, (70237/500000)⟩, ⟨578, true, (18953/200000)⟩, ⟨235, true, (337227/1000000)⟩, ⟨68, true, (152761/1000000)⟩, ⟨28, true, (29991/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [3, 57, 46], ⟨13, true, (163237/500000)⟩⟩, ⟨.polynomial 33, [3, 17, 45], ⟨48, true, (186207/500000)⟩⟩, ⟨.polynomial 35, [59, 8, 3], ⟨18, true, (377623/1000000)⟩⟩, ⟨.polynomial 70, [57, 3, 47], ⟨248, true, (163233/500000)⟩⟩, ⟨.polynomial 59, [51, 49, 8], ⟨358, true, (56153/200000)⟩⟩, ⟨.polynomial 41, [14], ⟨135, false, (342703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [45, 27, 64, 65, 4, 21], ⟨68, true, (76381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [45, 11, 23, 26, 63, 50, 15], ⟨179, true, (120519/500000)⟩⟩]
def state65 : List Endpoint := [⟨179, true, (120519/500000)⟩, ⟨68, true, (76381/500000)⟩, ⟨135, false, (342703/500000)⟩, ⟨358, true, (56153/200000)⟩, ⟨248, true, (163233/500000)⟩, ⟨18, true, (377623/1000000)⟩, ⟨48, true, (186207/500000)⟩, ⟨13, true, (163237/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨179, true, (120519/500000)⟩, ⟨68, true, (76381/500000)⟩, ⟨135, false, (342703/500000)⟩, ⟨358, true, (56153/200000)⟩, ⟨248, true, (163233/500000)⟩, ⟨18, true, (377623/1000000)⟩, ⟨48, true, (186207/500000)⟩, ⟨13, true, (163237/500000)⟩, ⟨345, true, (157297/500000)⟩, ⟨129, true, (157227/500000)⟩, ⟨234, true, (171191/500000)⟩, ⟨89, true, (709141/1000000)⟩, ⟨58, true, (709141/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 20, 22, 23, 41, 49, 50, 51, 52, 54, 55, 57, 59, 62, 63, 65, 69, 70] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [13, 14, 0, 15, 5, 11], ⟨78, true, (36619/250000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (36619/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-163237/500000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-709141/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-709141/1000000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-377623/1000000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-157227/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-56153/200000),[])]
def factor6 : Polynomial := [((342703/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((342703/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-76381/500000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-36619/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-171191/500000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-186207/500000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-163233/500000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (163237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((163237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (709141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((709141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (709141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((709141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (377623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((377623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (157227/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((157227/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (56153/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((56153/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (157297/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((157297/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (342703/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((342703/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (76381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((76381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (36619/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((36619/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (171191/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((171191/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (186207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((186207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (163233/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((163233/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((63933/500000),(57929/125000)), ((26221/200000),(12903/31250)), ((556367/1000000),(428727/500000)), ((21509/40000),(159163/200000)), ((535943/1000000),(159163/200000)), ((271597/500000),(26163/31250)), ((130903/1000000),(105119/250000)), ((279531/1000000),(600943/1000000)), ((636907/1000000),(431263/500000)), ((1093/4000),(569407/1000000)), ((827767/1000000),1), ((63933/500000),(427963/1000000)), ((112253/500000),(31657/55000)), ((13058/15625),1)]

def box0 : Box := [((124979/1000000),(24423/50000)), ((7843/62500),(462757/1000000)), ((268267/500000),(864407/1000000)), ((106413/200000),(866083/1000000)), ((532029/1000000),(163267/200000)), ((534367/1000000),(866083/1000000)), ((62739/500000),(220667/500000)), ((68803/250000),(634191/1000000)), ((313307/500000),(27329/31250)), ((261939/1000000),(635537/1000000)), ((815331/1000000),1), ((124979/1000000),(436767/1000000)), ((92613/500000),(31657/55000)), ((20853/25000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(490651/1000000)⟩, ⟨1,11,false,(436767/1000000)⟩, ⟨2,13,true,(20853/25000)⟩, ⟨3,0,false,(24423/50000)⟩, ⟨4,12,true,(92613/500000)⟩, ⟨5,2,false,(864407/1000000)⟩, ⟨5,10,true,(815331/1000000)⟩, ⟨6,4,false,(163267/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124979/1000000),(24423/50000)), ((7843/62500),(462757/1000000)), ((268267/500000),(864407/1000000)), ((106413/200000),(866083/1000000)), ((532029/1000000),(81513/100000)), ((534367/1000000),(852359/1000000)), ((7991/62500),(220667/500000)), ((277741/1000000),(618697/1000000)), ((313307/500000),(54657/62500)), ((54291/200000),(31773/50000)), ((815331/1000000),1), ((124979/1000000),(436767/1000000)), ((92613/500000),(31657/55000)), ((20853/25000),1)]
def cutGroup1 : List Cut := [⟨7,4,false,(81513/100000)⟩, ⟨8,5,false,(852359/1000000)⟩, ⟨9,6,true,(7991/62500)⟩, ⟨10,7,false,(618697/1000000)⟩, ⟨11,7,true,(277741/1000000)⟩, ⟨12,8,false,(54657/62500)⟩, ⟨13,9,true,(54291/200000)⟩, ⟨14,9,false,(31773/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125859/1000000),(24423/50000)), ((128011/1000000),(462757/1000000)), ((268267/500000),(864407/1000000)), ((106413/200000),(81513/100000)), ((106413/200000),(81513/100000)), ((534367/1000000),(852359/1000000)), ((7991/62500),(219781/500000)), ((277741/1000000),(618697/1000000)), ((626671/1000000),(54657/62500)), ((54291/200000),(31773/50000)), ((815331/1000000),1), ((125859/1000000),(436767/1000000)), ((92613/500000),(31657/55000)), ((20853/25000),1)]
def cutGroup2 : List Cut := [⟨15,6,false,(219781/500000)⟩, ⟨16,8,true,(626671/1000000)⟩, ⟨17,3,false,(852359/1000000)⟩, ⟨18,0,true,(125859/1000000)⟩, ⟨19,11,true,(125859/1000000)⟩, ⟨20,1,true,(128011/1000000)⟩, ⟨21,3,false,(81513/100000)⟩, ⟨21,4,true,(106413/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12629/100000),(237337/500000)), ((64043/500000),(53529/125000)), ((21827/40000),(864407/1000000)), ((106897/200000),(81513/100000)), ((106413/200000),(81513/100000)), ((538069/1000000),(852359/1000000)), ((7991/62500),(219781/500000)), ((277741/1000000),(618697/1000000)), ((626671/1000000),(54657/62500)), ((54291/200000),(31773/50000)), ((815331/1000000),1), ((125859/1000000),(435593/1000000)), ((92613/500000),(31657/55000)), ((20853/25000),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(21827/40000)⟩, ⟨22,5,true,(538069/1000000)⟩, ⟨23,1,false,(53529/125000)⟩, ⟨23,3,true,(106897/200000)⟩, ⟨24,0,true,(12629/100000)⟩, ⟨25,1,true,(64043/500000)⟩, ⟨0,0,false,(237337/500000)⟩, ⟨1,11,false,(435593/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12629/100000),(237337/500000)), ((64043/500000),(53529/125000)), ((548119/1000000),(107961/125000)), ((106897/200000),(81513/100000)), ((106413/200000),(803267/1000000)), ((538069/1000000),(852359/1000000)), ((7991/62500),(219781/500000)), ((277741/1000000),(618697/1000000)), ((626671/1000000),(54657/62500)), ((54291/200000),(31773/50000)), ((82189/100000),1), ((126303/1000000),(435593/1000000)), ((8671/40000),(31657/55000)), ((417591/500000),1)]
def cutGroup4 : List Cut := [⟨2,13,true,(417591/500000)⟩, ⟨26,11,true,(126303/1000000)⟩, ⟨27,2,true,(548119/1000000)⟩, ⟨4,12,true,(8671/40000)⟩, ⟨5,2,false,(107961/125000)⟩, ⟨5,10,true,(82189/100000)⟩, ⟨6,4,false,(402489/500000)⟩, ⟨7,4,false,(803267/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12629/100000),(237337/500000)), ((64043/500000),(53529/125000)), ((548119/1000000),(107961/125000)), ((106897/200000),(81513/100000)), ((106413/200000),(803267/1000000)), ((538069/1000000),(841431/1000000)), ((32511/250000),(424683/1000000)), ((279053/1000000),(607061/1000000)), ((626671/1000000),(216247/250000)), ((136387/500000),(582249/1000000)), ((82189/100000),1), ((126303/1000000),(435593/1000000)), ((8671/40000),(31657/55000)), ((417591/500000),1)]
def cutGroup5 : List Cut := [⟨8,5,false,(841431/1000000)⟩, ⟨9,6,true,(32511/250000)⟩, ⟨10,7,false,(607061/1000000)⟩, ⟨11,7,true,(279053/1000000)⟩, ⟨12,8,false,(216247/250000)⟩, ⟨13,9,true,(136387/500000)⟩, ⟨14,9,false,(582249/1000000)⟩, ⟨15,6,false,(424683/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126427/1000000),(237337/500000)), ((130069/1000000),(53529/125000)), ((553157/1000000),(107961/125000)), ((106897/200000),(803267/1000000)), ((106897/200000),(803267/1000000)), ((538903/1000000),(841431/1000000)), ((32511/250000),(424683/1000000)), ((279053/1000000),(607061/1000000)), ((631771/1000000),(216247/250000)), ((136387/500000),(582249/1000000)), ((82189/100000),1), ((126427/1000000),(435593/1000000)), ((8671/40000),(31657/55000)), ((417591/500000),1)]
def cutGroup6 : List Cut := [⟨16,8,true,(631771/1000000)⟩, ⟨18,0,true,(126427/1000000)⟩, ⟨19,11,true,(126427/1000000)⟩, ⟨20,1,true,(130069/1000000)⟩, ⟨21,3,false,(803267/1000000)⟩, ⟨21,4,true,(106897/200000)⟩, ⟨22,2,true,(553157/1000000)⟩, ⟨22,5,true,(538903/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7923/62500),(57929/125000)), ((130131/1000000),(419579/1000000)), ((553157/1000000),(107961/125000)), ((535943/1000000),(803267/1000000)), ((106897/200000),(803267/1000000)), ((538903/1000000),(841431/1000000)), ((32511/250000),(424683/1000000)), ((279053/1000000),(607061/1000000)), ((631771/1000000),(216247/250000)), ((136387/500000),(582249/1000000)), ((82189/100000),1), ((126779/1000000),(430853/1000000)), ((8671/40000),(31657/55000)), ((13058/15625),1)]
def cutGroup7 : List Cut := [⟨23,1,false,(419579/1000000)⟩, ⟨23,3,true,(535943/1000000)⟩, ⟨24,0,true,(7923/62500)⟩, ⟨25,1,true,(130131/1000000)⟩, ⟨0,0,false,(57929/125000)⟩, ⟨28,11,false,(430853/1000000)⟩, ⟨2,13,true,(13058/15625)⟩, ⟨26,11,true,(126779/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7923/62500),(57929/125000)), ((130131/1000000),(419579/1000000)), ((556367/1000000),(428727/500000)), ((535943/1000000),(803267/1000000)), ((106897/200000),(159163/200000)), ((538903/1000000),(841431/1000000)), ((32511/250000),(424683/1000000)), ((279053/1000000),(607061/1000000)), ((631771/1000000),(216247/250000)), ((136387/500000),(582249/1000000)), ((827767/1000000),1), ((126779/1000000),(427963/1000000)), ((112253/500000),(31657/55000)), ((13058/15625),1)]
def cutGroup8 : List Cut := [⟨27,2,true,(556367/1000000)⟩, ⟨29,11,false,(427963/1000000)⟩, ⟨4,12,true,(112253/500000)⟩, ⟨30,2,false,(431263/500000)⟩, ⟨5,2,false,(428727/500000)⟩, ⟨5,10,true,(827767/1000000)⟩, ⟨6,4,false,(398569/500000)⟩, ⟨7,4,false,(159163/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((7923/62500),(57929/125000)), ((130131/1000000),(419579/1000000)), ((556367/1000000),(428727/500000)), ((535943/1000000),(803267/1000000)), ((106897/200000),(159163/200000)), ((538903/1000000),(26163/31250)), ((130903/1000000),(105119/250000)), ((279531/1000000),(600943/1000000)), ((631771/1000000),(431263/500000)), ((1093/4000),(569407/1000000)), ((827767/1000000),1), ((126779/1000000),(427963/1000000)), ((112253/500000),(31657/55000)), ((13058/15625),1)]
def cutGroup9 : List Cut := [⟨8,5,false,(26163/31250)⟩, ⟨9,6,true,(130903/1000000)⟩, ⟨10,7,false,(600943/1000000)⟩, ⟨11,7,true,(279531/1000000)⟩, ⟨12,8,false,(431263/500000)⟩, ⟨13,9,true,(1093/4000)⟩, ⟨14,9,false,(569407/1000000)⟩, ⟨15,6,false,(105119/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63933/500000),(57929/125000)), ((26221/200000),(12903/31250)), ((556367/1000000),(428727/500000)), ((535943/1000000),(159163/200000)), ((535943/1000000),(159163/200000)), ((271597/500000),(26163/31250)), ((130903/1000000),(105119/250000)), ((279531/1000000),(600943/1000000)), ((636907/1000000),(431263/500000)), ((1093/4000),(569407/1000000)), ((827767/1000000),1), ((63933/500000),(427963/1000000)), ((112253/500000),(31657/55000)), ((13058/15625),1)]
def cutGroup10 : List Cut := [⟨16,8,true,(636907/1000000)⟩, ⟨18,0,true,(63933/500000)⟩, ⟨19,11,true,(63933/500000)⟩, ⟨20,1,true,(26221/200000)⟩, ⟨21,3,false,(159163/200000)⟩, ⟨21,4,true,(535943/1000000)⟩, ⟨22,5,true,(271597/500000)⟩, ⟨23,1,false,(12903/31250)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,3,true,(21509/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-33022692049/250000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-204083298623/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-6053796883/34375000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-314932647/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-5974240967/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-117252631567/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-70898544249/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-130039576093/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-15452167521/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((85863805531/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-291028344627/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1639626393/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-182505806247/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2910401089/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (25297462133/55000000000)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨389, false, (585657229143/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨18, false, (14187/20000)⟩, ⟨58, false, (436067/500000)⟩, ⟨48, false, (667949/1000000)⟩, ⟨14, false, (14187/20000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨35, false, (424786233813/500000000000)⟩, ⟨25, false, (73794114751/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (9888345119/40000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (7906002363/50000000000)⟩, ⟨145, true, (184972576143/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨249, true, (496625310021/1375000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (16904245993/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (4794065369/50000000000)⟩, ⟨35, true, (4272670819/7812500000)⟩, ⟨34, true, (355898022253/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (36320112839/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (25297462133/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((25297462133/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (675079618433/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((675079618433/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (92231662447/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((92231662447/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (585657229143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((585657229143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (56546714539/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((56546714539/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (814181849833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((814181849833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11497168139/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11497168139/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (204282496073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((204282496073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (116075509271/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((116075509271/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (166357624379/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((166357624379/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (13024069729/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((13024069729/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (19003468887/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((19003468887/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (726349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((726349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (115607885887/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((115607885887/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (436067/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((436067/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (14187/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((14187/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436067/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436067/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (667949/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((667949/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (14187/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((14187/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (652472937963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((652472937963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2258883361899/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2258883361899/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (6082349949/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((6082349949/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (424786233813/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((424786233813/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (73794114751/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((73794114751/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (9888345119/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-9888345119/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (7906002363/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-7906002363/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (184972576143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-184972576143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8426057819/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8426057819/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (269252292037/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-269252292037/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87752643143/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87752643143/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (496625310021/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-496625310021/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (16904245993/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-16904245993/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (4794065369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-4794065369/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (4272670819/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-4272670819/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (355898022253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-355898022253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (36320112839/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-36320112839/200000000000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (-1,[78, 589]), (1,[89, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 6 0 1 8 9
def clause : Clause := [[(-1,[18, 569]), (-1,[189, 56]), (1,[89, 156]), (-1,[19, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 69, 39], ⟨45, true, (8603/25000)⟩⟩, ⟨.polynomial 1, [35, 33, 31], ⟨158, true, (54151/125000)⟩⟩, ⟨.polynomial 2, [82, 62, 77, 74, 24], ⟨28, true, (111141/1000000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 74, 24], ⟨36, true, (3217/25000)⟩⟩, ⟨.polynomial 4, [75, 71, 74, 73, 25], ⟨68, true, (69343/500000)⟩⟩, ⟨.polynomial 5, [64, 51, 63, 54, 12], ⟨235, true, (701/2500)⟩⟩, ⟨.polynomial 6, [65, 51, 0, 53, 14], ⟨237, true, (113123/1000000)⟩⟩, ⟨.polynomial 7, [55, 52, 54, 53, 15], ⟨137, true, (217951/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (217951/1000000)⟩, ⟨237, true, (113123/1000000)⟩, ⟨235, true, (701/2500)⟩, ⟨68, true, (69343/500000)⟩, ⟨36, true, (3217/25000)⟩, ⟨28, true, (111141/1000000)⟩, ⟨158, true, (54151/125000)⟩, ⟨45, true, (8603/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 55, 63, 56, 23], ⟨147, true, (173669/1000000)⟩⟩, ⟨.polynomial 9, [76, 45, 75, 46, 30], ⟨589, true, (56087/500000)⟩⟩, ⟨.polynomial 10, [59, 43, 56, 46, 13], ⟨359, true, (20627/125000)⟩⟩, ⟨.polynomial 11, [67, 54, 63, 59, 24], ⟨146, true, (165081/1000000)⟩⟩, ⟨.polynomial 12, [65, 55, 64, 58, 25], ⟨156, true, (17019/125000)⟩⟩, ⟨.polynomial 13, [10, 57, 80, 70, 22], ⟨38, true, (58467/500000)⟩⟩, ⟨.polynomial 14, [78, 40, 74, 44, 14], ⟨78, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [78, 5, 75, 48, 15], ⟨59, true, (54329/500000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (54329/500000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨38, true, (58467/500000)⟩, ⟨156, true, (17019/125000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨359, true, (20627/125000)⟩, ⟨589, true, (56087/500000)⟩, ⟨147, true, (173669/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 49, 67, 52, 17], ⟨259, true, (129441/1000000)⟩⟩, ⟨.polynomial 17, [75, 88, 60, 96, 69, 91, 37], ⟨236, true, (107047/1000000)⟩⟩, ⟨.polynomial 18, [64, 13, 5, 4, 61, 85, 35], ⟨356, true, (13679/62500)⟩⟩, ⟨.polynomial 19, [64, 79, 50, 5, 8, 4, 37], ⟨379, true, (111287/1000000)⟩⟩, ⟨.polynomial 20, [66, 70, 53, 2, 9, 72, 25], ⟨256, true, (109353/1000000)⟩⟩, ⟨.polynomial 21, [51, 10, 47, 67, 50, 66, 27], ⟨179, true, (40429/200000)⟩⟩, ⟨.polynomial 22, [50, 11, 48, 3, 49, 67, 28], ⟨679, true, (34069/250000)⟩⟩, ⟨.polynomial 23, [22, 66, 92, 71, 94, 69, 46], ⟨456, true, (217409/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (217409/1000000)⟩, ⟨679, true, (34069/250000)⟩, ⟨179, true, (40429/200000)⟩, ⟨256, true, (109353/1000000)⟩, ⟨379, true, (111287/1000000)⟩, ⟨356, true, (13679/62500)⟩, ⟨236, true, (107047/1000000)⟩, ⟨259, true, (129441/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 16, 86, 70, 92, 67, 47], ⟨567, true, (158439/1000000)⟩⟩, ⟨.polynomial 25, [54, 21, 85, 68, 88, 67, 42], ⟨369, true, (2403/15625)⟩⟩, ⟨.polynomial 26, [104, 61, 93, 81, 23, 64, 35], ⟨47, true, (123389/1000000)⟩⟩, ⟨.polynomial 27, [71, 92, 94, 70, 13, 14, 51], ⟨168, true, (501/4000)⟩⟩, ⟨.polynomial 28, [87, 58, 84, 69, 86, 63, 35], ⟨278, true, (62763/500000)⟩⟩, ⟨.polynomial 29, [105, 98, 8], ⟨25, true, (295353/1000000)⟩⟩, ⟨.polynomial 30, [101, 99, 6], ⟨45, true, (403409/1000000)⟩⟩, ⟨.polynomial 31, [102, 96, 19], ⟨14, true, (351081/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (351081/1000000)⟩, ⟨45, true, (403409/1000000)⟩, ⟨25, true, (295353/1000000)⟩, ⟨278, true, (62763/500000)⟩, ⟨168, true, (501/4000)⟩, ⟨47, true, (123389/1000000)⟩, ⟨369, true, (2403/15625)⟩, ⟨567, true, (158439/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 17, 67], ⟨48, true, (86883/250000)⟩⟩, ⟨.polynomial 33, [102, 95, 8], ⟨57, true, (344439/1000000)⟩⟩, ⟨.polynomial 34, [99, 29, 6], ⟨18, true, (44617/125000)⟩⟩, ⟨.polynomial 35, [97, 96, 12], ⟨79, true, (80569/250000)⟩⟩, ⟨.polynomial 36, [29, 91, 83], ⟨234, true, (299123/1000000)⟩⟩, ⟨.polynomial 37, [78, 17, 63], ⟨389, true, (297287/1000000)⟩⟩, ⟨.polynomial 38, [68, 16, 64], ⟨189, true, (77629/200000)⟩⟩, ⟨.polynomial 39, [7, 60], ⟨15, true, (3179/25000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (3179/25000)⟩, ⟨189, true, (77629/200000)⟩, ⟨389, true, (297287/1000000)⟩, ⟨234, true, (299123/1000000)⟩, ⟨79, true, (80569/250000)⟩, ⟨18, true, (44617/125000)⟩, ⟨57, true, (344439/1000000)⟩, ⟨48, true, (86883/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (3179/25000)⟩, ⟨189, true, (77629/200000)⟩, ⟨389, true, (297287/1000000)⟩, ⟨234, true, (299123/1000000)⟩, ⟨79, true, (80569/250000)⟩, ⟨18, true, (44617/125000)⟩, ⟨57, true, (344439/1000000)⟩, ⟨48, true, (86883/250000)⟩, ⟨45, true, (403409/1000000)⟩, ⟨25, true, (295353/1000000)⟩, ⟨278, true, (62763/500000)⟩, ⟨168, true, (501/4000)⟩, ⟨47, true, (123389/1000000)⟩, ⟨369, true, (2403/15625)⟩, ⟨259, true, (129441/1000000)⟩, ⟨59, true, (54329/500000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨38, true, (58467/500000)⟩, ⟨156, true, (17019/125000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨359, true, (20627/125000)⟩, ⟨147, true, (173669/1000000)⟩, ⟨235, true, (701/2500)⟩, ⟨36, true, (3217/25000)⟩, ⟨158, true, (54151/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (25297462133/55000000000)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨389, false, (585657229143/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨48, false, (667949/1000000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨25, false, (73794114751/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (184972576143/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨249, true, (496625310021/1375000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (16904245993/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 23, 24, 25, 26, 27, 28, 29, 31, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 65, 66, 70, 72, 73, 75, 76, 77, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 100, 103, 105, 107, 109, 111, 115, 116, 117, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [3], ⟨123, true, (299123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 58, 74, 24, 9, 64, 56], ⟨456, true, (58187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 59, 75, 25, 76, 60, 26], ⟨568, true, (187539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 60, 76, 26, 19, 59, 52], ⟨678, true, (6177/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [50, 61, 77, 27, 75, 6, 5], ⟨689, true, (377167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [49, 3, 80, 81, 12, 79], ⟨68, true, (74227/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [50, 4, 81, 82, 86, 9, 28], ⟨236, true, (14909/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [50, 59, 23, 19, 87, 10, 77], ⟨237, true, (133469/1000000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (133469/1000000)⟩, ⟨236, true, (14909/100000)⟩, ⟨68, true, (74227/500000)⟩, ⟨689, true, (377167/1000000)⟩, ⟨678, true, (6177/62500)⟩, ⟨568, true, (187539/500000)⟩, ⟨456, true, (58187/250000)⟩, ⟨123, true, (299123/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [50, 5, 2, 83, 80, 59, 9], ⟨169, true, (15559/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [51, 59, 25, 15, 81, 60, 10], ⟨179, true, (52391/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [51, 58, 14, 26, 18, 64, 63], ⟨457, true, (1261/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [51, 72, 79, 3, 77, 71, 66], ⟨157, true, (16793/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [52, 73, 80, 4, 26, 32, 65], ⟨579, true, (110449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 70, 78, 6, 27, 33, 64], ⟨569, true, (54793/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [49, 66, 24, 82, 23, 22, 88], ⟨57, true, (382603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 67, 25, 83, 93, 91, 9], ⟨67, true, (20377/200000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (20377/200000)⟩, ⟨57, true, (382603/1000000)⟩, ⟨569, true, (54793/500000)⟩, ⟨579, true, (110449/1000000)⟩, ⟨157, true, (16793/62500)⟩, ⟨457, true, (1261/10000)⟩, ⟨179, true, (52391/250000)⟩, ⟨169, true, (15559/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [49, 5, 75, 77, 73, 35, 34], ⟨167, true, (58151/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [48, 67, 73, 76, 30, 3, 12], ⟨679, true, (173683/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [45, 67, 70, 39, 21, 17, 88], ⟨237, true, (149791/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [44, 67, 9, 68, 24, 90], ⟨78, true, (141647/1000000)⟩⟩, ⟨.polynomial 41, [4, 16], ⟨58, true, (707567/1000000)⟩⟩, ⟨.polynomial 42, [5, 17], ⟨89, true, (707567/1000000)⟩⟩, ⟨.polynomial 0, [98, 97, 20], ⟨45, true, (104687/250000)⟩⟩, ⟨.polynomial 43, [35, 3, 75], ⟨48, true, (89509/250000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (89509/250000)⟩, ⟨45, true, (104687/250000)⟩, ⟨89, true, (707567/1000000)⟩, ⟨58, true, (707567/1000000)⟩, ⟨78, true, (141647/1000000)⟩, ⟨237, true, (149791/1000000)⟩, ⟨679, true, (173683/1000000)⟩, ⟨167, true, (58151/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [97, 18, 35], ⟨18, true, (22919/62500)⟩⟩, ⟨.polynomial 45, [6, 93, 86], ⟨234, true, (335791/1000000)⟩⟩, ⟨.polynomial 46, [19, 91, 83], ⟨123, true, (33509/100000)⟩⟩, ⟨.polynomial 47, [92, 91, 18], ⟨129, true, (38809/125000)⟩⟩, ⟨.polynomial 48, [89, 87, 17], ⟨345, true, (3121/10000)⟩⟩, ⟨.polynomial 49, [78, 19, 77], ⟨189, true, (98891/250000)⟩⟩, ⟨.polynomial 2, [110, 8, 107, 47, 75], ⟨28, true, (29957/250000)⟩⟩, ⟨.polynomial 4, [107, 10, 7, 106, 75], ⟨68, true, (30377/200000)⟩⟩]
def state8 : List Endpoint := [⟨68, true, (30377/200000)⟩, ⟨28, true, (29957/250000)⟩, ⟨189, true, (98891/250000)⟩, ⟨345, true, (3121/10000)⟩, ⟨129, true, (38809/125000)⟩, ⟨123, true, (33509/100000)⟩, ⟨234, true, (335791/1000000)⟩, ⟨18, true, (22919/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨68, true, (30377/200000)⟩, ⟨28, true, (29957/250000)⟩, ⟨189, true, (98891/250000)⟩, ⟨345, true, (3121/10000)⟩, ⟨129, true, (38809/125000)⟩, ⟨123, true, (33509/100000)⟩, ⟨234, true, (335791/1000000)⟩, ⟨18, true, (22919/62500)⟩, ⟨48, true, (89509/250000)⟩, ⟨45, true, (104687/250000)⟩, ⟨89, true, (707567/1000000)⟩, ⟨58, true, (707567/1000000)⟩, ⟨78, true, (141647/1000000)⟩, ⟨237, true, (149791/1000000)⟩, ⟨679, true, (173683/1000000)⟩, ⟨167, true, (58151/500000)⟩, ⟨67, true, (20377/200000)⟩, ⟨57, true, (382603/1000000)⟩, ⟨569, true, (54793/500000)⟩, ⟨579, true, (110449/1000000)⟩, ⟨157, true, (16793/62500)⟩, ⟨457, true, (1261/10000)⟩, ⟨169, true, (15559/125000)⟩, ⟨236, true, (14909/100000)⟩, ⟨689, true, (377167/1000000)⟩, ⟨15, true, (3179/25000)⟩, ⟨389, true, (297287/1000000)⟩, ⟨25, true, (295353/1000000)⟩, ⟨59, true, (54329/500000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨147, true, (173669/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (25297462133/55000000000)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨389, false, (585657229143/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨25, false, (73794114751/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (184972576143/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨249, true, (496625310021/1375000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (16904245993/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 32, 34, 41, 47, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 110, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [76, 10, 28, 0, 48], ⟨69, true, (47187/500000)⟩⟩, ⟨.polynomial 5, [7, 65, 6, 4, 39], ⟨235, true, (175429/500000)⟩⟩, ⟨.polynomial 51, [11, 57, 27, 59, 36], ⟨59, true, (110091/1000000)⟩⟩, ⟨.polynomial 9, [14, 60, 0, 61, 52], ⟨589, true, (1821/15625)⟩⟩, ⟨.polynomial 10, [7, 59, 68, 61, 38], ⟨359, true, (42923/250000)⟩⟩, ⟨.polynomial 13, [6, 67, 16, 78, 45], ⟨38, true, (30361/250000)⟩⟩, ⟨.polynomial 52, [17, 59, 18, 2, 53], ⟨578, true, (94379/1000000)⟩⟩, ⟨.polynomial 14, [14, 60, 17, 61, 38], ⟨78, true, (144793/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (144793/1000000)⟩, ⟨578, true, (94379/1000000)⟩, ⟨38, true, (30361/250000)⟩, ⟨359, true, (42923/250000)⟩, ⟨589, true, (1821/15625)⟩, ⟨59, true, (110091/1000000)⟩, ⟨235, true, (175429/500000)⟩, ⟨69, true, (47187/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [82, 4, 18, 63, 39], ⟨59, true, (4443/40000)⟩⟩, ⟨.polynomial 16, [79, 64, 13, 66, 41], ⟨259, true, (33951/250000)⟩⟩, ⟨.polynomial 53, [16, 86, 13, 88, 8, 87, 53], ⟨36, true, (142633/1000000)⟩⟩, ⟨.polynomial 19, [74, 21, 30, 5, 6, 3, 59], ⟨379, true, (23867/200000)⟩⟩, ⟨.polynomial 20, [76, 79, 67, 35, 7, 80, 48], ⟨256, true, (115919/1000000)⟩⟩, ⟨.polynomial 21, [67, 8, 66, 77, 15, 76, 50], ⟨179, true, (227481/1000000)⟩⟩, ⟨.polynomial 26, [41, 70, 25, 85, 15, 35, 54], ⟨47, true, (132637/1000000)⟩⟩, ⟨.polynomial 54, [9, 37, 41, 90, 25, 76, 65], ⟨168, true, (33043/250000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (33043/250000)⟩, ⟨47, true, (132637/1000000)⟩, ⟨179, true, (227481/1000000)⟩, ⟨256, true, (115919/1000000)⟩, ⟨379, true, (23867/200000)⟩, ⟨36, true, (142633/1000000)⟩, ⟨259, true, (33951/250000)⟩, ⟨59, true, (4443/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [25, 40, 74, 15, 24, 34, 64], ⟨469, true, (47229/200000)⟩⟩, ⟨.polynomial 56, [23, 39, 83, 84, 22, 0, 59], ⟨369, true, (20559/100000)⟩⟩, ⟨.polynomial 28, [24, 72, 90, 78, 23, 74, 56], ⟨278, true, (138419/1000000)⟩⟩, ⟨.polynomial 29, [97, 95, 6], ⟨25, true, (301919/1000000)⟩⟩, ⟨.polynomial 32, [5, 12, 76], ⟨48, true, (37043/100000)⟩⟩, ⟨.polynomial 34, [96, 21, 5], ⟨18, true, (377057/1000000)⟩⟩, ⟨.polynomial 35, [38, 21, 36], ⟨79, true, (184971/500000)⟩⟩, ⟨.polynomial 57, [86, 83, 16], ⟨358, true, (280379/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (280379/1000000)⟩, ⟨79, true, (184971/500000)⟩, ⟨18, true, (377057/1000000)⟩, ⟨48, true, (37043/100000)⟩, ⟨25, true, (301919/1000000)⟩, ⟨278, true, (138419/1000000)⟩, ⟨369, true, (20559/100000)⟩, ⟨469, true, (47229/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [84, 12, 77], ⟨389, true, (61067/200000)⟩⟩, ⟨.polynomial 58, [45, 18, 79], ⟨158, true, (456067/1000000)⟩⟩, ⟨.polynomial 38, [80, 12, 79], ⟨189, true, (413481/1000000)⟩⟩, ⟨.polynomial 40, [33], ⟨123, true, (335791/1000000)⟩⟩, ⟨.polynomial 59, [31], ⟨135, false, (6879/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 16, 105, 107, 103, 33, 84], ⟨169, true, (63629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 91, 105, 19, 39, 33, 89], ⟨456, true, (48031/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 92, 106, 20, 42, 7, 5], ⟨568, true, (24181/62500)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (24181/62500)⟩, ⟨456, true, (48031/200000)⟩, ⟨169, true, (63629/500000)⟩, ⟨135, false, (6879/10000)⟩, ⟨123, true, (335791/1000000)⟩, ⟨189, true, (413481/1000000)⟩, ⟨158, true, (456067/1000000)⟩, ⟨389, true, (61067/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 93, 107, 21, 24, 92, 86], ⟨678, true, (100919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 94, 108, 22, 43, 8, 6], ⟨689, true, (392197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 3, 110, 111, 13, 45], ⟨68, true, (153651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [84, 4, 111, 112, 115, 41, 33], ⟨236, true, (164359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [84, 4, 1, 112, 27, 46], ⟨69, true, (4751/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 30, 29, 54, 111, 92, 10], ⟨179, true, (116797/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [85, 91, 15, 30, 49, 34], ⟨578, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [85, 104, 110, 52, 29, 34, 96], ⟨579, true, (112547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (112547/1000000)⟩, ⟨578, true, (237/2500)⟩, ⟨179, true, (116797/500000)⟩, ⟨69, true, (4751/50000)⟩, ⟨236, true, (164359/1000000)⟩, ⟨68, true, (153651/1000000)⟩, ⟨689, true, (392197/1000000)⟩, ⟨678, true, (100919/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (112547/1000000)⟩, ⟨578, true, (237/2500)⟩, ⟨179, true, (116797/500000)⟩, ⟨69, true, (4751/50000)⟩, ⟨236, true, (164359/1000000)⟩, ⟨68, true, (153651/1000000)⟩, ⟨689, true, (392197/1000000)⟩, ⟨678, true, (100919/1000000)⟩, ⟨456, true, (48031/200000)⟩, ⟨169, true, (63629/500000)⟩, ⟨135, false, (6879/10000)⟩, ⟨123, true, (335791/1000000)⟩, ⟨389, true, (61067/200000)⟩, ⟨18, true, (377057/1000000)⟩, ⟨25, true, (301919/1000000)⟩, ⟨278, true, (138419/1000000)⟩, ⟨369, true, (20559/100000)⟩, ⟨168, true, (33043/250000)⟩, ⟨47, true, (132637/1000000)⟩, ⟨379, true, (23867/200000)⟩, ⟨259, true, (33951/250000)⟩, ⟨59, true, (4443/40000)⟩, ⟨38, true, (30361/250000)⟩, ⟨359, true, (42923/250000)⟩, ⟨345, true, (3121/10000)⟩, ⟨234, true, (335791/1000000)⟩, ⟨45, true, (104687/250000)⟩, ⟨89, true, (707567/1000000)⟩, ⟨58, true, (707567/1000000)⟩, ⟨167, true, (58151/500000)⟩, ⟨157, true, (16793/62500)⟩, ⟨15, true, (3179/25000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨147, true, (173669/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨389, false, (585657229143/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (184972576143/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 18, 20, 21, 22, 24, 25, 28, 30, 31, 34, 35, 43, 46, 49, 50, 51, 55, 60, 65, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [46, 62, 68, 4, 20, 23, 56], ⟨569, true, (5579/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [44, 58, 16, 71, 15, 27, 29], ⟨57, true, (394783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [45, 59, 17, 72, 78, 77, 7], ⟨67, true, (51359/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [42, 4, 64, 66, 19, 2, 9], ⟨679, true, (18897/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,5, false⟩, [41, 58, 23, 65, 28, 63, 62], ⟨457, true, (7987/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [40, 60, 62, 38, 30, 16, 76], ⟨237, true, (79947/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [40, 60, 8, 61, 37, 56, 27], ⟨57, false, (9452/15625)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [41, 61, 9, 62, 20, 34], ⟨78, true, (36547/250000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (36547/250000)⟩, ⟨57, false, (9452/15625)⟩, ⟨237, true, (79947/500000)⟩, ⟨457, true, (7987/62500)⟩, ⟨679, true, (18897/100000)⟩, ⟨67, true, (51359/500000)⟩, ⟨57, true, (394783/1000000)⟩, ⟨569, true, (5579/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [5, 15], ⟨58, true, (710487/1000000)⟩⟩, ⟨.polynomial 42, [6, 16], ⟨89, true, (710487/1000000)⟩⟩, ⟨.polynomial 60, [86, 13, 77], ⟨29, true, (14051/50000)⟩⟩, ⟨.polynomial 0, [86, 85, 19], ⟨45, true, (85231/200000)⟩⟩, ⟨.polynomial 43, [30, 4, 69], ⟨48, true, (14873/40000)⟩⟩, ⟨.polynomial 61, [86, 10, 42], ⟨17, true, (15601/50000)⟩⟩, ⟨.polynomial 44, [87, 19, 31], ⟨18, true, (378823/1000000)⟩⟩, ⟨.polynomial 45, [9, 85, 80], ⟨234, true, (172947/500000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (172947/500000)⟩, ⟨18, true, (378823/1000000)⟩, ⟨17, true, (15601/50000)⟩, ⟨48, true, (14873/40000)⟩, ⟨45, true, (85231/200000)⟩, ⟨29, true, (14051/50000)⟩, ⟨89, true, (710487/1000000)⟩, ⟨58, true, (710487/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [20, 84, 78], ⟨123, true, (350359/1000000)⟩⟩, ⟨.polynomial 48, [82, 80, 12], ⟨345, true, (4903/15625)⟩⟩, ⟨.polynomial 62, [81, 79, 19], ⟨358, true, (351/1250)⟩⟩, ⟨.polynomial 49, [74, 21, 73], ⟨189, true, (209797/500000)⟩⟩, ⟨.polynomial 2, [98, 10, 9, 42, 72], ⟨28, true, (121989/1000000)⟩⟩, ⟨.polynomial 4, [96, 12, 8, 95, 72], ⟨68, true, (77133/500000)⟩⟩, ⟨.polynomial 50, [96, 12, 43, 0, 72], ⟨69, true, (9541/100000)⟩⟩, ⟨.polynomial 5, [7, 87, 6, 5, 63], ⟨235, true, (364131/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (364131/1000000)⟩, ⟨69, true, (9541/100000)⟩, ⟨68, true, (77133/500000)⟩, ⟨28, true, (121989/1000000)⟩, ⟨189, true, (209797/500000)⟩, ⟨358, true, (351/1250)⟩, ⟨345, true, (4903/15625)⟩, ⟨123, true, (350359/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [12, 80, 55, 82, 60], ⟨59, true, (3487/31250)⟩⟩, ⟨.polynomial 9, [16, 83, 0, 84, 76], ⟨589, true, (117173/1000000)⟩⟩, ⟨.polynomial 63, [2, 82, 95, 49, 36], ⟨259, true, (34209/250000)⟩⟩, ⟨.polynomial 10, [9, 83, 91, 85, 63], ⟨359, true, (172033/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 19, 99, 70], ⟨38, true, (122783/1000000)⟩⟩, ⟨.polynomial 52, [20, 83, 21, 3, 78], ⟨578, true, (95403/1000000)⟩⟩, ⟨.polynomial 14, [15, 84, 20, 85, 64], ⟨78, true, (7341/50000)⟩⟩, ⟨.polynomial 53, [15, 105, 13, 107, 7, 106, 76], ⟨36, true, (146213/1000000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (146213/1000000)⟩, ⟨78, true, (7341/50000)⟩, ⟨578, true, (95403/1000000)⟩, ⟨38, true, (122783/1000000)⟩, ⟨359, true, (172033/1000000)⟩, ⟨259, true, (34209/250000)⟩, ⟨589, true, (117173/1000000)⟩, ⟨59, true, (3487/31250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [95, 22, 32, 3, 4, 1, 82], ⟨379, true, (15071/125000)⟩⟩, ⟨.polynomial 20, [97, 100, 89, 37, 5, 101, 71], ⟨256, true, (118023/1000000)⟩⟩, ⟨.polynomial 26, [48, 91, 25, 104, 13, 29, 76], ⟨47, true, (67151/500000)⟩⟩, ⟨.polynomial 64, [99, 105, 104, 100, 18, 30, 82], ⟨147, true, (17563/100000)⟩⟩, ⟨.polynomial 54, [7, 45, 48, 109, 26, 98, 88], ⟨168, true, (134033/1000000)⟩⟩, ⟨.polynomial 55, [25, 43, 96, 14, 24, 36, 87], ⟨469, true, (124693/500000)⟩⟩, ⟨.polynomial 56, [22, 47, 104, 105, 21, 0, 82], ⟨369, true, (54543/250000)⟩⟩, ⟨.polynomial 65, [15, 94, 108, 100, 22, 9, 49], ⟨278, true, (145273/1000000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (145273/1000000)⟩, ⟨369, true, (54543/250000)⟩, ⟨469, true, (124693/500000)⟩, ⟨168, true, (134033/1000000)⟩, ⟨147, true, (17563/100000)⟩, ⟨47, true, (67151/500000)⟩, ⟨256, true, (118023/1000000)⟩, ⟨379, true, (15071/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨278, true, (145273/1000000)⟩, ⟨369, true, (54543/250000)⟩, ⟨168, true, (134033/1000000)⟩, ⟨147, true, (17563/100000)⟩, ⟨47, true, (67151/500000)⟩, ⟨256, true, (118023/1000000)⟩, ⟨379, true, (15071/125000)⟩, ⟨36, true, (146213/1000000)⟩, ⟨78, true, (7341/50000)⟩, ⟨578, true, (95403/1000000)⟩, ⟨38, true, (122783/1000000)⟩, ⟨359, true, (172033/1000000)⟩, ⟨259, true, (34209/250000)⟩, ⟨589, true, (117173/1000000)⟩, ⟨59, true, (3487/31250)⟩, ⟨235, true, (364131/1000000)⟩, ⟨69, true, (9541/100000)⟩, ⟨68, true, (77133/500000)⟩, ⟨189, true, (209797/500000)⟩, ⟨345, true, (4903/15625)⟩, ⟨123, true, (350359/1000000)⟩, ⟨234, true, (172947/500000)⟩, ⟨17, true, (15601/50000)⟩, ⟨45, true, (85231/200000)⟩, ⟨89, true, (710487/1000000)⟩, ⟨58, true, (710487/1000000)⟩, ⟨57, false, (9452/15625)⟩, ⟨237, true, (79947/500000)⟩, ⟨679, true, (18897/100000)⟩, ⟨67, true, (51359/500000)⟩, ⟨57, true, (394783/1000000)⟩, ⟨167, true, (58151/500000)⟩, ⟨157, true, (16793/62500)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (184972576143/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 28, 30, 31, 33, 34, 36, 37, 38, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [75, 73, 5], ⟨25, true, (304023/1000000)⟩⟩, ⟨.polynomial 32, [5, 9, 57], ⟨48, true, (187061/500000)⟩⟩, ⟨.polynomial 34, [74, 19, 4], ⟨18, true, (381299/1000000)⟩⟩, ⟨.polynomial 35, [32, 19, 31], ⟨79, true, (193549/500000)⟩⟩, ⟨.polynomial 57, [66, 64, 13], ⟨358, true, (281403/1000000)⟩⟩, ⟨.polynomial 37, [65, 11, 58], ⟨389, true, (38321/125000)⟩⟩, ⟨.polynomial 58, [38, 15, 60], ⟨158, true, (457091/1000000)⟩⟩, ⟨.polynomial 66, [29, 33], ⟨15, true, (63757/500000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (63757/500000)⟩, ⟨158, true, (457091/1000000)⟩, ⟨389, true, (38321/125000)⟩, ⟨358, true, (281403/1000000)⟩, ⟨79, true, (193549/500000)⟩, ⟨18, true, (381299/1000000)⟩, ⟨48, true, (187061/500000)⟩, ⟨25, true, (304023/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [27], ⟨135, false, (10722/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 70, 81, 16, 32, 28, 68], ⟨456, true, (120773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 71, 82, 17, 35, 5, 3], ⟨568, true, (97311/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 72, 83, 18, 19, 71, 65], ⟨678, true, (101229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 73, 84, 19, 36, 6, 30], ⟨689, true, (395497/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 3, 86, 87, 11, 38], ⟨68, true, (77297/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 4, 87, 88, 91, 35, 29], ⟨236, true, (167691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [64, 4, 1, 88, 29, 39], ⟨69, true, (47771/500000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (47771/500000)⟩, ⟨236, true, (167691/1000000)⟩, ⟨68, true, (77297/500000)⟩, ⟨689, true, (395497/1000000)⟩, ⟨678, true, (101229/1000000)⟩, ⟨568, true, (97311/250000)⟩, ⟨456, true, (120773/500000)⟩, ⟨135, false, (10722/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 5, 2, 89, 87, 71, 34], ⟨169, true, (63913/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 26, 25, 47, 88, 72, 35], ⟨179, true, (240837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 5, 2, 4, 41, 76, 75], ⟨456, true, (244079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 72, 15, 27, 42, 77, 76], ⟨457, true, (5141/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [68, 73, 16, 28, 45, 33], ⟨578, true, (1492/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [68, 85, 90, 48, 33, 32, 78], ⟨579, true, (1762/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 83, 89, 7, 34, 33, 77], ⟨569, true, (11179/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 79, 23, 92, 22, 46, 48], ⟨57, true, (15989/40000)⟩⟩]
def state21 : List Endpoint := [⟨57, true, (15989/40000)⟩, ⟨569, true, (11179/100000)⟩, ⟨579, true, (1762/15625)⟩, ⟨578, true, (1492/15625)⟩, ⟨457, true, (5141/40000)⟩, ⟨456, true, (244079/1000000)⟩, ⟨179, true, (240837/1000000)⟩, ⟨169, true, (63913/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 80, 24, 93, 99, 98, 10], ⟨67, true, (102869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [67, 81, 25, 94, 30, 6, 14], ⟨567, true, (48259/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [64, 5, 86, 88, 27, 3, 13], ⟨679, true, (19257/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [62, 81, 83, 30, 48, 47, 97], ⟨237, true, (163293/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [62, 81, 10, 82, 20, 77, 42], ⟨57, false, (604811/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [63, 82, 11, 83, 26, 53], ⟨78, true, (147153/1000000)⟩⟩, ⟨.polynomial 41, [5, 18], ⟨58, true, (177737/250000)⟩⟩, ⟨.polynomial 42, [6, 19], ⟨89, true, (177737/250000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (177737/250000)⟩, ⟨58, true, (177737/250000)⟩, ⟨78, true, (147153/1000000)⟩, ⟨57, false, (604811/1000000)⟩, ⟨237, true, (163293/1000000)⟩, ⟨679, true, (19257/100000)⟩, ⟨567, true, (48259/250000)⟩, ⟨67, true, (102869/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨89, true, (177737/250000)⟩, ⟨58, true, (177737/250000)⟩, ⟨78, true, (147153/1000000)⟩, ⟨57, false, (604811/1000000)⟩, ⟨237, true, (163293/1000000)⟩, ⟨679, true, (19257/100000)⟩, ⟨567, true, (48259/250000)⟩, ⟨67, true, (102869/1000000)⟩, ⟨57, true, (15989/40000)⟩, ⟨569, true, (11179/100000)⟩, ⟨579, true, (1762/15625)⟩, ⟨578, true, (1492/15625)⟩, ⟨457, true, (5141/40000)⟩, ⟨456, true, (244079/1000000)⟩, ⟨179, true, (240837/1000000)⟩, ⟨169, true, (63913/500000)⟩, ⟨69, true, (47771/500000)⟩, ⟨236, true, (167691/1000000)⟩, ⟨68, true, (77297/500000)⟩, ⟨689, true, (395497/1000000)⟩, ⟨678, true, (101229/1000000)⟩, ⟨135, false, (10722/15625)⟩, ⟨15, true, (63757/500000)⟩, ⟨389, true, (38321/125000)⟩, ⟨25, true, (304023/1000000)⟩, ⟨168, true, (134033/1000000)⟩, ⟨47, true, (67151/500000)⟩, ⟨38, true, (122783/1000000)⟩, ⟨359, true, (172033/1000000)⟩, ⟨59, true, (3487/31250)⟩, ⟨167, true, (58151/500000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 31, 34, 36, 42, 43, 46, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [72, 16, 63], ⟨29, true, (140771/500000)⟩⟩, ⟨.polynomial 0, [72, 71, 14], ⟨45, true, (430079/1000000)⟩⟩, ⟨.polynomial 43, [28, 4, 56], ⟨48, true, (74891/200000)⟩⟩, ⟨.polynomial 61, [72, 10, 33], ⟨17, true, (312171/1000000)⟩⟩, ⟨.polynomial 44, [73, 22, 29], ⟨18, true, (381627/1000000)⟩⟩, ⟨.polynomial 45, [9, 71, 66], ⟨234, true, (349293/1000000)⟩⟩, ⟨.polynomial 46, [23, 70, 64], ⟨123, true, (353691/1000000)⟩⟩, ⟨.polynomial 48, [68, 66, 19], ⟨345, true, (12581/40000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (12581/40000)⟩, ⟨123, true, (353691/1000000)⟩, ⟨234, true, (349293/1000000)⟩, ⟨18, true, (381627/1000000)⟩, ⟨17, true, (312171/1000000)⟩, ⟨48, true, (74891/200000)⟩, ⟨45, true, (430079/1000000)⟩, ⟨29, true, (140771/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [67, 65, 19], ⟨358, true, (17593/62500)⟩⟩, ⟨.polynomial 49, [61, 23, 60], ⟨189, true, (426837/1000000)⟩⟩, ⟨.polynomial 2, [84, 10, 9, 37, 59], ⟨28, true, (122577/1000000)⟩⟩, ⟨.polynomial 4, [82, 12, 8, 81, 59], ⟨68, true, (154707/1000000)⟩⟩, ⟨.polynomial 50, [82, 12, 41, 0, 59], ⟨69, true, (19121/200000)⟩⟩, ⟨.polynomial 5, [7, 73, 6, 5, 50], ⟨235, true, (73597/200000)⟩⟩, ⟨.polynomial 51, [12, 67, 36, 69, 48], ⟨59, true, (112447/1000000)⟩⟩, ⟨.polynomial 9, [16, 70, 0, 71, 63], ⟨589, true, (58681/500000)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (58681/500000)⟩, ⟨59, true, (112447/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨69, true, (19121/200000)⟩, ⟨68, true, (154707/1000000)⟩, ⟨28, true, (122577/1000000)⟩, ⟨189, true, (426837/1000000)⟩, ⟨358, true, (17593/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [2, 69, 81, 44, 37], ⟨259, true, (13787/100000)⟩⟩, ⟨.polynomial 10, [9, 70, 77, 72, 51], ⟨359, true, (172181/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 19, 85, 57], ⟨38, true, (6157/50000)⟩⟩, ⟨.polynomial 52, [20, 70, 21, 3, 65], ⟨578, true, (47807/500000)⟩⟩, ⟨.polynomial 14, [15, 71, 20, 72, 52], ⟨78, true, (7363/50000)⟩⟩, ⟨.polynomial 53, [15, 91, 13, 93, 7, 92, 63], ⟨36, true, (73677/500000)⟩⟩, ⟨.polynomial 19, [81, 22, 32, 3, 4, 1, 69], ⟨379, true, (60403/500000)⟩⟩, ⟨.polynomial 20, [83, 86, 76, 40, 5, 87, 58], ⟨256, true, (29623/250000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (29623/250000)⟩, ⟨379, true, (60403/500000)⟩, ⟨36, true, (73677/500000)⟩, ⟨78, true, (7363/50000)⟩, ⟨578, true, (47807/500000)⟩, ⟨38, true, (6157/50000)⟩, ⟨359, true, (172181/1000000)⟩, ⟨259, true, (13787/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [48, 78, 25, 90, 13, 36, 63], ⟨47, true, (33699/250000)⟩⟩, ⟨.polynomial 64, [85, 91, 90, 86, 18, 37, 69], ⟨147, true, (176573/1000000)⟩⟩, ⟨.polynomial 54, [7, 41, 49, 95, 26, 84, 75], ⟨168, true, (26873/200000)⟩⟩, ⟨.polynomial 55, [25, 46, 83, 14, 24, 36, 74], ⟨469, true, (10129/40000)⟩⟩, ⟨.polynomial 56, [22, 43, 90, 91, 21, 0, 69], ⟨369, true, (110781/500000)⟩⟩, ⟨.polynomial 65, [15, 81, 94, 86, 22, 9, 50], ⟨278, true, (5869/40000)⟩⟩, ⟨.polynomial 29, [102, 100, 6], ⟨25, true, (76123/250000)⟩⟩, ⟨.polynomial 32, [6, 10, 85], ⟨48, true, (23441/62500)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (23441/62500)⟩, ⟨25, true, (76123/250000)⟩, ⟨278, true, (5869/40000)⟩, ⟨369, true, (110781/500000)⟩, ⟨469, true, (10129/40000)⟩, ⟨168, true, (26873/200000)⟩, ⟨147, true, (176573/1000000)⟩, ⟨47, true, (33699/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [101, 20, 5], ⟨18, true, (47759/125000)⟩⟩, ⟨.polynomial 35, [40, 20, 38], ⟨79, true, (97761/250000)⟩⟩, ⟨.polynomial 37, [91, 11, 85], ⟨389, true, (153403/500000)⟩⟩, ⟨.polynomial 67, [41, 15, 55], ⟨568, true, (389879/1000000)⟩⟩, ⟨.polynomial 66, [32, 39], ⟨15, true, (127611/1000000)⟩⟩, ⟨.polynomial 59, [29], ⟨135, false, (27419/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 96, 107, 16, 17, 95, 90], ⟨678, true, (6331/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 97, 108, 17, 39, 4, 29], ⟨689, true, (397679/1000000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (397679/1000000)⟩, ⟨678, true, (6331/62500)⟩, ⟨135, false, (27419/40000)⟩, ⟨15, true, (127611/1000000)⟩, ⟨568, true, (389879/1000000)⟩, ⟨389, true, (153403/500000)⟩, ⟨79, true, (97761/250000)⟩, ⟨18, true, (47759/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨689, true, (397679/1000000)⟩, ⟨678, true, (6331/62500)⟩, ⟨135, false, (27419/40000)⟩, ⟨15, true, (127611/1000000)⟩, ⟨568, true, (389879/1000000)⟩, ⟨389, true, (153403/500000)⟩, ⟨79, true, (97761/250000)⟩, ⟨18, true, (47759/125000)⟩, ⟨48, true, (23441/62500)⟩, ⟨25, true, (76123/250000)⟩, ⟨278, true, (5869/40000)⟩, ⟨369, true, (110781/500000)⟩, ⟨168, true, (26873/200000)⟩, ⟨147, true, (176573/1000000)⟩, ⟨47, true, (33699/250000)⟩, ⟨256, true, (29623/250000)⟩, ⟨78, true, (7363/50000)⟩, ⟨578, true, (47807/500000)⟩, ⟨38, true, (6157/50000)⟩, ⟨359, true, (172181/1000000)⟩, ⟨259, true, (13787/100000)⟩, ⟨589, true, (58681/500000)⟩, ⟨59, true, (112447/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨189, true, (426837/1000000)⟩, ⟨123, true, (353691/1000000)⟩, ⟨234, true, (349293/1000000)⟩, ⟨45, true, (430079/1000000)⟩, ⟨89, true, (177737/250000)⟩, ⟨58, true, (177737/250000)⟩, ⟨237, true, (163293/1000000)⟩, ⟨57, true, (15989/40000)⟩, ⟨456, true, (244079/1000000)⟩, ⟨167, true, (58151/500000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 34, 38, 40, 41, 44, 48, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [51, 32, 73, 74, 8, 29], ⟨68, true, (154793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [52, 33, 74, 75, 78, 27, 24], ⟨236, true, (6749/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [52, 6, 1, 75, 24, 30], ⟨69, true, (95769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [53, 7, 2, 76, 74, 59, 27], ⟨169, true, (64299/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [54, 21, 20, 35, 75, 60, 28], ⟨179, true, (246007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 5, 2, 4, 32, 64, 63], ⟨456, true, (123351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 60, 12, 22, 33, 65, 64], ⟨457, true, (8059/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [56, 61, 13, 23, 36, 28], ⟨578, true, (23907/250000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (23907/250000)⟩, ⟨457, true, (8059/62500)⟩, ⟨456, true, (123351/500000)⟩, ⟨179, true, (246007/1000000)⟩, ⟨169, true, (64299/500000)⟩, ⟨69, true, (95769/1000000)⟩, ⟨236, true, (6749/40000)⟩, ⟨68, true, (154793/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [56, 72, 77, 38, 28, 27, 66], ⟨579, true, (56479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [55, 70, 76, 7, 29, 28, 65], ⟨569, true, (111971/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [53, 67, 20, 79, 19, 37, 39], ⟨57, true, (100343/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 68, 21, 80, 86, 85, 10], ⟨67, true, (102901/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [55, 69, 22, 81, 27, 6, 16], ⟨567, true, (194391/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [52, 5, 73, 75, 24, 3, 13], ⟨679, true, (96937/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 69, 71, 27, 40, 39, 84], ⟨237, true, (8211/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [50, 69, 10, 70, 18, 65, 37], ⟨57, false, (302341/500000)⟩⟩]
def state29 : List Endpoint := [⟨57, false, (302341/500000)⟩, ⟨237, true, (8211/50000)⟩, ⟨679, true, (96937/500000)⟩, ⟨567, true, (194391/1000000)⟩, ⟨67, true, (102901/1000000)⟩, ⟨57, true, (100343/250000)⟩, ⟨569, true, (111971/1000000)⟩, ⟨579, true, (56479/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [51, 70, 11, 71, 23, 44], ⟨78, true, (3683/25000)⟩⟩, ⟨.polynomial 41, [5, 18], ⟨58, true, (711047/1000000)⟩⟩, ⟨.polynomial 42, [6, 19], ⟨89, true, (711047/1000000)⟩⟩, ⟨.polynomial 60, [94, 16, 85], ⟨29, true, (281769/1000000)⟩⟩, ⟨.polynomial 0, [94, 93, 14], ⟨45, true, (216351/500000)⟩⟩, ⟨.polynomial 43, [35, 4, 78], ⟨48, true, (93779/250000)⟩⟩, ⟨.polynomial 61, [94, 10, 55], ⟨17, true, (312203/1000000)⟩⟩, ⟨.polynomial 44, [95, 22, 35], ⟨18, true, (191079/500000)⟩⟩]
def state30 : List Endpoint := [⟨18, true, (191079/500000)⟩, ⟨17, true, (312203/1000000)⟩, ⟨48, true, (93779/250000)⟩, ⟨45, true, (216351/500000)⟩, ⟨29, true, (281769/1000000)⟩, ⟨89, true, (711047/1000000)⟩, ⟨58, true, (711047/1000000)⟩, ⟨78, true, (3683/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [9, 93, 88], ⟨234, true, (17511/50000)⟩⟩, ⟨.polynomial 46, [23, 92, 86], ⟨123, true, (14189/40000)⟩⟩, ⟨.polynomial 48, [90, 88, 19], ⟨345, true, (4921/15625)⟩⟩, ⟨.polynomial 62, [89, 87, 19], ⟨358, true, (70407/250000)⟩⟩, ⟨.polynomial 68, [15, 20, 29], ⟨568, true, (78263/200000)⟩⟩, ⟨.polynomial 49, [84, 24, 83], ⟨189, true, (432007/1000000)⟩⟩, ⟨.polynomial 2, [107, 11, 10, 48, 82], ⟨28, true, (24549/200000)⟩⟩, ⟨.polynomial 4, [105, 13, 9, 104, 82], ⟨68, true, (30963/200000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (30963/200000)⟩, ⟨28, true, (24549/200000)⟩, ⟨189, true, (432007/1000000)⟩, ⟨568, true, (78263/200000)⟩, ⟨358, true, (70407/250000)⟩, ⟨345, true, (4921/15625)⟩, ⟨123, true, (14189/40000)⟩, ⟨234, true, (17511/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [105, 13, 54, 0, 82], ⟨69, true, (95783/1000000)⟩⟩, ⟨.polynomial 5, [8, 96, 7, 6, 73], ⟨235, true, (369181/1000000)⟩⟩, ⟨.polynomial 51, [13, 90, 37, 92, 71], ⟨59, true, (28249/250000)⟩⟩, ⟨.polynomial 9, [17, 93, 0, 94, 86], ⟨589, true, (58727/500000)⟩⟩, ⟨.polynomial 63, [2, 92, 104, 55, 38], ⟨259, true, (8641/62500)⟩⟩, ⟨.polynomial 10, [10, 93, 100, 95, 74], ⟨359, true, (34453/200000)⟩⟩, ⟨.polynomial 13, [7, 10, 20, 108, 80], ⟨38, true, (123231/1000000)⟩⟩, ⟨.polynomial 52, [21, 93, 22, 3, 88], ⟨578, true, (47831/500000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (47831/500000)⟩, ⟨38, true, (123231/1000000)⟩, ⟨359, true, (34453/200000)⟩, ⟨259, true, (8641/62500)⟩, ⟨589, true, (58727/500000)⟩, ⟨59, true, (28249/250000)⟩, ⟨235, true, (369181/1000000)⟩, ⟨69, true, (95783/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨578, true, (47831/500000)⟩, ⟨38, true, (123231/1000000)⟩, ⟨359, true, (34453/200000)⟩, ⟨259, true, (8641/62500)⟩, ⟨589, true, (58727/500000)⟩, ⟨59, true, (28249/250000)⟩, ⟨235, true, (369181/1000000)⟩, ⟨69, true, (95783/1000000)⟩, ⟨68, true, (30963/200000)⟩, ⟨28, true, (24549/200000)⟩, ⟨189, true, (432007/1000000)⟩, ⟨568, true, (78263/200000)⟩, ⟨345, true, (4921/15625)⟩, ⟨123, true, (14189/40000)⟩, ⟨234, true, (17511/50000)⟩, ⟨18, true, (191079/500000)⟩, ⟨17, true, (312203/1000000)⟩, ⟨48, true, (93779/250000)⟩, ⟨45, true, (216351/500000)⟩, ⟨89, true, (711047/1000000)⟩, ⟨58, true, (711047/1000000)⟩, ⟨57, false, (302341/500000)⟩, ⟨237, true, (8211/50000)⟩, ⟨679, true, (96937/500000)⟩, ⟨567, true, (194391/1000000)⟩, ⟨67, true, (102901/1000000)⟩, ⟨57, true, (100343/250000)⟩, ⟨569, true, (111971/1000000)⟩, ⟨579, true, (56479/500000)⟩, ⟨457, true, (8059/62500)⟩, ⟨456, true, (123351/500000)⟩, ⟨169, true, (64299/500000)⟩, ⟨236, true, (6749/40000)⟩, ⟨689, true, (397679/1000000)⟩, ⟨678, true, (6331/62500)⟩, ⟨135, false, (27419/40000)⟩, ⟨389, true, (153403/500000)⟩, ⟨25, true, (76123/250000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 40, 41, 42, 45, 49, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [15, 58, 19, 59, 39], ⟨78, true, (29469/200000)⟩⟩, ⟨.polynomial 53, [15, 78, 13, 80, 7, 79, 50], ⟨36, true, (147717/1000000)⟩⟩, ⟨.polynomial 19, [68, 21, 30, 3, 4, 1, 56], ⟨379, true, (120887/1000000)⟩⟩, ⟨.polynomial 20, [70, 73, 63, 35, 5, 74, 45], ⟨256, true, (118643/1000000)⟩⟩, ⟨.polynomial 26, [41, 65, 24, 77, 13, 33, 50], ⟨47, true, (2699/20000)⟩⟩, ⟨.polynomial 64, [72, 78, 77, 73, 18, 34, 56], ⟨147, true, (176961/1000000)⟩⟩, ⟨.polynomial 69, [21, 33, 16, 83, 81, 17, 59], ⟨156, true, (136859/1000000)⟩⟩, ⟨.polynomial 54, [8, 38, 43, 83, 26, 72, 63], ⟨168, true, (134533/1000000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (134533/1000000)⟩, ⟨156, true, (136859/1000000)⟩, ⟨147, true, (176961/1000000)⟩, ⟨47, true, (2699/20000)⟩, ⟨256, true, (118643/1000000)⟩, ⟨379, true, (120887/1000000)⟩, ⟨36, true, (147717/1000000)⟩, ⟨78, true, (29469/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 55, [26, 41, 71, 15, 25, 35, 62], ⟨469, true, (255679/1000000)⟩⟩, ⟨.polynomial 56, [23, 40, 78, 79, 22, 0, 57], ⟨369, true, (223391/1000000)⟩⟩, ⟨.polynomial 65, [16, 69, 82, 74, 23, 10, 45], ⟨278, true, (73607/500000)⟩⟩, ⟨.polynomial 29, [90, 88, 7], ⟨25, true, (304643/1000000)⟩⟩, ⟨.polynomial 32, [7, 11, 73], ⟨48, true, (75059/200000)⟩⟩, ⟨.polynomial 34, [89, 21, 5], ⟨18, true, (95587/250000)⟩⟩, ⟨.polynomial 35, [39, 21, 37], ⟨79, true, (196279/500000)⟩⟩, ⟨.polynomial 37, [79, 12, 73], ⟨389, true, (306887/1000000)⟩⟩]
def state34 : List Endpoint := [⟨389, true, (306887/1000000)⟩, ⟨79, true, (196279/500000)⟩, ⟨18, true, (95587/250000)⟩, ⟨48, true, (75059/200000)⟩, ⟨25, true, (304643/1000000)⟩, ⟨278, true, (73607/500000)⟩, ⟨369, true, (223391/1000000)⟩, ⟨469, true, (255679/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [40, 16, 50], ⟨568, true, (391349/1000000)⟩⟩, ⟨.polynomial 66, [33, 38], ⟨15, true, (127663/1000000)⟩⟩, ⟨.polynomial 59, [30], ⟨135, false, (10704/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 84, 95, 17, 18, 83, 78], ⟨678, true, (101309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 85, 96, 18, 39, 4, 30], ⟨689, true, (39907/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [76, 51, 98, 99, 8, 41], ⟨68, true, (154841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [77, 52, 99, 100, 103, 36, 28], ⟨236, true, (42257/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [77, 6, 1, 100, 28, 42], ⟨69, true, (23971/250000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (23971/250000)⟩, ⟨236, true, (42257/250000)⟩, ⟨68, true, (154841/1000000)⟩, ⟨689, true, (39907/100000)⟩, ⟨678, true, (101309/1000000)⟩, ⟨135, false, (10704/15625)⟩, ⟨15, true, (127663/1000000)⟩, ⟨568, true, (391349/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [78, 7, 2, 101, 99, 84, 34], ⟨169, true, (2583/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 25, 24, 51, 100, 85, 35], ⟨179, true, (249017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [79, 5, 2, 4, 44, 89, 88], ⟨456, true, (6211/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 85, 12, 26, 45, 90, 89], ⟨457, true, (16153/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [81, 86, 13, 27, 48, 32], ⟨578, true, (47833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [81, 97, 102, 51, 32, 31, 91], ⟨579, true, (56517/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 95, 101, 7, 33, 32, 90], ⟨569, true, (112043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [78, 92, 20, 104, 19, 49, 51], ⟨57, true, (402247/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (402247/1000000)⟩, ⟨569, true, (112043/1000000)⟩, ⟨579, true, (56517/500000)⟩, ⟨578, true, (47833/500000)⟩, ⟨457, true, (16153/125000)⟩, ⟨456, true, (6211/25000)⟩, ⟨179, true, (249017/1000000)⟩, ⟨169, true, (2583/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨57, true, (402247/1000000)⟩, ⟨569, true, (112043/1000000)⟩, ⟨579, true, (56517/500000)⟩, ⟨578, true, (47833/500000)⟩, ⟨457, true, (16153/125000)⟩, ⟨456, true, (6211/25000)⟩, ⟨179, true, (249017/1000000)⟩, ⟨169, true, (2583/20000)⟩, ⟨69, true, (23971/250000)⟩, ⟨236, true, (42257/250000)⟩, ⟨68, true, (154841/1000000)⟩, ⟨689, true, (39907/100000)⟩, ⟨678, true, (101309/1000000)⟩, ⟨135, false, (10704/15625)⟩, ⟨15, true, (127663/1000000)⟩, ⟨568, true, (391349/1000000)⟩, ⟨389, true, (306887/1000000)⟩, ⟨18, true, (95587/250000)⟩, ⟨25, true, (304643/1000000)⟩, ⟨278, true, (73607/500000)⟩, ⟨369, true, (223391/1000000)⟩, ⟨168, true, (134533/1000000)⟩, ⟨156, true, (136859/1000000)⟩, ⟨147, true, (176961/1000000)⟩, ⟨47, true, (2699/20000)⟩, ⟨256, true, (118643/1000000)⟩, ⟨38, true, (123231/1000000)⟩, ⟨359, true, (34453/200000)⟩, ⟨59, true, (28249/250000)⟩, ⟨123, true, (14189/40000)⟩, ⟨234, true, (17511/50000)⟩, ⟨89, true, (711047/1000000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 33, 34, 37, 45, 46, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [41, 55, 19, 67, 73, 72, 10], ⟨67, true, (102909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [42, 56, 20, 68, 26, 6, 16], ⟨567, true, (3051/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [41, 6, 62, 64, 61, 34, 24], ⟨167, true, (23289/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [40, 6, 61, 63, 23, 4, 14], ⟨679, true, (97299/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 57, 59, 27, 34, 33, 72], ⟨237, true, (16449/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [38, 57, 11, 58, 19, 53, 33], ⟨57, false, (604601/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [39, 58, 12, 59, 23, 37], ⟨78, true, (14737/100000)⟩⟩, ⟨.polynomial 41, [6, 19], ⟨58, true, (177767/250000)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (177767/250000)⟩, ⟨78, true, (14737/100000)⟩, ⟨57, false, (604601/1000000)⟩, ⟨237, true, (16449/100000)⟩, ⟨679, true, (97299/500000)⟩, ⟨167, true, (23289/200000)⟩, ⟨567, true, (3051/15625)⟩, ⟨67, true, (102909/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [7, 20], ⟨89, true, (177767/250000)⟩⟩, ⟨.polynomial 60, [82, 17, 73], ⟨29, true, (70471/250000)⟩⟩, ⟨.polynomial 0, [82, 81, 15], ⟨45, true, (10861/25000)⟩⟩, ⟨.polynomial 43, [35, 4, 66], ⟨48, true, (9383/25000)⟩⟩, ⟨.polynomial 61, [82, 11, 9], ⟨17, true, (156177/500000)⟩⟩, ⟨.polynomial 44, [83, 23, 34], ⟨18, true, (191187/500000)⟩⟩, ⟨.polynomial 45, [9, 81, 76], ⟨234, true, (35049/100000)⟩⟩, ⟨.polynomial 46, [24, 80, 74], ⟨123, true, (88757/250000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (88757/250000)⟩, ⟨234, true, (35049/100000)⟩, ⟨18, true, (191187/500000)⟩, ⟨17, true, (156177/500000)⟩, ⟨48, true, (9383/25000)⟩, ⟨45, true, (10861/25000)⟩, ⟨29, true, (70471/250000)⟩, ⟨89, true, (177767/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [78, 76, 20], ⟨345, true, (39403/125000)⟩⟩, ⟨.polynomial 62, [77, 75, 20], ⟨358, true, (140833/500000)⟩⟩, ⟨.polynomial 68, [16, 21, 30], ⟨568, true, (392239/1000000)⟩⟩, ⟨.polynomial 49, [72, 25, 71], ⟨189, true, (435017/1000000)⟩⟩, ⟨.polynomial 2, [95, 11, 10, 46, 70], ⟨28, true, (30699/250000)⟩⟩, ⟨.polynomial 4, [93, 13, 9, 92, 70], ⟨68, true, (154847/1000000)⟩⟩, ⟨.polynomial 50, [93, 13, 50, 0, 70], ⟨69, true, (95887/1000000)⟩⟩, ⟨.polynomial 5, [8, 84, 7, 6, 61], ⟨235, true, (369599/1000000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (369599/1000000)⟩, ⟨69, true, (95887/1000000)⟩, ⟨68, true, (154847/1000000)⟩, ⟨28, true, (30699/250000)⟩, ⟨189, true, (435017/1000000)⟩, ⟨568, true, (392239/1000000)⟩, ⟨358, true, (140833/500000)⟩, ⟨345, true, (39403/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 51, [13, 78, 38, 80, 59], ⟨59, true, (113357/1000000)⟩⟩, ⟨.polynomial 9, [17, 81, 0, 82, 74], ⟨589, true, (117509/1000000)⟩⟩, ⟨.polynomial 63, [2, 80, 92, 53, 39], ⟨259, true, (3461/25000)⟩⟩, ⟨.polynomial 10, [10, 81, 88, 83, 62], ⟨359, true, (86161/500000)⟩⟩, ⟨.polynomial 13, [7, 10, 20, 96, 68], ⟨38, true, (15407/125000)⟩⟩, ⟨.polynomial 52, [21, 81, 22, 3, 76], ⟨578, true, (299/3125)⟩⟩, ⟨.polynomial 14, [16, 82, 21, 83, 63], ⟨78, true, (9211/62500)⟩⟩, ⟨.polynomial 53, [16, 102, 14, 104, 7, 103, 74], ⟨36, true, (29571/200000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (29571/200000)⟩, ⟨78, true, (9211/62500)⟩, ⟨578, true, (299/3125)⟩, ⟨38, true, (15407/125000)⟩, ⟨359, true, (86161/500000)⟩, ⟨259, true, (3461/25000)⟩, ⟨589, true, (117509/1000000)⟩, ⟨59, true, (113357/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [92, 23, 34, 3, 4, 1, 80], ⟨379, true, (60459/500000)⟩⟩, ⟨.polynomial 20, [94, 97, 87, 42, 5, 98, 69], ⟨256, true, (118691/1000000)⟩⟩, ⟨.polynomial 26, [52, 89, 26, 101, 13, 38, 74], ⟨47, true, (6751/50000)⟩⟩, ⟨.polynomial 64, [96, 102, 101, 97, 19, 39, 80], ⟨147, true, (177151/1000000)⟩⟩, ⟨.polynomial 69, [22, 37, 16, 107, 105, 17, 83], ⟨156, true, (137337/1000000)⟩⟩, ⟨.polynomial 54, [8, 44, 53, 107, 28, 96, 87], ⟨168, true, (134631/1000000)⟩⟩, ⟨.polynomial 55, [27, 49, 95, 15, 26, 39, 86], ⟨469, true, (16077/62500)⟩⟩, ⟨.polynomial 56, [24, 46, 102, 103, 23, 0, 81], ⟨369, true, (224421/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (224421/1000000)⟩, ⟨469, true, (16077/62500)⟩, ⟨168, true, (134631/1000000)⟩, ⟨156, true, (137337/1000000)⟩, ⟨147, true, (177151/1000000)⟩, ⟨47, true, (6751/50000)⟩, ⟨256, true, (118691/1000000)⟩, ⟨379, true, (60459/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨369, true, (224421/1000000)⟩, ⟨168, true, (134631/1000000)⟩, ⟨156, true, (137337/1000000)⟩, ⟨147, true, (177151/1000000)⟩, ⟨47, true, (6751/50000)⟩, ⟨256, true, (118691/1000000)⟩, ⟨379, true, (60459/500000)⟩, ⟨36, true, (29571/200000)⟩, ⟨78, true, (9211/62500)⟩, ⟨578, true, (299/3125)⟩, ⟨38, true, (15407/125000)⟩, ⟨359, true, (86161/500000)⟩, ⟨259, true, (3461/25000)⟩, ⟨589, true, (117509/1000000)⟩, ⟨59, true, (113357/1000000)⟩, ⟨235, true, (369599/1000000)⟩, ⟨69, true, (95887/1000000)⟩, ⟨68, true, (154847/1000000)⟩, ⟨189, true, (435017/1000000)⟩, ⟨345, true, (39403/125000)⟩, ⟨123, true, (88757/250000)⟩, ⟨234, true, (35049/100000)⟩, ⟨17, true, (156177/500000)⟩, ⟨45, true, (10861/25000)⟩, ⟨89, true, (177767/250000)⟩, ⟨58, true, (177767/250000)⟩, ⟨57, false, (604601/1000000)⟩, ⟨237, true, (16449/100000)⟩, ⟨679, true, (97299/500000)⟩, ⟨567, true, (3051/15625)⟩, ⟨67, true, (102909/1000000)⟩, ⟨57, true, (402247/1000000)⟩, ⟨456, true, (6211/25000)⟩, ⟨678, true, (101309/1000000)⟩, ⟨135, false, (10704/15625)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 29, 31, 32, 34, 35, 36, 38, 39, 40, 45, 52, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [15, 56, 69, 61, 20, 9, 34], ⟨278, true, (36853/250000)⟩⟩, ⟨.polynomial 29, [77, 75, 6], ⟨25, true, (304691/1000000)⟩⟩, ⟨.polynomial 32, [6, 10, 60], ⟨48, true, (93849/250000)⟩⟩, ⟨.polynomial 34, [76, 20, 4], ⟨18, true, (191239/500000)⟩⟩, ⟨.polynomial 35, [34, 20, 32], ⟨79, true, (196697/500000)⟩⟩, ⟨.polynomial 37, [66, 11, 60], ⟨389, true, (153459/500000)⟩⟩, ⟨.polynomial 67, [35, 15, 39], ⟨568, true, (392253/1000000)⟩⟩, ⟨.polynomial 66, [29, 33], ⟨15, true, (511/4000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (511/4000)⟩, ⟨568, true, (392253/1000000)⟩, ⟨389, true, (153459/500000)⟩, ⟨79, true, (196697/500000)⟩, ⟨18, true, (191239/500000)⟩, ⟨48, true, (93849/250000)⟩, ⟨25, true, (304691/1000000)⟩, ⟨278, true, (36853/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [27], ⟨135, false, (85597/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [63, 71, 82, 16, 33, 3, 27], ⟨689, true, (99963/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [62, 42, 84, 85, 7, 35], ⟨68, true, (77429/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 43, 85, 86, 89, 32, 26], ⟨236, true, (84563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [63, 5, 1, 86, 26, 36], ⟨69, true, (5997/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 6, 2, 87, 85, 70, 31], ⟨169, true, (12947/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 23, 22, 45, 86, 71, 32], ⟨179, true, (50149/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 5, 2, 4, 38, 75, 74], ⟨456, true, (249541/1000000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (249541/1000000)⟩, ⟨179, true, (50149/200000)⟩, ⟨169, true, (12947/100000)⟩, ⟨69, true, (5997/62500)⟩, ⟨236, true, (84563/500000)⟩, ⟨68, true, (77429/500000)⟩, ⟨689, true, (99963/250000)⟩, ⟨135, false, (85597/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 71, 11, 24, 39, 76, 75], ⟨457, true, (129409/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [67, 72, 12, 25, 42, 30], ⟨578, true, (95681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [67, 83, 88, 45, 30, 29, 77], ⟨579, true, (7067/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 81, 87, 7, 31, 30, 76], ⟨569, true, (1401/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 82, 88, 8, 19, 81, 76], ⟨678, true, (101321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 79, 20, 91, 19, 44, 46], ⟨57, true, (100691/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 80, 21, 92, 98, 97, 11], ⟨67, true, (1608/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [67, 81, 22, 93, 28, 7, 16], ⟨567, true, (195761/1000000)⟩⟩]
def state44 : List Endpoint := [⟨567, true, (195761/1000000)⟩, ⟨67, true, (1608/15625)⟩, ⟨57, true, (100691/250000)⟩, ⟨678, true, (101321/1000000)⟩, ⟨569, true, (1401/12500)⟩, ⟨579, true, (7067/62500)⟩, ⟨578, true, (95681/1000000)⟩, ⟨457, true, (129409/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [66, 7, 87, 89, 86, 59, 26], ⟨167, true, (58271/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [65, 7, 86, 88, 25, 5, 15], ⟨679, true, (195001/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [63, 82, 84, 29, 47, 46, 97], ⟨237, true, (164569/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [63, 82, 12, 83, 19, 78, 41], ⟨57, false, (30227/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [64, 83, 13, 84, 24, 52], ⟨78, true, (14739/100000)⟩⟩, ⟨.polynomial 41, [6, 8], ⟨58, true, (711083/1000000)⟩⟩, ⟨.polynomial 42, [7, 9], ⟨89, true, (711083/1000000)⟩⟩, ⟨.polynomial 60, [107, 18, 98], ⟨29, true, (8811/31250)⟩⟩]
def state45 : List Endpoint := [⟨29, true, (8811/31250)⟩, ⟨89, true, (711083/1000000)⟩, ⟨58, true, (711083/1000000)⟩, ⟨78, true, (14739/100000)⟩, ⟨57, false, (30227/50000)⟩, ⟨237, true, (164569/1000000)⟩, ⟨679, true, (195001/1000000)⟩, ⟨167, true, (58271/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨29, true, (8811/31250)⟩, ⟨89, true, (711083/1000000)⟩, ⟨58, true, (711083/1000000)⟩, ⟨78, true, (14739/100000)⟩, ⟨57, false, (30227/50000)⟩, ⟨237, true, (164569/1000000)⟩, ⟨679, true, (195001/1000000)⟩, ⟨167, true, (58271/500000)⟩, ⟨567, true, (195761/1000000)⟩, ⟨67, true, (1608/15625)⟩, ⟨57, true, (100691/250000)⟩, ⟨678, true, (101321/1000000)⟩, ⟨569, true, (1401/12500)⟩, ⟨579, true, (7067/62500)⟩, ⟨578, true, (95681/1000000)⟩, ⟨457, true, (129409/1000000)⟩, ⟨456, true, (249541/1000000)⟩, ⟨179, true, (50149/200000)⟩, ⟨169, true, (12947/100000)⟩, ⟨236, true, (84563/500000)⟩, ⟨68, true, (77429/500000)⟩, ⟨689, true, (99963/250000)⟩, ⟨135, false, (85597/125000)⟩, ⟨15, true, (511/4000)⟩, ⟨389, true, (153459/500000)⟩, ⟨25, true, (304691/1000000)⟩, ⟨168, true, (134631/1000000)⟩, ⟨47, true, (6751/50000)⟩, ⟨38, true, (15407/125000)⟩, ⟨359, true, (86161/500000)⟩, ⟨59, true, (113357/1000000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 30, 33, 36, 42, 43, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 0, [71, 70, 16], ⟨45, true, (435541/1000000)⟩⟩, ⟨.polynomial 43, [28, 4, 55], ⟨48, true, (37541/100000)⟩⟩, ⟨.polynomial 61, [71, 11, 9], ⟨17, true, (156227/500000)⟩⟩, ⟨.polynomial 44, [72, 23, 29], ⟨18, true, (382489/1000000)⟩⟩, ⟨.polynomial 45, [9, 70, 65], ⟨234, true, (350569/1000000)⟩⟩, ⟨.polynomial 46, [24, 69, 63], ⟨123, true, (177563/500000)⟩⟩, ⟨.polynomial 48, [67, 65, 21], ⟨345, true, (315409/1000000)⟩⟩, ⟨.polynomial 62, [66, 64, 21], ⟨358, true, (281681/1000000)⟩⟩]
def state46 : List Endpoint := [⟨358, true, (281681/1000000)⟩, ⟨345, true, (315409/1000000)⟩, ⟨123, true, (177563/500000)⟩, ⟨234, true, (350569/1000000)⟩, ⟨18, true, (382489/1000000)⟩, ⟨17, true, (156227/500000)⟩, ⟨48, true, (37541/100000)⟩, ⟨45, true, (435541/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [16, 22, 19], ⟨568, true, (392763/1000000)⟩⟩, ⟨.polynomial 49, [61, 26, 60], ⟨189, true, (87349/200000)⟩⟩, ⟨.polynomial 2, [84, 11, 10, 38, 59], ⟨28, true, (1919/15625)⟩⟩, ⟨.polynomial 4, [82, 13, 9, 81, 59], ⟨68, true, (77431/500000)⟩⟩, ⟨.polynomial 50, [82, 13, 42, 0, 59], ⟨69, true, (47977/500000)⟩⟩, ⟨.polynomial 5, [8, 73, 7, 6, 50], ⟨235, true, (36977/100000)⟩⟩, ⟨.polynomial 51, [13, 67, 37, 69, 48], ⟨59, true, (28399/250000)⟩⟩, ⟨.polynomial 9, [17, 70, 0, 71, 63], ⟨589, true, (23509/200000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (23509/200000)⟩, ⟨59, true, (28399/250000)⟩, ⟨235, true, (36977/100000)⟩, ⟨69, true, (47977/500000)⟩, ⟨68, true, (77431/500000)⟩, ⟨28, true, (1919/15625)⟩, ⟨189, true, (87349/200000)⟩, ⟨568, true, (392763/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [2, 69, 81, 45, 38], ⟨259, true, (138549/1000000)⟩⟩, ⟨.polynomial 10, [10, 70, 77, 72, 51], ⟨359, true, (172359/1000000)⟩⟩, ⟨.polynomial 13, [7, 10, 20, 85, 57], ⟨38, true, (123267/1000000)⟩⟩, ⟨.polynomial 52, [21, 70, 22, 3, 65], ⟨578, true, (95691/1000000)⟩⟩, ⟨.polynomial 14, [16, 71, 21, 72, 52], ⟨78, true, (73697/500000)⟩⟩, ⟨.polynomial 53, [16, 91, 14, 93, 7, 92, 63], ⟨36, true, (147917/1000000)⟩⟩, ⟨.polynomial 19, [81, 23, 35, 3, 4, 1, 69], ⟨379, true, (120937/1000000)⟩⟩, ⟨.polynomial 20, [83, 86, 76, 42, 5, 87, 58], ⟨256, true, (11871/100000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (11871/100000)⟩, ⟨379, true, (120937/1000000)⟩, ⟨36, true, (147917/1000000)⟩, ⟨78, true, (73697/500000)⟩, ⟨578, true, (95691/1000000)⟩, ⟨38, true, (123267/1000000)⟩, ⟨359, true, (172359/1000000)⟩, ⟨259, true, (138549/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 26, [49, 78, 26, 90, 13, 39, 63], ⟨47, true, (67529/500000)⟩⟩, ⟨.polynomial 64, [85, 91, 90, 86, 19, 40, 69], ⟨147, true, (177259/1000000)⟩⟩, ⟨.polynomial 69, [22, 38, 16, 96, 94, 17, 72], ⟨156, true, (137609/1000000)⟩⟩, ⟨.polynomial 54, [8, 45, 51, 96, 28, 85, 76], ⟨168, true, (67343/500000)⟩⟩, ⟨.polynomial 55, [27, 49, 84, 15, 26, 40, 75], ⟨469, true, (258161/1000000)⟩⟩, ⟨.polynomial 56, [24, 47, 91, 92, 23, 0, 70], ⟨369, true, (44999/200000)⟩⟩, ⟨.polynomial 65, [16, 82, 95, 87, 24, 10, 52], ⟨278, true, (29503/200000)⟩⟩, ⟨.polynomial 29, [103, 101, 7], ⟨25, true, (30471/100000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (30471/100000)⟩, ⟨278, true, (29503/200000)⟩, ⟨369, true, (44999/200000)⟩, ⟨469, true, (258161/1000000)⟩, ⟨168, true, (67343/500000)⟩, ⟨156, true, (137609/1000000)⟩, ⟨147, true, (177259/1000000)⟩, ⟨47, true, (67529/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [7, 11, 86], ⟨48, true, (93863/250000)⟩⟩, ⟨.polynomial 34, [102, 21, 5], ⟨18, true, (95637/250000)⟩⟩, ⟨.polynomial 35, [43, 21, 40], ⟨79, true, (393867/1000000)⟩⟩, ⟨.polynomial 57, [94, 92, 15], ⟨358, true, (281691/1000000)⟩⟩, ⟨.polynomial 37, [93, 13, 87], ⟨389, true, (306937/1000000)⟩⟩, ⟨.polynomial 67, [45, 17, 48], ⟨568, true, (392773/1000000)⟩⟩, ⟨.polynomial 66, [35, 42], ⟨15, true, (127809/1000000)⟩⟩, ⟨.polynomial 59, [32], ⟨135, false, (684591/1000000)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (684591/1000000)⟩, ⟨15, true, (127809/1000000)⟩, ⟨568, true, (392773/1000000)⟩, ⟨389, true, (306937/1000000)⟩, ⟨358, true, (281691/1000000)⟩, ⟨79, true, (393867/1000000)⟩, ⟨18, true, (95637/250000)⟩, ⟨48, true, (93863/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨135, false, (684591/1000000)⟩, ⟨15, true, (127809/1000000)⟩, ⟨568, true, (392773/1000000)⟩, ⟨389, true, (306937/1000000)⟩, ⟨358, true, (281691/1000000)⟩, ⟨79, true, (393867/1000000)⟩, ⟨18, true, (95637/250000)⟩, ⟨48, true, (93863/250000)⟩, ⟨25, true, (30471/100000)⟩, ⟨278, true, (29503/200000)⟩, ⟨369, true, (44999/200000)⟩, ⟨168, true, (67343/500000)⟩, ⟨156, true, (137609/1000000)⟩, ⟨147, true, (177259/1000000)⟩, ⟨47, true, (67529/500000)⟩, ⟨256, true, (11871/100000)⟩, ⟨36, true, (147917/1000000)⟩, ⟨78, true, (73697/500000)⟩, ⟨578, true, (95691/1000000)⟩, ⟨38, true, (123267/1000000)⟩, ⟨359, true, (172359/1000000)⟩, ⟨259, true, (138549/1000000)⟩, ⟨59, true, (28399/250000)⟩, ⟨235, true, (36977/100000)⟩, ⟨189, true, (87349/200000)⟩, ⟨123, true, (177563/500000)⟩, ⟨234, true, (350569/1000000)⟩, ⟨45, true, (435541/1000000)⟩, ⟨89, true, (711083/1000000)⟩, ⟨58, true, (711083/1000000)⟩, ⟨237, true, (164569/1000000)⟩, ⟨57, true, (100691/250000)⟩, ⟨456, true, (249541/1000000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 30, 34, 35, 39, 41, 42, 45, 50, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [52, 60, 71, 16, 28, 3, 24], ⟨689, true, (400299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [51, 33, 73, 74, 8, 30], ⟨68, true, (38717/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [52, 34, 74, 75, 78, 28, 25], ⟨236, true, (169161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [52, 5, 1, 75, 25, 31], ⟨69, true, (95997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [53, 6, 2, 76, 74, 59, 28], ⟨169, true, (25931/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [54, 23, 22, 36, 75, 60, 29], ⟨179, true, (125873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 5, 2, 4, 33, 64, 63], ⟨456, true, (125111/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 60, 12, 24, 34, 65, 64], ⟨457, true, (64763/500000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (64763/500000)⟩, ⟨456, true, (125111/500000)⟩, ⟨179, true, (125873/500000)⟩, ⟨169, true, (25931/200000)⟩, ⟨69, true, (95997/1000000)⟩, ⟨236, true, (169161/1000000)⟩, ⟨68, true, (38717/250000)⟩, ⟨689, true, (400299/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 71, 76, 38, 29, 28, 65], ⟨579, true, (14137/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 69, 75, 6, 30, 29, 64], ⟨569, true, (56051/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 70, 76, 7, 19, 69, 64], ⟨678, true, (101337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [53, 67, 20, 79, 19, 38, 40], ⟨57, true, (10077/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 68, 21, 80, 86, 85, 10], ⟨67, true, (102913/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [55, 69, 22, 81, 28, 6, 15], ⟨567, true, (49013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [54, 6, 75, 77, 74, 47, 26], ⟨167, true, (116597/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [53, 33, 74, 76, 25, 5, 14], ⟨679, true, (19523/100000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (19523/100000)⟩, ⟨167, true, (116597/1000000)⟩, ⟨567, true, (49013/250000)⟩, ⟨67, true, (102913/1000000)⟩, ⟨57, true, (10077/25000)⟩, ⟨678, true, (101337/1000000)⟩, ⟨569, true, (56051/500000)⟩, ⟨579, true, (14137/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [51, 70, 72, 29, 42, 41, 85], ⟨237, true, (164593/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [51, 70, 11, 71, 18, 66, 39], ⟨57, false, (1209/2000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [52, 71, 12, 72, 24, 46], ⟨78, true, (73701/500000)⟩⟩, ⟨.polynomial 41, [6, 8], ⟨58, true, (7111/10000)⟩⟩, ⟨.polynomial 42, [7, 9], ⟨89, true, (7111/10000)⟩⟩, ⟨.polynomial 60, [95, 17, 86], ⟨29, true, (281997/1000000)⟩⟩, ⟨.polynomial 0, [95, 94, 15], ⟨45, true, (218111/500000)⟩⟩, ⟨.polynomial 43, [37, 4, 79], ⟨48, true, (18773/50000)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (18773/50000)⟩, ⟨45, true, (218111/500000)⟩, ⟨29, true, (281997/1000000)⟩, ⟨89, true, (7111/10000)⟩, ⟨58, true, (7111/10000)⟩, ⟨78, true, (73701/500000)⟩, ⟨57, false, (1209/2000)⟩, ⟨237, true, (164593/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [95, 11, 9], ⟨17, true, (31251/100000)⟩⟩, ⟨.polynomial 44, [96, 23, 36], ⟨18, true, (191277/500000)⟩⟩, ⟨.polynomial 45, [9, 94, 89], ⟨234, true, (350593/1000000)⟩⟩, ⟨.polynomial 46, [24, 93, 87], ⟨123, true, (355161/1000000)⟩⟩, ⟨.polynomial 48, [91, 89, 20], ⟨345, true, (157763/500000)⟩⟩, ⟨.polynomial 68, [15, 47, 18], ⟨568, true, (9827/25000)⟩⟩, ⟨.polynomial 49, [84, 24, 83], ⟨189, true, (218873/500000)⟩⟩, ⟨.polynomial 2, [107, 10, 9, 50, 82], ⟨28, true, (30707/250000)⟩⟩]
def state54 : List Endpoint := [⟨28, true, (30707/250000)⟩, ⟨189, true, (218873/500000)⟩, ⟨568, true, (9827/25000)⟩, ⟨345, true, (157763/500000)⟩, ⟨123, true, (355161/1000000)⟩, ⟨234, true, (350593/1000000)⟩, ⟨18, true, (191277/500000)⟩, ⟨17, true, (31251/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 4, [105, 12, 8, 104, 82], ⟨68, true, (19359/125000)⟩⟩, ⟨.polynomial 50, [105, 12, 55, 0, 82], ⟨69, true, (12/125)⟩⟩, ⟨.polynomial 5, [7, 96, 6, 5, 73], ⟨235, true, (369851/1000000)⟩⟩, ⟨.polynomial 51, [12, 90, 36, 92, 71], ⟨59, true, (22749/200000)⟩⟩, ⟨.polynomial 9, [16, 93, 0, 94, 86], ⟨589, true, (1837/15625)⟩⟩, ⟨.polynomial 63, [2, 92, 104, 57, 37], ⟨259, true, (138617/1000000)⟩⟩, ⟨.polynomial 10, [9, 93, 100, 95, 74], ⟨359, true, (86191/500000)⟩⟩, ⟨.polynomial 13, [7, 43, 19, 108, 80], ⟨38, true, (4931/40000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (4931/40000)⟩, ⟨359, true, (86191/500000)⟩, ⟨259, true, (138617/1000000)⟩, ⟨589, true, (1837/15625)⟩, ⟨59, true, (22749/200000)⟩, ⟨235, true, (369851/1000000)⟩, ⟨69, true, (12/125)⟩, ⟨68, true, (19359/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨38, true, (4931/40000)⟩, ⟨359, true, (86191/500000)⟩, ⟨259, true, (138617/1000000)⟩, ⟨589, true, (1837/15625)⟩, ⟨59, true, (22749/200000)⟩, ⟨235, true, (369851/1000000)⟩, ⟨69, true, (12/125)⟩, ⟨68, true, (19359/125000)⟩, ⟨28, true, (30707/250000)⟩, ⟨189, true, (218873/500000)⟩, ⟨568, true, (9827/25000)⟩, ⟨345, true, (157763/500000)⟩, ⟨123, true, (355161/1000000)⟩, ⟨234, true, (350593/1000000)⟩, ⟨18, true, (191277/500000)⟩, ⟨17, true, (31251/100000)⟩, ⟨48, true, (18773/50000)⟩, ⟨45, true, (218111/500000)⟩, ⟨89, true, (7111/10000)⟩, ⟨58, true, (7111/10000)⟩, ⟨78, true, (73701/500000)⟩, ⟨57, false, (1209/2000)⟩, ⟨237, true, (164593/1000000)⟩, ⟨679, true, (19523/100000)⟩, ⟨567, true, (49013/250000)⟩, ⟨67, true, (102913/1000000)⟩, ⟨57, true, (10077/25000)⟩, ⟨678, true, (101337/1000000)⟩, ⟨569, true, (56051/500000)⟩, ⟨579, true, (14137/125000)⟩, ⟨457, true, (64763/500000)⟩, ⟨456, true, (125111/500000)⟩, ⟨169, true, (25931/200000)⟩, ⟨236, true, (169161/1000000)⟩, ⟨689, true, (400299/1000000)⟩, ⟨135, false, (684591/1000000)⟩, ⟨389, true, (306937/1000000)⟩, ⟨25, true, (30471/100000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨124, false, (166357624379/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨234, false, (115607885887/200000000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (269252292037/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 43, 48, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 52, [19, 58, 20, 3, 53], ⟨578, true, (47849/500000)⟩⟩, ⟨.polynomial 14, [15, 59, 19, 60, 40], ⟨78, true, (29481/200000)⟩⟩, ⟨.polynomial 53, [15, 79, 13, 81, 7, 80, 51], ⟨36, true, (147949/1000000)⟩⟩, ⟨.polynomial 19, [69, 21, 32, 3, 4, 1, 57], ⟨379, true, (120949/1000000)⟩⟩, ⟨.polynomial 20, [71, 74, 64, 37, 5, 75, 46], ⟨256, true, (118717/1000000)⟩⟩, ⟨.polynomial 26, [42, 66, 24, 78, 13, 35, 51], ⟨47, true, (67541/500000)⟩⟩, ⟨.polynomial 64, [73, 79, 78, 74, 18, 36, 57], ⟨147, true, (177323/1000000)⟩⟩, ⟨.polynomial 69, [21, 35, 16, 84, 82, 17, 60], ⟨156, true, (137767/1000000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (137767/1000000)⟩, ⟨147, true, (177323/1000000)⟩, ⟨47, true, (67541/500000)⟩, ⟨256, true, (118717/1000000)⟩, ⟨379, true, (120949/1000000)⟩, ⟨36, true, (147949/1000000)⟩, ⟨78, true, (29481/200000)⟩, ⟨578, true, (47849/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [8, 40, 44, 84, 26, 73, 64], ⟨168, true, (421/3125)⟩⟩, ⟨.polynomial 55, [26, 43, 72, 15, 25, 37, 63], ⟨469, true, (129359/500000)⟩⟩, ⟨.polynomial 56, [23, 42, 79, 80, 22, 0, 58], ⟨369, true, (112663/500000)⟩⟩, ⟨.polynomial 65, [16, 70, 83, 75, 23, 10, 46], ⟨278, true, (73787/500000)⟩⟩, ⟨.polynomial 29, [91, 89, 7], ⟨25, true, (304717/1000000)⟩⟩, ⟨.polynomial 32, [7, 11, 74], ⟨48, true, (375487/1000000)⟩⟩, ⟨.polynomial 34, [90, 21, 5], ⟨18, true, (5978/15625)⟩⟩, ⟨.polynomial 35, [40, 21, 38], ⟨79, true, (394143/1000000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (394143/1000000)⟩, ⟨18, true, (5978/15625)⟩, ⟨48, true, (375487/1000000)⟩, ⟨25, true, (304717/1000000)⟩, ⟨278, true, (73787/500000)⟩, ⟨369, true, (112663/500000)⟩, ⟨469, true, (129359/500000)⟩, ⟨168, true, (421/3125)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 37, [80, 12, 74], ⟨389, true, (306949/1000000)⟩⟩, ⟨.polynomial 67, [41, 16, 44], ⟨568, true, (393087/1000000)⟩⟩, ⟨.polynomial 66, [33, 39], ⟨15, true, (25569/200000)⟩⟩, ⟨.polynomial 59, [30], ⟨135, false, (342237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 85, 96, 17, 38, 3, 29], ⟨689, true, (400559/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [76, 52, 98, 99, 7, 40], ⟨68, true, (38719/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [77, 53, 99, 100, 103, 35, 27], ⟨236, true, (21147/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [77, 5, 1, 100, 27, 41], ⟨69, true, (96027/1000000)⟩⟩]
def state58 : List Endpoint := [⟨69, true, (96027/1000000)⟩, ⟨236, true, (21147/125000)⟩, ⟨68, true, (38719/250000)⟩, ⟨689, true, (400559/1000000)⟩, ⟨135, false, (342237/500000)⟩, ⟨15, true, (25569/200000)⟩, ⟨568, true, (393087/1000000)⟩, ⟨389, true, (306949/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [78, 6, 2, 101, 99, 84, 33], ⟨169, true, (129761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 24, 23, 51, 100, 85, 34], ⟨179, true, (252333/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [79, 5, 2, 4, 43, 89, 88], ⟨456, true, (250637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 85, 11, 25, 44, 90, 89], ⟨457, true, (129599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [81, 86, 12, 26, 47, 31], ⟨578, true, (95699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [81, 97, 102, 51, 31, 30, 91], ⟨579, true, (11311/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 95, 101, 7, 32, 31, 90], ⟨569, true, (28029/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [81, 96, 102, 8, 19, 95, 90], ⟨678, true, (50673/500000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (50673/500000)⟩, ⟨569, true, (28029/250000)⟩, ⟨579, true, (11311/100000)⟩, ⟨578, true, (95699/1000000)⟩, ⟨457, true, (129599/1000000)⟩, ⟨456, true, (250637/1000000)⟩, ⟨179, true, (252333/1000000)⟩, ⟨169, true, (129761/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨678, true, (50673/500000)⟩, ⟨569, true, (28029/250000)⟩, ⟨579, true, (11311/100000)⟩, ⟨578, true, (95699/1000000)⟩, ⟨457, true, (129599/1000000)⟩, ⟨456, true, (250637/1000000)⟩, ⟨179, true, (252333/1000000)⟩, ⟨169, true, (129761/1000000)⟩, ⟨69, true, (96027/1000000)⟩, ⟨236, true, (21147/125000)⟩, ⟨68, true, (38719/250000)⟩, ⟨689, true, (400559/1000000)⟩, ⟨135, false, (342237/500000)⟩, ⟨15, true, (25569/200000)⟩, ⟨568, true, (393087/1000000)⟩, ⟨389, true, (306949/1000000)⟩, ⟨18, true, (5978/15625)⟩, ⟨25, true, (304717/1000000)⟩, ⟨278, true, (73787/500000)⟩, ⟨369, true, (112663/500000)⟩, ⟨168, true, (421/3125)⟩, ⟨156, true, (137767/1000000)⟩, ⟨147, true, (177323/1000000)⟩, ⟨47, true, (67541/500000)⟩, ⟨256, true, (118717/1000000)⟩, ⟨38, true, (4931/40000)⟩, ⟨59, true, (22749/200000)⟩, ⟨123, true, (355161/1000000)⟩, ⟨234, true, (350593/1000000)⟩, ⟨45, true, (218111/500000)⟩, ⟨89, true, (7111/10000)⟩, ⟨58, true, (7111/10000)⟩, ⟨146, true, (165081/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (56546714539/125000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨345, false, (11497168139/25000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 32, 36, 44, 45, 49, 50, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [41, 53, 18, 64, 17, 29, 31], ⟨57, true, (201637/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [42, 54, 19, 65, 71, 70, 11], ⟨67, true, (20583/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [43, 55, 20, 66, 26, 7, 16], ⟨567, true, (7849/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [42, 7, 61, 63, 60, 35, 24], ⟨167, true, (116629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [41, 7, 60, 62, 23, 5, 15], ⟨679, true, (48841/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 56, 58, 27, 33, 32, 70], ⟨237, true, (82301/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,5, false⟩, [39, 56, 12, 57, 19, 52, 32], ⟨57, false, (24179/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [40, 57, 13, 58, 23, 37], ⟨78, true, (14741/100000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (14741/100000)⟩, ⟨57, false, (24179/40000)⟩, ⟨237, true, (82301/500000)⟩, ⟨679, true, (48841/250000)⟩, ⟨167, true, (116629/1000000)⟩, ⟨567, true, (7849/40000)⟩, ⟨67, true, (20583/200000)⟩, ⟨57, true, (201637/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [6, 8], ⟨58, true, (711111/1000000)⟩⟩, ⟨.polynomial 42, [7, 9], ⟨89, true, (711111/1000000)⟩⟩, ⟨.polynomial 60, [80, 18, 71], ⟨29, true, (282027/1000000)⟩⟩, ⟨.polynomial 0, [80, 79, 16], ⟨45, true, (436637/1000000)⟩⟩, ⟨.polynomial 43, [35, 4, 65], ⟨48, true, (93873/250000)⟩⟩, ⟨.polynomial 61, [80, 11, 9], ⟨17, true, (9767/31250)⟩⟩, ⟨.polynomial 44, [81, 24, 34], ⟨18, true, (95649/250000)⟩⟩, ⟨.polynomial 45, [9, 79, 75], ⟨234, true, (175301/500000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (175301/500000)⟩, ⟨18, true, (95649/250000)⟩, ⟨17, true, (9767/31250)⟩, ⟨48, true, (93873/250000)⟩, ⟨45, true, (436637/1000000)⟩, ⟨29, true, (282027/1000000)⟩, ⟨89, true, (711111/1000000)⟩, ⟨58, true, (711111/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 46, [25, 78, 73], ⟨123, true, (44397/125000)⟩⟩, ⟨.polynomial 48, [77, 75, 21], ⟨345, true, (315599/1000000)⟩⟩, ⟨.polynomial 62, [76, 74, 21], ⟨358, true, (281699/1000000)⟩⟩, ⟨.polynomial 49, [70, 25, 69], ⟨189, true, (438333/1000000)⟩⟩, ⟨.polynomial 2, [92, 10, 9, 45, 68], ⟨28, true, (122837/1000000)⟩⟩, ⟨.polynomial 4, [90, 12, 8, 89, 68], ⟨68, true, (77439/500000)⟩⟩, ⟨.polynomial 50, [90, 12, 48, 0, 68], ⟨69, true, (24007/250000)⟩⟩, ⟨.polynomial 5, [7, 82, 6, 5, 61], ⟨235, true, (184947/500000)⟩⟩]
def state62 : List Endpoint := [⟨235, true, (184947/500000)⟩, ⟨69, true, (24007/250000)⟩, ⟨68, true, (77439/500000)⟩, ⟨28, true, (122837/1000000)⟩, ⟨189, true, (438333/1000000)⟩, ⟨358, true, (281699/1000000)⟩, ⟨345, true, (315599/1000000)⟩, ⟨123, true, (44397/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [12, 76, 37, 78, 59], ⟨59, true, (28459/250000)⟩⟩, ⟨.polynomial 9, [16, 79, 0, 80, 72], ⟨589, true, (117583/1000000)⟩⟩, ⟨.polynomial 10, [8, 78, 85, 80, 61], ⟨359, true, (172397/1000000)⟩⟩, ⟨.polynomial 13, [6, 8, 18, 92, 67], ⟨38, true, (1541/12500)⟩⟩, ⟨.polynomial 52, [19, 78, 20, 2, 73], ⟨578, true, (95703/1000000)⟩⟩, ⟨.polynomial 14, [14, 79, 19, 80, 62], ⟨78, true, (36853/250000)⟩⟩, ⟨.polynomial 53, [14, 98, 12, 100, 6, 99, 72], ⟨36, true, (147967/1000000)⟩⟩, ⟨.polynomial 19, [89, 21, 33, 3, 4, 1, 77], ⟨379, true, (120957/1000000)⟩⟩]
def state63 : List Endpoint := [⟨379, true, (120957/1000000)⟩, ⟨36, true, (147967/1000000)⟩, ⟨78, true, (36853/250000)⟩, ⟨578, true, (95703/1000000)⟩, ⟨38, true, (1541/12500)⟩, ⟨359, true, (172397/1000000)⟩, ⟨589, true, (117583/1000000)⟩, ⟨59, true, (28459/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨379, true, (120957/1000000)⟩, ⟨36, true, (147967/1000000)⟩, ⟨78, true, (36853/250000)⟩, ⟨578, true, (95703/1000000)⟩, ⟨38, true, (1541/12500)⟩, ⟨359, true, (172397/1000000)⟩, ⟨59, true, (28459/250000)⟩, ⟨235, true, (184947/500000)⟩, ⟨69, true, (24007/250000)⟩, ⟨68, true, (77439/500000)⟩, ⟨28, true, (122837/1000000)⟩, ⟨189, true, (438333/1000000)⟩, ⟨345, true, (315599/1000000)⟩, ⟨123, true, (44397/125000)⟩, ⟨234, true, (175301/500000)⟩, ⟨17, true, (9767/31250)⟩, ⟨45, true, (436637/1000000)⟩, ⟨89, true, (711111/1000000)⟩, ⟨58, true, (711111/1000000)⟩, ⟨57, false, (24179/40000)⟩, ⟨679, true, (48841/250000)⟩, ⟨567, true, (7849/40000)⟩, ⟨67, true, (20583/200000)⟩, ⟨57, true, (201637/500000)⟩, ⟨678, true, (50673/500000)⟩, ⟨457, true, (129599/1000000)⟩, ⟨456, true, (250637/1000000)⟩, ⟨169, true, (129761/1000000)⟩, ⟨236, true, (21147/125000)⟩, ⟨135, false, (342237/500000)⟩, ⟨389, true, (306949/1000000)⟩, ⟨25, true, (304717/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨248, false, (116075509271/200000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨235, false, (726349/1000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨13, false, (6082349949/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 23, 25, 27, 29, 30, 31, 32, 36, 37, 39, 41, 44, 47, 49, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 20, [56, 58, 49, 28, 5, 59, 35], ⟨256, true, (59361/500000)⟩⟩, ⟨.polynomial 26, [32, 51, 19, 62, 11, 26, 38], ⟨47, true, (16887/125000)⟩⟩, ⟨.polynomial 64, [58, 63, 62, 59, 15, 27, 43], ⟨147, true, (177361/1000000)⟩⟩, ⟨.polynomial 54, [7, 30, 33, 67, 20, 57, 48], ⟨168, true, (134739/1000000)⟩⟩, ⟨.polynomial 65, [11, 52, 64, 57, 17, 7, 33], ⟨278, true, (14761/100000)⟩⟩, ⟨.polynomial 29, [72, 70, 4], ⟨25, true, (152361/500000)⟩⟩, ⟨.polynomial 32, [4, 8, 56], ⟨48, true, (93877/250000)⟩⟩, ⟨.polynomial 34, [71, 16, 3], ⟨18, true, (382617/1000000)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (382617/1000000)⟩, ⟨48, true, (93877/250000)⟩, ⟨25, true, (152361/500000)⟩, ⟨278, true, (14761/100000)⟩, ⟨168, true, (134739/1000000)⟩, ⟨147, true, (177361/1000000)⟩, ⟨47, true, (16887/125000)⟩, ⟨256, true, (59361/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 35, [30, 16, 28], ⟨79, true, (394307/1000000)⟩⟩, ⟨.polynomial 57, [64, 62, 12], ⟨358, true, (281703/1000000)⟩⟩, ⟨.polynomial 37, [63, 10, 57], ⟨389, true, (306957/1000000)⟩⟩, ⟨.polynomial 67, [32, 14, 35], ⟨568, true, (196637/500000)⟩⟩, ⟨.polynomial 66, [27, 31], ⟨15, true, (63933/500000)⟩⟩, ⟨.polynomial 59, [25], ⟨135, false, (684401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [60, 68, 78, 15, 31, 3, 25], ⟨689, true, (50089/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [59, 41, 80, 81, 8, 33], ⟨68, true, (484/3125)⟩⟩]
def state65 : List Endpoint := [⟨68, true, (484/3125)⟩, ⟨689, true, (50089/125000)⟩, ⟨135, false, (684401/1000000)⟩, ⟨15, true, (63933/500000)⟩, ⟨568, true, (196637/500000)⟩, ⟨389, true, (306957/1000000)⟩, ⟨358, true, (281703/1000000)⟩, ⟨79, true, (394307/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 42, 81, 82, 85, 30, 23], ⟨236, true, (5287/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [60, 5, 1, 82, 23, 34], ⟨69, true, (19209/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [61, 6, 2, 83, 81, 67, 29], ⟨169, true, (4057/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 22, 21, 42, 82, 68, 30], ⟨179, true, (252681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 5, 2, 4, 36, 72, 71], ⟨456, true, (250887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [63, 68, 12, 23, 37, 73, 72], ⟨457, true, (129643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 76, 81, 5, 17, 75, 70], ⟨678, true, (101351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [61, 73, 18, 84, 17, 39, 41], ⟨57, true, (6303/15625)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (6303/15625)⟩, ⟨678, true, (101351/1000000)⟩, ⟨457, true, (129643/1000000)⟩, ⟨456, true, (250887/1000000)⟩, ⟨179, true, (252681/1000000)⟩, ⟨169, true, (4057/31250)⟩, ⟨69, true, (19209/200000)⟩, ⟨236, true, (5287/31250)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨57, true, (6303/15625)⟩, ⟨678, true, (101351/1000000)⟩, ⟨457, true, (129643/1000000)⟩, ⟨456, true, (250887/1000000)⟩, ⟨179, true, (252681/1000000)⟩, ⟨169, true, (4057/31250)⟩, ⟨69, true, (19209/200000)⟩, ⟨236, true, (5287/31250)⟩, ⟨68, true, (484/3125)⟩, ⟨135, false, (684401/1000000)⟩, ⟨15, true, (63933/500000)⟩, ⟨389, true, (306957/1000000)⟩, ⟨358, true, (281703/1000000)⟩, ⟨18, true, (382617/1000000)⟩, ⟨25, true, (152361/500000)⟩, ⟨168, true, (134739/1000000)⟩, ⟨147, true, (177361/1000000)⟩, ⟨47, true, (16887/125000)⟩, ⟨38, true, (1541/12500)⟩, ⟨123, true, (44397/125000)⟩, ⟨234, true, (175301/500000)⟩, ⟨89, true, (711111/1000000)⟩, ⟨67, true, (20583/200000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (675079618433/1000000000000)⟩, ⟨145, false, (92231662447/200000000000)⟩, ⟨134, false, (814181849833/1000000000000)⟩, ⟨258, false, (204282496073/250000000000)⟩, ⟨245, false, (13024069729/20000000000)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨89, false, (436067/500000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨39, false, (2258883361899/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8426057819/15625000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 18, 20, 21, 22, 28, 37, 38, 41, 46, 56, 57, 58, 60, 61, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 35, 37, 16, 20, 19, 49], ⟨237, true, (32921/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [24, 35, 5, 36, 14, 22], ⟨78, true, (29483/200000)⟩⟩, ⟨.polynomial 41, [24, 3], ⟨58, true, (177779/250000)⟩⟩, ⟨.polynomial 42, [25, 4], ⟨89, true, (177779/250000)⟩⟩, ⟨.polynomial 60, [58, 10, 49], ⟨29, true, (56409/200000)⟩⟩, ⟨.polynomial 0, [58, 57, 8], ⟨45, true, (436887/1000000)⟩⟩, ⟨.polynomial 43, [23, 4, 43], ⟨48, true, (375511/1000000)⟩⟩, ⟨.polynomial 44, [58, 15, 22], ⟨18, true, (382619/1000000)⟩⟩]
def state67 : List Endpoint := [⟨18, true, (382619/1000000)⟩, ⟨48, true, (375511/1000000)⟩, ⟨45, true, (436887/1000000)⟩, ⟨29, true, (56409/200000)⟩, ⟨89, true, (177779/250000)⟩, ⟨58, true, (177779/250000)⟩, ⟨78, true, (29483/200000)⟩, ⟨237, true, (32921/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 45, [7, 56, 52], ⟨234, true, (70121/200000)⟩⟩, ⟨.polynomial 46, [16, 55, 50], ⟨123, true, (22199/62500)⟩⟩, ⟨.polynomial 47, [56, 55, 15], ⟨129, true, (19739/62500)⟩⟩, ⟨.polynomial 48, [55, 53, 13], ⟨345, true, (315643/1000000)⟩⟩, ⟨.polynomial 49, [47, 16, 46], ⟨189, true, (438681/1000000)⟩⟩, ⟨.polynomial 2, [69, 9, 8, 31, 46], ⟨28, true, (61421/500000)⟩⟩, ⟨.polynomial 4, [67, 11, 7, 66, 46], ⟨68, true, (154881/1000000)⟩⟩, ⟨.polynomial 5, [6, 58, 5, 3, 41], ⟨235, true, (184959/500000)⟩⟩]
def state68 : List Endpoint := [⟨235, true, (184959/500000)⟩, ⟨68, true, (154881/1000000)⟩, ⟨28, true, (61421/500000)⟩, ⟨189, true, (438681/1000000)⟩, ⟨345, true, (315643/1000000)⟩, ⟨129, true, (19739/62500)⟩, ⟨123, true, (22199/62500)⟩, ⟨234, true, (70121/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 51, [10, 52, 26, 54, 41], ⟨59, true, (113891/1000000)⟩⟩, ⟨.polynomial 9, [14, 55, 0, 56, 49], ⟨589, true, (14699/125000)⟩⟩, ⟨.polynomial 13, [4, 30, 15, 67, 45], ⟨38, true, (123283/1000000)⟩⟩, ⟨.polynomial 52, [16, 53, 17, 1, 49], ⟨578, true, (47853/500000)⟩⟩, ⟨.polynomial 14, [12, 54, 16, 55, 43], ⟨78, true, (18427/125000)⟩⟩, ⟨.polynomial 53, [12, 73, 9, 75, 5, 74, 49], ⟨36, true, (147977/1000000)⟩⟩, ⟨.polynomial 26, [36, 59, 19, 70, 8, 24, 49], ⟨47, true, (27021/200000)⟩⟩, ⟨.polynomial 54, [4, 28, 34, 74, 19, 64, 56], ⟨168, true, (539/4000)⟩⟩]
def state69 : List Endpoint := [⟨168, true, (539/4000)⟩, ⟨47, true, (27021/200000)⟩, ⟨36, true, (147977/1000000)⟩, ⟨78, true, (18427/125000)⟩, ⟨578, true, (47853/500000)⟩, ⟨38, true, (123283/1000000)⟩, ⟨589, true, (14699/125000)⟩, ⟨59, true, (113891/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨168, true, (539/4000)⟩, ⟨47, true, (27021/200000)⟩, ⟨36, true, (147977/1000000)⟩, ⟨78, true, (18427/125000)⟩, ⟨578, true, (47853/500000)⟩, ⟨235, true, (184959/500000)⟩, ⟨68, true, (154881/1000000)⟩, ⟨189, true, (438681/1000000)⟩, ⟨345, true, (315643/1000000)⟩, ⟨129, true, (19739/62500)⟩, ⟨123, true, (22199/62500)⟩, ⟨234, true, (70121/200000)⟩, ⟨89, true, (177779/250000)⟩, ⟨58, true, (177779/250000)⟩, ⟨57, true, (6303/15625)⟩, ⟨456, true, (250887/1000000)⟩, ⟨135, false, (684401/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨123, false, (19003468887/31250000000)⟩, ⟨58, false, (436067/500000)⟩, ⟨45, false, (652472937963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87752643143/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 8, 9, 11, 12, 13, 14, 15, 20, 21, 24, 27, 33, 47, 53, 55, 56, 58, 59, 60, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 65, [5, 22, 31, 25, 10, 4, 16], ⟨278, true, (9227/62500)⟩⟩, ⟨.polynomial 70, [3, 36, 27], ⟨13, true, (333977/1000000)⟩⟩, ⟨.polynomial 32, [3, 5, 26], ⟨48, true, (375521/1000000)⟩⟩, ⟨.polynomial 34, [38, 9, 3], ⟨18, true, (382631/1000000)⟩⟩, ⟨.polynomial 71, [36, 3, 28], ⟨248, true, (5213/15625)⟩⟩, ⟨.polynomial 57, [32, 30, 9], ⟨358, true, (140853/500000)⟩⟩, ⟨.polynomial 59, [14], ⟨135, false, (684357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [27, 22, 43, 44, 4, 20], ⟨68, true, (154883/1000000)⟩⟩]
def state70 : List Endpoint := [⟨68, true, (154883/1000000)⟩, ⟨135, false, (684357/1000000)⟩, ⟨358, true, (140853/500000)⟩, ⟨248, true, (5213/15625)⟩, ⟨18, true, (382631/1000000)⟩, ⟨48, true, (375521/1000000)⟩, ⟨13, true, (333977/1000000)⟩, ⟨278, true, (9227/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [28, 23, 44, 45, 47, 19, 13], ⟨236, true, (42297/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [28, 13, 12, 23, 43, 32, 16], ⟨179, true, (252889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [28, 36, 40, 1, 9, 35, 32], ⟨678, true, (20271/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [28, 32, 1, 33, 7, 23], ⟨78, true, (73709/500000)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (73709/500000)⟩, ⟨678, true, (20271/200000)⟩, ⟨179, true, (252889/1000000)⟩, ⟨236, true, (42297/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-333977/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-375521/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-177779/250000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-70121/200000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-5213/15625),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-19739/62500),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-140853/500000),[])]
def factor10 : Polynomial := [((684357/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((684357/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-154883/1000000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-73709/500000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-20271/200000),[])]
def factor30 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (333977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((333977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (375521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((375521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (177779/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((177779/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (70121/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((70121/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (5213/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((5213/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (19739/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((19739/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (140853/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((140853/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (315643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((315643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (684357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((684357/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (154883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((154883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (73709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((73709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨678, true, (20271/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((20271/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((67191/500000),(210137/500000)), ((137557/1000000),(188067/500000)), ((592571/1000000),(827407/1000000)), ((273753/500000),(378441/500000)), ((272181/500000),(378441/500000)), ((113/200),(810461/1000000)), ((158313/1000000),(188853/500000)), ((144067/500000),(68701/125000)), ((329797/500000),(164903/200000)), ((7089/25000),(31477/62500)), ((854627/1000000),1), ((67191/500000),(380961/1000000)), ((13311/50000),(546183/1000000)), ((168727/200000),1)]

def box0 : Box := [((128037/1000000),(223859/500000)), ((131137/1000000),(12903/31250)), ((571697/1000000),(428727/500000)), ((21509/40000),(159163/200000)), ((535943/1000000),(159163/200000)), ((271597/500000),(26163/31250)), ((130903/1000000),(105119/250000)), ((279531/1000000),(600943/1000000)), ((636907/1000000),(431263/500000)), ((1093/4000),(569407/1000000)), ((827767/1000000),1), ((128043/1000000),(411829/1000000)), ((112253/500000),(31657/55000)), ((419527/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(128037/1000000)⟩, ⟨1,1,true,(131137/1000000)⟩, ⟨2,0,false,(223859/500000)⟩, ⟨3,11,false,(210147/500000)⟩, ⟨4,13,true,(419527/500000)⟩, ⟨5,11,true,(128043/1000000)⟩, ⟨6,2,true,(571697/1000000)⟩, ⟨7,11,false,(411829/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128037/1000000),(223859/500000)), ((131137/1000000),(12903/31250)), ((571697/1000000),(422987/500000)), ((21509/40000),(159163/200000)), ((535943/1000000),(7791/10000)), ((271597/500000),(82933/100000)), ((33153/250000),(105119/250000)), ((279531/1000000),(600943/1000000)), ((636907/1000000),(431263/500000)), ((1093/4000),(569407/1000000)), ((419339/500000),1), ((128043/1000000),(411829/1000000)), ((23419/100000),(575513/1000000)), ((419527/500000),1)]
def cutGroup1 : List Cut := [⟨8,12,true,(23419/100000)⟩, ⟨9,2,false,(422987/500000)⟩, ⟨9,10,true,(419339/500000)⟩, ⟨10,4,false,(78121/100000)⟩, ⟨11,4,false,(7791/10000)⟩, ⟨12,5,false,(82933/100000)⟩, ⟨12,12,false,(575513/1000000)⟩, ⟨13,6,true,(33153/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128037/1000000),(223859/500000)), ((131137/1000000),(12903/31250)), ((571697/1000000),(422987/500000)), ((21509/40000),(159163/200000)), ((535943/1000000),(7791/10000)), ((271597/500000),(82933/100000)), ((13609/100000),(13009/31250)), ((7073/25000),(117879/200000)), ((636907/1000000),(170457/200000)), ((137729/500000),(553483/1000000)), ((419339/500000),1), ((128043/1000000),(411829/1000000)), ((23419/100000),(575513/1000000)), ((419527/500000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(117879/200000)⟩, ⟨15,7,true,(7073/25000)⟩, ⟨16,8,false,(860731/1000000)⟩, ⟨17,8,false,(170457/200000)⟩, ⟨18,9,true,(137729/500000)⟩, ⟨19,9,false,(553483/1000000)⟩, ⟨20,6,true,(13609/100000)⟩, ⟨21,6,false,(13009/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130099/1000000),(223859/500000)), ((133003/1000000),(198987/500000)), ((571697/1000000),(422987/500000)), ((21509/40000),(7791/10000)), ((21509/40000),(7791/10000)), ((551203/1000000),(82933/100000)), ((13609/100000),(13009/31250)), ((7073/25000),(117879/200000)), ((644907/1000000),(170457/200000)), ((137729/500000),(553483/1000000)), ((419339/500000),1), ((130099/1000000),(411829/1000000)), ((23419/100000),(575513/1000000)), ((419527/500000),1)]
def cutGroup3 : List Cut := [⟨22,8,true,(644907/1000000)⟩, ⟨23,0,true,(130099/1000000)⟩, ⟨24,11,true,(130099/1000000)⟩, ⟨25,1,true,(133003/1000000)⟩, ⟨26,3,false,(7791/10000)⟩, ⟨26,4,true,(21509/40000)⟩, ⟨27,5,true,(551203/1000000)⟩, ⟨28,1,false,(198987/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3261/25000),(217273/500000)), ((33267/250000),(197981/500000)), ((571697/1000000),(422987/500000)), ((8453/15625),(7791/10000)), ((21509/40000),(7791/10000)), ((551203/1000000),(82933/100000)), ((13609/100000),(13009/31250)), ((7073/25000),(117879/200000)), ((644907/1000000),(170457/200000)), ((137729/500000),(553483/1000000)), ((419339/500000),1), ((130451/1000000),(403579/1000000)), ((23419/100000),(575513/1000000)), ((841359/1000000),1)]
def cutGroup4 : List Cut := [⟨28,3,true,(8453/15625)⟩, ⟨0,0,true,(3261/25000)⟩, ⟨1,1,true,(33267/250000)⟩, ⟨2,0,false,(217273/500000)⟩, ⟨3,11,false,(403579/1000000)⟩, ⟨4,13,true,(841359/1000000)⟩, ⟨5,11,true,(130451/1000000)⟩, ⟨6,1,false,(197981/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3261/25000),(217273/500000)), ((33267/250000),(197981/500000)), ((14577/25000),(835821/1000000)), ((8453/15625),(7791/10000)), ((21509/40000),(766819/1000000)), ((551203/1000000),(819853/1000000)), ((13609/100000),(13009/31250)), ((7073/25000),(117879/200000)), ((644907/1000000),(170457/200000)), ((137729/500000),(553483/1000000)), ((105863/125000),1), ((130451/1000000),(197129/500000)), ((125287/500000),(575513/1000000)), ((841359/1000000),1)]
def cutGroup5 : List Cut := [⟨6,2,true,(14577/25000)⟩, ⟨7,11,false,(197129/500000)⟩, ⟨8,12,true,(125287/500000)⟩, ⟨9,2,false,(835821/1000000)⟩, ⟨9,10,true,(105863/125000)⟩, ⟨10,4,false,(770287/1000000)⟩, ⟨11,4,false,(766819/1000000)⟩, ⟨12,5,false,(819853/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3261/25000),(217273/500000)), ((33267/250000),(197981/500000)), ((14577/25000),(835821/1000000)), ((8453/15625),(7791/10000)), ((21509/40000),(766819/1000000)), ((551203/1000000),(819853/1000000)), ((75779/500000),(198639/500000)), ((71331/250000),(71887/125000)), ((644907/1000000),(20943/25000)), ((55573/200000),(525987/1000000)), ((105863/125000),1), ((130451/1000000),(197129/500000)), ((125287/500000),(559599/1000000)), ((841359/1000000),1)]
def cutGroup6 : List Cut := [⟨12,12,false,(559599/1000000)⟩, ⟨14,7,false,(71887/125000)⟩, ⟨15,7,true,(71331/250000)⟩, ⟨17,8,false,(20943/25000)⟩, ⟨18,9,true,(55573/200000)⟩, ⟨19,9,false,(525987/1000000)⟩, ⟨20,6,true,(75779/500000)⟩, ⟨21,6,false,(198639/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8271/62500),(217273/500000)), ((135269/1000000),(386131/1000000)), ((14577/25000),(835821/1000000)), ((8453/15625),(766819/1000000)), ((8453/15625),(766819/1000000)), ((558613/1000000),(819853/1000000)), ((75779/500000),(198639/500000)), ((71331/250000),(71887/125000)), ((652223/1000000),(20943/25000)), ((55573/200000),(525987/1000000)), ((105863/125000),1), ((8271/62500),(197129/500000)), ((125287/500000),(559599/1000000)), ((841359/1000000),1)]
def cutGroup7 : List Cut := [⟨22,8,true,(652223/1000000)⟩, ⟨23,0,true,(8271/62500)⟩, ⟨24,11,true,(8271/62500)⟩, ⟨25,1,true,(135269/1000000)⟩, ⟨26,3,false,(766819/1000000)⟩, ⟨26,4,true,(8453/15625)⟩, ⟨27,5,true,(558613/1000000)⟩, ⟨28,1,false,(386131/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((8297/62500),(210137/500000)), ((135351/1000000),(378601/1000000)), ((14577/25000),(835821/1000000)), ((272181/500000),(766819/1000000)), ((8453/15625),(766819/1000000)), ((558613/1000000),(819853/1000000)), ((75779/500000),(198639/500000)), ((71331/250000),(71887/125000)), ((652223/1000000),(20943/25000)), ((55573/200000),(525987/1000000)), ((105863/125000),1), ((132767/1000000),(195649/500000)), ((125287/500000),(559599/1000000)), ((168727/200000),1)]
def cutGroup8 : List Cut := [⟨28,3,true,(272181/500000)⟩, ⟨0,0,true,(8297/62500)⟩, ⟨1,1,true,(135351/1000000)⟩, ⟨2,0,false,(210137/500000)⟩, ⟨3,11,false,(195649/500000)⟩, ⟨4,13,true,(168727/200000)⟩, ⟨5,11,true,(132767/1000000)⟩, ⟨6,1,false,(378601/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((8297/62500),(210137/500000)), ((135351/1000000),(378601/1000000)), ((592571/1000000),(827407/1000000)), ((272181/500000),(766819/1000000)), ((8453/15625),(378441/500000)), ((558613/1000000),(810461/1000000)), ((75779/500000),(198639/500000)), ((71331/250000),(71887/125000)), ((652223/1000000),(20943/25000)), ((55573/200000),(525987/1000000)), ((854627/1000000),1), ((132767/1000000),(380961/1000000)), ((13311/50000),(559599/1000000)), ((168727/200000),1)]
def cutGroup9 : List Cut := [⟨6,2,true,(592571/1000000)⟩, ⟨7,11,false,(380961/1000000)⟩, ⟨8,12,true,(13311/50000)⟩, ⟨9,2,false,(827407/1000000)⟩, ⟨9,10,true,(854627/1000000)⟩, ⟨10,4,false,(23787/31250)⟩, ⟨11,4,false,(378441/500000)⟩, ⟨12,5,false,(810461/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((8297/62500),(210137/500000)), ((135351/1000000),(378601/1000000)), ((592571/1000000),(827407/1000000)), ((272181/500000),(766819/1000000)), ((8453/15625),(378441/500000)), ((558613/1000000),(810461/1000000)), ((75779/500000),(198639/500000)), ((144067/500000),(68701/125000)), ((652223/1000000),(164903/200000)), ((7089/25000),(31477/62500)), ((854627/1000000),1), ((132767/1000000),(380961/1000000)), ((13311/50000),(546183/1000000)), ((168727/200000),1)]
def cutGroup10 : List Cut := [⟨12,12,false,(546183/1000000)⟩, ⟨14,7,false,(68701/125000)⟩, ⟨15,7,true,(287637/1000000)⟩, ⟨17,8,false,(164903/200000)⟩, ⟨18,9,true,(280179/1000000)⟩, ⟨29,9,true,(7089/25000)⟩, ⟨30,7,true,(144067/500000)⟩, ⟨19,9,false,(31477/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((67191/500000),(210137/500000)), ((137557/1000000),(378601/1000000)), ((592571/1000000),(827407/1000000)), ((272181/500000),(378441/500000)), ((272181/500000),(378441/500000)), ((558613/1000000),(810461/1000000)), ((158313/1000000),(188853/500000)), ((144067/500000),(68701/125000)), ((329797/500000),(164903/200000)), ((7089/25000),(31477/62500)), ((854627/1000000),1), ((67191/500000),(380961/1000000)), ((13311/50000),(546183/1000000)), ((168727/200000),1)]
def cutGroup11 : List Cut := [⟨20,6,true,(158313/1000000)⟩, ⟨21,6,false,(188853/500000)⟩, ⟨22,8,true,(329797/500000)⟩, ⟨23,0,true,(67191/500000)⟩, ⟨24,11,true,(67191/500000)⟩, ⟨25,1,true,(137557/1000000)⟩, ⟨26,3,false,(378441/500000)⟩, ⟨26,4,true,(272181/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,5,true,(113/200)⟩, ⟨28,1,false,(188067/500000)⟩, ⟨28,3,true,(273753/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-82046044079/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-18217360037/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5842941323/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8341836993/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-1432861301/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3335143213/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-115124844191/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((29185918719/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-38373664783/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-23546118491/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-1902513867/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((34402001/390625000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1850629203/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-71876964623/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-30363429683/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-93935765031/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨389, false, (531756003311/1000000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨345, false, (221958762169/500000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨125, false, (171178851207/250000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨18, false, (676079/1000000)⟩, ⟨58, false, (432809/500000)⟩, ⟨48, false, (249/400)⟩, ⟨14, false, (676079/1000000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨35, false, (16358594189/20000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (12945673467/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (4563200551/15625000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (787823879/3906250000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨349, true, (299577322899/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (14696073/40000000)⟩, ⟨249, true, (99402041423/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (139604977951/250000000000)⟩, ⟨245, true, (41960586533/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (57423242757/500000000000)⟩, ⟨35, true, (286155005367/500000000000)⟩, ⟨34, true, (94796825451/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (47802524517/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (335098115547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((335098115547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (222277462701/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((222277462701/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (630288939967/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((630288939967/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (130018378549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((130018378549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (112060223427/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((112060223427/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (531756003311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((531756003311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (8356443/12500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8356443/12500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (425794748849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((425794748849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (778711638391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((778711638391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (221958762169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((221958762169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (513952082589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((513952082589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (80777573049/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((80777573049/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (171178851207/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((171178851207/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (214748307/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((214748307/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (803090833497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((803090833497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (63971482167/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((63971482167/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (11181930417/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((11181930417/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (13797/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((13797/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (5221350477/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((5221350477/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (432809/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((432809/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (676079/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((676079/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (432809/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((432809/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (249/400) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((249/400))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (676079/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((676079/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (80091124139/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((80091124139/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (49350972277/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((49350972277/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (559392497153/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((559392497153/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (16358594189/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((16358594189/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (67019060619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((67019060619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,7,9) true (12945673467/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 false
              [(-1,[8, 13]), (1,[5, 8]), (1,[9, 12]), (-1,[5, 12])] ((-12945673467/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (4563200551/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-4563200551/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (787823879/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-787823879/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (109352685799/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-109352685799/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (553499485651/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-553499485651/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (299577322899/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-299577322899/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (275262670971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-275262670971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (14696073/40000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-14696073/40000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (99402041423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-99402041423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (139604977951/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-139604977951/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (41960586533/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-41960586533/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (57423242757/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-57423242757/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (286155005367/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-286155005367/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (94796825451/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-94796825451/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (47802524517/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-47802524517/250000000000))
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
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [[(1,[234, 457]), (-1,[245, 347]), (-1,[247, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (-1,[78, 589]), (1,[89, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 3 5 7 9
def clause : Clause := [[(-1,[357, 689]), (-1,[579, 368]), (1,[379, 568]), (-1,[359, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C78.terms (by
      have h := p.upper_area.2
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 71, 41], ⟨45, true, (193841/500000)⟩⟩, ⟨.polynomial 1, [38, 36, 34], ⟨158, true, (119511/250000)⟩⟩, ⟨.polynomial 2, [35, 34, 31], ⟨189, true, (57913/200000)⟩⟩, ⟨.polynomial 3, [84, 67, 80, 77, 28], ⟨28, true, (122317/1000000)⟩⟩, ⟨.polynomial 4, [80, 75, 79, 77, 28], ⟨36, true, (138107/1000000)⟩⟩, ⟨.polynomial 5, [78, 75, 77, 76, 29], ⟨68, true, (35307/250000)⟩⟩, ⟨.polynomial 6, [69, 54, 68, 58, 14], ⟨235, true, (298271/1000000)⟩⟩, ⟨.polynomial 7, [70, 54, 0, 57, 16], ⟨237, true, (120937/1000000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (120937/1000000)⟩, ⟨235, true, (298271/1000000)⟩, ⟨68, true, (35307/250000)⟩, ⟨36, true, (138107/1000000)⟩, ⟨28, true, (122317/1000000)⟩, ⟨189, true, (57913/200000)⟩, ⟨158, true, (119511/250000)⟩, ⟨45, true, (193841/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 54, 69, 56, 25], ⟨138, true, (37491/200000)⟩⟩, ⟨.polynomial 9, [60, 56, 59, 57, 18], ⟨137, true, (231291/1000000)⟩⟩, ⟨.polynomial 10, [70, 60, 68, 62, 28], ⟨457, true, (27371/250000)⟩⟩, ⟨.polynomial 11, [70, 61, 69, 62, 29], ⟨147, true, (197519/1000000)⟩⟩, ⟨.polynomial 12, [70, 61, 69, 62, 30], ⟨479, true, (124179/1000000)⟩⟩, ⟨.polynomial 13, [73, 49, 69, 52, 17], ⟨259, true, (72937/500000)⟩⟩, ⟨.polynomial 14, [66, 50, 62, 53, 18], ⟨359, true, (6909/40000)⟩⟩, ⟨.polynomial 15, [55, 51, 54, 13, 19], ⟨589, true, (59239/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (59239/500000)⟩, ⟨359, true, (6909/40000)⟩, ⟨259, true, (72937/500000)⟩, ⟨479, true, (124179/1000000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨457, true, (27371/250000)⟩, ⟨137, true, (231291/1000000)⟩, ⟨138, true, (37491/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 61, 71, 67, 32], ⟨146, true, (184461/1000000)⟩⟩, ⟨.polynomial 17, [73, 62, 72, 65, 33], ⟨156, true, (76591/500000)⟩⟩, ⟨.polynomial 18, [77, 54, 72, 60, 30], ⟨149, true, (164961/1000000)⟩⟩, ⟨.polynomial 19, [15, 65, 89, 80, 30], ⟨38, true, (30537/250000)⟩⟩, ⟨.polynomial 20, [88, 49, 84, 53, 20], ⟨78, true, (67509/500000)⟩⟩, ⟨.polynomial 21, [88, 5, 85, 57, 21], ⟨59, true, (112743/1000000)⟩⟩, ⟨.polynomial 22, [84, 95, 67, 102, 77, 98, 45], ⟨236, true, (116841/1000000)⟩⟩, ⟨.polynomial 23, [71, 17, 5, 3, 68, 93, 43], ⟨356, true, (119381/500000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (119381/500000)⟩, ⟨236, true, (116841/1000000)⟩, ⟨59, true, (112743/1000000)⟩, ⟨78, true, (67509/500000)⟩, ⟨38, true, (30537/250000)⟩, ⟨149, true, (164961/1000000)⟩, ⟨156, true, (76591/500000)⟩, ⟨146, true, (184461/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 88, 58, 4, 9, 3, 45], ⟨379, true, (57313/500000)⟩⟩, ⟨.polynomial 25, [73, 78, 61, 2, 10, 80, 31], ⟨256, true, (58641/500000)⟩⟩, ⟨.polynomial 26, [59, 11, 55, 74, 23, 73, 33], ⟨179, true, (221863/1000000)⟩⟩, ⟨.polynomial 27, [58, 12, 56, 3, 57, 74, 34], ⟨679, true, (37703/250000)⟩⟩, ⟨.polynomial 28, [27, 73, 99, 79, 101, 76, 54], ⟨456, true, (123999/500000)⟩⟩, ⟨.polynomial 29, [26, 24, 93, 74, 96, 73, 49], ⟨369, true, (167409/1000000)⟩⟩, ⟨.polynomial 30, [111, 19, 105, 88, 109, 80, 47], ⟨47, true, (64763/500000)⟩⟩, ⟨.polynomial 31, [77, 100, 101, 76, 11, 13, 58], ⟨168, true, (133507/1000000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (133507/1000000)⟩, ⟨47, true, (64763/500000)⟩, ⟨369, true, (167409/1000000)⟩, ⟨456, true, (123999/500000)⟩, ⟨679, true, (37703/250000)⟩, ⟨179, true, (221863/1000000)⟩, ⟨256, true, (58641/500000)⟩, ⟨379, true, (57313/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [95, 65, 91, 75, 94, 70, 40], ⟨278, true, (133331/1000000)⟩⟩, ⟨.polynomial 33, [111, 104, 7], ⟨25, true, (151641/500000)⟩⟩, ⟨.polynomial 34, [107, 105, 5], ⟨45, true, (216999/500000)⟩⟩, ⟨.polynomial 35, [108, 104, 18], ⟨14, true, (370461/1000000)⟩⟩, ⟨.polynomial 36, [5, 15, 74], ⟨48, true, (44693/125000)⟩⟩, ⟨.polynomial 37, [106, 31, 5], ⟨18, true, (73547/200000)⟩⟩, ⟨.polynomial 38, [104, 103, 10], ⟨79, true, (84203/250000)⟩⟩, ⟨.polynomial 39, [31, 97, 89], ⟨234, true, (306937/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (306937/1000000)⟩, ⟨79, true, (84203/250000)⟩, ⟨18, true, (73547/200000)⟩, ⟨48, true, (44693/125000)⟩, ⟨14, true, (370461/1000000)⟩, ⟨45, true, (216999/500000)⟩, ⟨25, true, (151641/500000)⟩, ⟨278, true, (133331/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨234, true, (306937/1000000)⟩, ⟨79, true, (84203/250000)⟩, ⟨18, true, (73547/200000)⟩, ⟨48, true, (44693/125000)⟩, ⟨14, true, (370461/1000000)⟩, ⟨45, true, (216999/500000)⟩, ⟨25, true, (151641/500000)⟩, ⟨278, true, (133331/1000000)⟩, ⟨168, true, (133507/1000000)⟩, ⟨47, true, (64763/500000)⟩, ⟨369, true, (167409/1000000)⟩, ⟨179, true, (221863/1000000)⟩, ⟨379, true, (57313/500000)⟩, ⟨59, true, (112743/1000000)⟩, ⟨78, true, (67509/500000)⟩, ⟨38, true, (30537/250000)⟩, ⟨149, true, (164961/1000000)⟩, ⟨156, true, (76591/500000)⟩, ⟨589, true, (59239/500000)⟩, ⟨359, true, (6909/40000)⟩, ⟨259, true, (72937/500000)⟩, ⟨479, true, (124179/1000000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨457, true, (27371/250000)⟩, ⟨137, true, (231291/1000000)⟩, ⟨138, true, (37491/200000)⟩, ⟨235, true, (298271/1000000)⟩, ⟨36, true, (138107/1000000)⟩, ⟨158, true, (119511/250000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨389, false, (531756003311/1000000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨48, false, (249/400)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (14696073/40000000)⟩, ⟨249, true, (99402041423/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (139604977951/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 68, 69, 73, 76, 78, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 104, 107, 109, 110, 111, 113, 118, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [65, 63, 23], ⟨345, true, (73871/250000)⟩⟩, ⟨.polynomial 41, [66, 13, 22], ⟨349, true, (66361/200000)⟩⟩, ⟨.polynomial 42, [62, 14, 55], ⟨389, true, (150313/500000)⟩⟩, ⟨.polynomial 43, [25, 59, 57], ⟨148, true, (383519/1000000)⟩⟩, ⟨.polynomial 44, [58, 15, 57], ⟨189, true, (407863/1000000)⟩⟩, ⟨.polynomial 45, [9, 54], ⟨15, true, (2163/15625)⟩⟩, ⟨.polynomial 46, [2, 35], ⟨489, true, (16533/125000)⟩⟩, ⟨.polynomial 47, [7], ⟨123, true, (306937/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (306937/1000000)⟩, ⟨489, true, (16533/125000)⟩, ⟨15, true, (2163/15625)⟩, ⟨189, true, (407863/1000000)⟩, ⟨148, true, (383519/1000000)⟩, ⟨389, true, (150313/500000)⟩, ⟨349, true, (66361/200000)⟩, ⟨345, true, (73871/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [59, 69, 85, 35, 13, 7, 67], ⟨456, true, (133631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [60, 70, 86, 36, 87, 71, 37], ⟨568, true, (79427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 71, 87, 37, 24, 70, 64], ⟨678, true, (19997/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [62, 72, 88, 38, 86, 8, 6], ⟨689, true, (157/400)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 3, 91, 92, 15, 90], ⟨68, true, (38157/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [62, 4, 92, 93, 95, 13, 39], ⟨236, true, (76923/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [63, 5, 93, 94, 61, 72], ⟨568, false, (150209/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [64, 6, 94, 95, 61, 8, 33], ⟨689, false, (28897/50000)⟩⟩]
def state6 : List Endpoint := [⟨689, false, (28897/50000)⟩, ⟨568, false, (150209/250000)⟩, ⟨236, true, (76923/500000)⟩, ⟨68, true, (38157/250000)⟩, ⟨689, true, (157/400)⟩, ⟨678, true, (19997/200000)⟩, ⟨568, true, (79427/200000)⟩, ⟨456, true, (133631/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [64, 72, 30, 25, 98, 16, 90], ⟨237, true, (69701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [64, 7, 4, 96, 30, 92], ⟨69, true, (2361/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 8, 5, 97, 94, 73, 13], ⟨169, true, (31707/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 72, 20, 33, 24, 77, 76], ⟨457, true, (32409/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [66, 73, 21, 34, 98, 38], ⟨578, true, (93041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [66, 86, 93, 4, 92, 19], ⟨479, true, (129919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [67, 87, 94, 5, 92, 86, 81], ⟨157, true, (152411/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [68, 88, 95, 6, 43, 42, 80], ⟨579, true, (116617/1000000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (116617/1000000)⟩, ⟨157, true, (152411/500000)⟩, ⟨479, true, (129919/1000000)⟩, ⟨578, true, (93041/1000000)⟩, ⟨457, true, (32409/250000)⟩, ⟨169, true, (31707/250000)⟩, ⟨69, true, (2361/25000)⟩, ⟨237, true, (69701/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 85, 93, 10, 44, 43, 79], ⟨569, true, (7191/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 81, 32, 97, 31, 30, 103], ⟨57, true, (403427/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 82, 33, 98, 107, 106, 13], ⟨67, true, (103329/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [67, 83, 34, 99, 95, 43, 22], ⟨179, true, (28349/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 9, 95, 97, 28, 94, 26], ⟨346, true, (177757/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 10, 96, 98, 103, 54, 26], ⟨368, true, (147661/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [68, 11, 97, 99, 102, 52, 8], ⟨467, true, (118593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [67, 10, 91, 94, 41, 6, 19], ⟨679, true, (187093/1000000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (187093/1000000)⟩, ⟨467, true, (118593/1000000)⟩, ⟨368, true, (147661/1000000)⟩, ⟨346, true, (177757/500000)⟩, ⟨179, true, (28349/125000)⟩, ⟨67, true, (103329/1000000)⟩, ⟨57, true, (403427/1000000)⟩, ⟨569, true, (7191/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (187093/1000000)⟩, ⟨467, true, (118593/1000000)⟩, ⟨368, true, (147661/1000000)⟩, ⟨346, true, (177757/500000)⟩, ⟨179, true, (28349/125000)⟩, ⟨67, true, (103329/1000000)⟩, ⟨57, true, (403427/1000000)⟩, ⟨569, true, (7191/62500)⟩, ⟨579, true, (116617/1000000)⟩, ⟨157, true, (152411/500000)⟩, ⟨578, true, (93041/1000000)⟩, ⟨457, true, (32409/250000)⟩, ⟨169, true, (31707/250000)⟩, ⟨69, true, (2361/25000)⟩, ⟨689, false, (28897/50000)⟩, ⟨568, false, (150209/250000)⟩, ⟨236, true, (76923/500000)⟩, ⟨68, true, (38157/250000)⟩, ⟨689, true, (157/400)⟩, ⟨678, true, (19997/200000)⟩, ⟨456, true, (133631/500000)⟩, ⟨123, true, (306937/1000000)⟩, ⟨15, true, (2163/15625)⟩, ⟨389, true, (150313/500000)⟩, ⟨234, true, (306937/1000000)⟩, ⟨18, true, (73547/200000)⟩, ⟨25, true, (151641/500000)⟩, ⟨168, true, (133507/1000000)⟩, ⟨47, true, (64763/500000)⟩, ⟨59, true, (112743/1000000)⟩, ⟨38, true, (30537/250000)⟩, ⟨156, true, (76591/500000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨137, true, (231291/1000000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨389, false, (531756003311/1000000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (99402041423/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (139604977951/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 32, 34, 38, 40, 41, 45, 47, 49, 54, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 58, 60, 32, 24, 21, 75], ⟨237, true, (156133/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [37, 59, 61, 33, 4, 66, 3], ⟨367, true, (148863/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [36, 59, 6, 60, 27, 78], ⟨78, true, (36833/250000)⟩⟩, ⟨.polynomial 48, [8, 22], ⟨58, true, (177541/250000)⟩⟩, ⟨.polynomial 49, [9, 23], ⟨89, true, (177541/250000)⟩⟩, ⟨.polynomial 50, [86, 18, 75], ⟨29, true, (7011/25000)⟩⟩, ⟨.polynomial 0, [86, 85, 26], ⟨45, true, (226631/500000)⟩⟩, ⟨.polynomial 51, [35, 4, 67], ⟨48, true, (184929/500000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (184929/500000)⟩, ⟨45, true, (226631/500000)⟩, ⟨29, true, (7011/25000)⟩, ⟨89, true, (177541/250000)⟩, ⟨58, true, (177541/250000)⟩, ⟨78, true, (36833/250000)⟩, ⟨367, true, (148863/1000000)⟩, ⟨237, true, (156133/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [86, 25, 35], ⟨18, true, (75827/200000)⟩⟩, ⟨.polynomial 53, [14, 22, 9], ⟨79, true, (192431/500000)⟩⟩, ⟨.polynomial 54, [9, 83, 78], ⟨234, true, (342133/1000000)⟩⟩, ⟨.polynomial 55, [27, 82, 76], ⟨123, true, (169923/500000)⟩⟩, ⟨.polynomial 56, [83, 82, 24], ⟨129, true, (78207/250000)⟩⟩, ⟨.polynomial 57, [81, 79, 24], ⟨345, true, (78909/250000)⟩⟩, ⟨.polynomial 58, [82, 12, 15], ⟨346, true, (45057/125000)⟩⟩, ⟨.polynomial 59, [81, 79, 25], ⟨358, true, (279041/1000000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (279041/1000000)⟩, ⟨346, true, (45057/125000)⟩, ⟨345, true, (78909/250000)⟩, ⟨129, true, (78207/250000)⟩, ⟨123, true, (169923/500000)⟩, ⟨234, true, (342133/1000000)⟩, ⟨79, true, (192431/500000)⟩, ⟨18, true, (75827/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [17, 76, 35], ⟨468, true, (155789/500000)⟩⟩, ⟨.polynomial 1, [26, 27, 75], ⟨158, true, (490863/1000000)⟩⟩, ⟨.polynomial 2, [76, 22, 75], ⟨189, true, (51599/125000)⟩⟩, ⟨.polynomial 3, [101, 14, 13, 49, 73], ⟨28, true, (7939/62500)⟩⟩, ⟨.polynomial 5, [100, 16, 12, 99, 73], ⟨68, true, (78381/500000)⟩⟩, ⟨.polynomial 61, [100, 16, 50, 0, 73], ⟨69, true, (19343/200000)⟩⟩, ⟨.polynomial 6, [11, 89, 10, 8, 64], ⟨235, true, (190467/500000)⟩⟩, ⟨.polynomial 62, [9, 88, 8, 90, 65], ⟨356, true, (293903/1000000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (293903/1000000)⟩, ⟨235, true, (190467/500000)⟩, ⟨69, true, (19343/200000)⟩, ⟨68, true, (78381/500000)⟩, ⟨28, true, (7939/62500)⟩, ⟨189, true, (51599/125000)⟩, ⟨158, true, (490863/1000000)⟩, ⟨468, true, (155789/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [17, 83, 46, 85, 62], ⟨59, true, (122763/1000000)⟩⟩, ⟨.polynomial 14, [11, 84, 92, 86, 63], ⟨359, true, (90163/500000)⟩⟩, ⟨.polynomial 15, [88, 85, 87, 8, 64], ⟨589, true, (60569/500000)⟩⟩, ⟨.polynomial 19, [7, 11, 23, 102, 71], ⟨38, true, (125641/1000000)⟩⟩, ⟨.polynomial 64, [24, 85, 25, 1, 79], ⟨578, true, (24229/250000)⟩⟩, ⟨.polynomial 20, [20, 86, 24, 87, 63], ⟨78, true, (37789/250000)⟩⟩, ⟨.polynomial 65, [102, 89, 17, 91, 65], ⟨259, true, (148621/1000000)⟩⟩, ⟨.polynomial 66, [20, 110, 17, 112, 8, 111, 78], ⟨36, true, (151003/1000000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (151003/1000000)⟩, ⟨259, true, (148621/1000000)⟩, ⟨78, true, (37789/250000)⟩, ⟨578, true, (24229/250000)⟩, ⟨38, true, (125641/1000000)⟩, ⟨589, true, (60569/500000)⟩, ⟨359, true, (90163/500000)⟩, ⟨59, true, (122763/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [98, 27, 40, 4, 6, 2, 84], ⟨379, true, (124713/1000000)⟩⟩, ⟨.polynomial 25, [100, 103, 92, 49, 7, 104, 73], ⟨256, true, (123487/1000000)⟩⟩, ⟨.polynomial 26, [92, 8, 91, 101, 15, 100, 75], ⟨179, true, (125219/500000)⟩⟩, ⟨.polynomial 27, [54, 9, 92, 11, 53, 101, 76], ⟨679, true, (24033/125000)⟩⟩, ⟨.polynomial 67, [115, 69, 41, 103, 42, 101, 91], ⟨567, true, (207763/1000000)⟩⟩, ⟨.polynomial 68, [63, 97, 33, 110, 17, 48, 81], ⟨47, true, (17133/125000)⟩⟩, ⟨.polynomial 69, [10, 50, 61, 116, 33, 103, 92], ⟨168, true, (13923/100000)⟩⟩, ⟨.polynomial 70, [32, 57, 101, 17, 31, 46, 91], ⟨469, true, (10603/40000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (10603/40000)⟩, ⟨168, true, (13923/100000)⟩, ⟨47, true, (17133/125000)⟩, ⟨567, true, (207763/1000000)⟩, ⟨679, true, (24033/125000)⟩, ⟨179, true, (125219/500000)⟩, ⟨256, true, (123487/1000000)⟩, ⟨379, true, (124713/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨469, true, (10603/40000)⟩, ⟨168, true, (13923/100000)⟩, ⟨47, true, (17133/125000)⟩, ⟨567, true, (207763/1000000)⟩, ⟨679, true, (24033/125000)⟩, ⟨179, true, (125219/500000)⟩, ⟨256, true, (123487/1000000)⟩, ⟨379, true, (124713/1000000)⟩, ⟨36, true, (151003/1000000)⟩, ⟨259, true, (148621/1000000)⟩, ⟨78, true, (37789/250000)⟩, ⟨578, true, (24229/250000)⟩, ⟨38, true, (125641/1000000)⟩, ⟨589, true, (60569/500000)⟩, ⟨359, true, (90163/500000)⟩, ⟨59, true, (122763/1000000)⟩, ⟨235, true, (190467/500000)⟩, ⟨69, true, (19343/200000)⟩, ⟨68, true, (78381/500000)⟩, ⟨468, true, (155789/500000)⟩, ⟨345, true, (78909/250000)⟩, ⟨129, true, (78207/250000)⟩, ⟨123, true, (169923/500000)⟩, ⟨234, true, (342133/1000000)⟩, ⟨79, true, (192431/500000)⟩, ⟨48, true, (184929/500000)⟩, ⟨45, true, (226631/500000)⟩, ⟨89, true, (177541/250000)⟩, ⟨58, true, (177541/250000)⟩, ⟨237, true, (156133/1000000)⟩, ⟨67, true, (103329/1000000)⟩, ⟨579, true, (116617/1000000)⟩, ⟨157, true, (152411/500000)⟩, ⟨169, true, (31707/250000)⟩, ⟨689, false, (28897/50000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨156, true, (76591/500000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨389, false, (531756003311/1000000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (139604977951/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 26, 27, 28, 29, 30, 32, 33, 35, 36, 39, 45, 48, 49, 52, 54, 55, 62, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [23, 33, 74, 75, 22, 0, 51], ⟨369, true, (57489/250000)⟩⟩, ⟨.polynomial 32, [24, 64, 79, 70, 23, 66, 48], ⟨278, true, (74069/500000)⟩⟩, ⟨.polynomial 72, [28, 64, 69, 26, 27, 33, 59], ⟨479, true, (139873/1000000)⟩⟩, ⟨.polynomial 33, [87, 85, 9], ⟨25, true, (309487/1000000)⟩⟩, ⟨.polynomial 36, [6, 14, 69], ⟨48, true, (19061/50000)⟩⟩, ⟨.polynomial 73, [87, 35, 8], ⟨57, true, (101023/250000)⟩⟩, ⟨.polynomial 37, [87, 24, 7], ⟨18, true, (6078/15625)⟩⟩, ⟨.polynomial 38, [37, 24, 11], ⟨79, true, (98077/250000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (98077/250000)⟩, ⟨18, true, (6078/15625)⟩, ⟨57, true, (101023/250000)⟩, ⟨48, true, (19061/50000)⟩, ⟨25, true, (309487/1000000)⟩, ⟨479, true, (139873/1000000)⟩, ⟨278, true, (74069/500000)⟩, ⟨369, true, (57489/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [14, 84, 45], ⟨125, true, (369669/1000000)⟩⟩, ⟨.polynomial 75, [80, 78, 20], ⟨358, true, (70729/250000)⟩⟩, ⟨.polynomial 42, [79, 17, 72], ⟨389, true, (310713/1000000)⟩⟩, ⟨.polynomial 76, [43, 22, 74], ⟨158, true, (247369/500000)⟩⟩, ⟨.polynomial 44, [75, 17, 74], ⟨189, true, (218219/500000)⟩⟩, ⟨.polynomial 77, [32, 47], ⟨489, true, (135553/1000000)⟩⟩, ⟨.polynomial 47, [37], ⟨123, true, (342133/1000000)⟩⟩, ⟨.polynomial 78, [35], ⟨135, false, (171091/250000)⟩⟩]
def state15 : List Endpoint := [⟨135, false, (171091/250000)⟩, ⟨123, true, (342133/1000000)⟩, ⟨489, true, (135553/1000000)⟩, ⟨189, true, (218219/500000)⟩, ⟨158, true, (247369/500000)⟩, ⟨389, true, (310713/1000000)⟩, ⟨358, true, (70729/250000)⟩, ⟨125, true, (369669/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 22, 98, 100, 96, 37, 80], ⟨169, true, (13113/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 87, 98, 25, 43, 37, 85], ⟨456, true, (54763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 88, 99, 26, 46, 8, 6], ⟨568, true, (205563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 89, 100, 27, 29, 88, 82], ⟨678, true, (25667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 90, 101, 28, 47, 9, 7], ⟨689, true, (20553/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 3, 103, 104, 16, 49], ⟨68, true, (158411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [80, 4, 104, 105, 107, 45, 38], ⟨236, true, (170953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [81, 5, 105, 106, 79, 9, 36], ⟨689, false, (577077/1000000)⟩⟩]
def state16 : List Endpoint := [⟨689, false, (577077/1000000)⟩, ⟨236, true, (170953/1000000)⟩, ⟨68, true, (158411/1000000)⟩, ⟨689, true, (20553/50000)⟩, ⟨678, true, (25667/250000)⟩, ⟨568, true, (205563/500000)⟩, ⟨456, true, (54763/200000)⟩, ⟨169, true, (13113/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [81, 5, 2, 106, 39, 51], ⟨69, true, (24691/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 36, 35, 19, 105, 89, 12], ⟨179, true, (10133/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [82, 88, 18, 36, 54, 39], ⟨578, true, (97451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [82, 100, 104, 56, 18, 99, 95], ⟨157, true, (152613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [83, 101, 105, 57, 37, 42, 94], ⟨579, true, (5923/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [82, 99, 105, 6, 20, 101], ⟨156, true, (153559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [83, 100, 106, 7, 39, 44, 94], ⟨569, true, (116777/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [81, 96, 29, 108, 27, 57, 59], ⟨57, true, (209283/500000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (209283/500000)⟩, ⟨569, true, (116777/1000000)⟩, ⟨156, true, (153559/1000000)⟩, ⟨579, true, (5923/50000)⟩, ⟨157, true, (152613/500000)⟩, ⟨578, true, (97451/1000000)⟩, ⟨179, true, (10133/40000)⟩, ⟨69, true, (24691/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨57, true, (209283/500000)⟩, ⟨569, true, (116777/1000000)⟩, ⟨156, true, (153559/1000000)⟩, ⟨579, true, (5923/50000)⟩, ⟨157, true, (152613/500000)⟩, ⟨578, true, (97451/1000000)⟩, ⟨179, true, (10133/40000)⟩, ⟨69, true, (24691/250000)⟩, ⟨689, false, (577077/1000000)⟩, ⟨236, true, (170953/1000000)⟩, ⟨68, true, (158411/1000000)⟩, ⟨689, true, (20553/50000)⟩, ⟨678, true, (25667/250000)⟩, ⟨568, true, (205563/500000)⟩, ⟨456, true, (54763/200000)⟩, ⟨169, true, (13113/100000)⟩, ⟨135, false, (171091/250000)⟩, ⟨123, true, (342133/1000000)⟩, ⟨389, true, (310713/1000000)⟩, ⟨18, true, (6078/15625)⟩, ⟨25, true, (309487/1000000)⟩, ⟨479, true, (139873/1000000)⟩, ⟨278, true, (74069/500000)⟩, ⟨369, true, (57489/250000)⟩, ⟨168, true, (13923/100000)⟩, ⟨47, true, (17133/125000)⟩, ⟨256, true, (123487/1000000)⟩, ⟨379, true, (124713/1000000)⟩, ⟨38, true, (125641/1000000)⟩, ⟨359, true, (90163/500000)⟩, ⟨59, true, (122763/1000000)⟩, ⟨345, true, (78909/250000)⟩, ⟨234, true, (342133/1000000)⟩, ⟨89, true, (177541/250000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨389, false, (531756003311/1000000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 25, 28, 29, 30, 31, 33, 34, 38, 39, 44, 46, 47, 52, 55, 59, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [48, 63, 22, 75, 81, 80, 10], ⟨67, true, (10433/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [49, 64, 23, 76, 27, 15, 14], ⟨567, true, (214793/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [48, 17, 75, 76, 77, 38, 23], ⟨467, true, (60197/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [47, 8, 70, 72, 26, 4, 14], ⟨679, true, (41391/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,5, false⟩, [46, 64, 31, 71, 35, 69, 68], ⟨457, true, (131937/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 66, 68, 41, 37, 22, 81], ⟨237, true, (166519/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [43, 66, 12, 67, 25, 39], ⟨78, true, (38131/250000)⟩⟩, ⟨.polynomial 48, [6, 19], ⟨58, true, (89231/125000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (89231/125000)⟩, ⟨78, true, (38131/250000)⟩, ⟨237, true, (166519/1000000)⟩, ⟨457, true, (131937/1000000)⟩, ⟨679, true, (41391/200000)⟩, ⟨467, true, (60197/500000)⟩, ⟨567, true, (214793/1000000)⟩, ⟨67, true, (10433/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [7, 20], ⟨89, true, (89231/125000)⟩⟩, ⟨.polynomial 50, [90, 16, 82], ⟨29, true, (71191/250000)⟩⟩, ⟨.polynomial 0, [90, 89, 24], ⟨45, true, (91963/200000)⟩⟩, ⟨.polynomial 51, [36, 4, 74], ⟨48, true, (95647/250000)⟩⟩, ⟨.polynomial 52, [90, 22, 36], ⟨18, true, (390641/1000000)⟩⟩, ⟨.polynomial 53, [12, 20, 9], ⟨79, true, (410049/1000000)⟩⟩, ⟨.polynomial 54, [8, 89, 85], ⟨234, true, (352519/1000000)⟩⟩, ⟨.polynomial 55, [24, 89, 83], ⟨123, true, (356953/1000000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (356953/1000000)⟩, ⟨234, true, (352519/1000000)⟩, ⟨79, true, (410049/1000000)⟩, ⟨18, true, (390641/1000000)⟩, ⟨48, true, (95647/250000)⟩, ⟨45, true, (91963/200000)⟩, ⟨29, true, (71191/250000)⟩, ⟨89, true, (89231/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [42, 90, 18], ⟨125, true, (185023/500000)⟩⟩, ⟨.polynomial 56, [91, 90, 32], ⟨129, true, (31713/100000)⟩⟩, ⟨.polynomial 57, [89, 87, 13], ⟨345, true, (317937/1000000)⟩⟩, ⟨.polynomial 59, [88, 86, 24], ⟨358, true, (283451/1000000)⟩⟩, ⟨.polynomial 60, [17, 83, 32], ⟨468, true, (158031/500000)⟩⟩, ⟨.polynomial 1, [25, 26, 82], ⟨158, true, (495677/1000000)⟩⟩, ⟨.polynomial 2, [83, 28, 82], ⟨189, true, (17573/40000)⟩⟩, ⟨.polynomial 3, [105, 14, 13, 51, 80], ⟨28, true, (64693/500000)⟩⟩]
def state20 : List Endpoint := [⟨28, true, (64693/500000)⟩, ⟨189, true, (17573/40000)⟩, ⟨158, true, (495677/1000000)⟩, ⟨468, true, (158031/500000)⟩, ⟨358, true, (283451/1000000)⟩, ⟨345, true, (317937/1000000)⟩, ⟨129, true, (31713/100000)⟩, ⟨125, true, (185023/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [104, 16, 12, 103, 80], ⟨68, true, (19893/125000)⟩⟩, ⟨.polynomial 61, [104, 16, 55, 0, 80], ⟨69, true, (1551/15625)⟩⟩, ⟨.polynomial 6, [11, 96, 10, 7, 71], ⟨235, true, (79261/200000)⟩⟩, ⟨.polynomial 63, [16, 89, 62, 91, 68], ⟨59, true, (62061/500000)⟩⟩, ⟨.polynomial 80, [1, 90, 11, 57, 44], ⟨259, true, (151359/1000000)⟩⟩, ⟨.polynomial 14, [10, 91, 99, 93, 70], ⟨359, true, (180803/1000000)⟩⟩, ⟨.polynomial 15, [95, 92, 94, 8, 71], ⟨589, true, (122137/1000000)⟩⟩, ⟨.polynomial 17, [14, 99, 105, 101, 82], ⟨156, true, (76811/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (76811/500000)⟩, ⟨589, true, (122137/1000000)⟩, ⟨359, true, (180803/1000000)⟩, ⟨259, true, (151359/1000000)⟩, ⟨59, true, (62061/500000)⟩, ⟨235, true, (79261/200000)⟩, ⟨69, true, (1551/15625)⟩, ⟨68, true, (19893/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [8, 12, 24, 108, 79], ⟨38, true, (127587/1000000)⟩⟩, ⟨.polynomial 64, [25, 93, 26, 2, 87], ⟨578, true, (19643/200000)⟩⟩, ⟨.polynomial 20, [21, 94, 25, 95, 71], ⟨78, true, (9579/62500)⟩⟩, ⟨.polynomial 66, [20, 114, 16, 116, 8, 115, 85], ⟨36, true, (77541/500000)⟩⟩, ⟨.polynomial 24, [105, 27, 39, 3, 6, 1, 91], ⟨379, true, (63083/500000)⟩⟩, ⟨.polynomial 25, [107, 110, 99, 46, 7, 111, 80], ⟨256, true, (125933/1000000)⟩⟩, ⟨.polynomial 26, [99, 8, 98, 108, 15, 107, 82], ⟨179, true, (256337/1000000)⟩⟩, ⟨.polynomial 68, [59, 102, 31, 114, 15, 34, 86], ⟨47, true, (2779/20000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (2779/20000)⟩, ⟨179, true, (256337/1000000)⟩, ⟨256, true, (125933/1000000)⟩, ⟨379, true, (63083/500000)⟩, ⟨36, true, (77541/500000)⟩, ⟨78, true, (9579/62500)⟩, ⟨578, true, (19643/200000)⟩, ⟨38, true, (127587/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨47, true, (2779/20000)⟩, ⟨179, true, (256337/1000000)⟩, ⟨256, true, (125933/1000000)⟩, ⟨379, true, (63083/500000)⟩, ⟨36, true, (77541/500000)⟩, ⟨78, true, (9579/62500)⟩, ⟨578, true, (19643/200000)⟩, ⟨38, true, (127587/1000000)⟩, ⟨156, true, (76811/500000)⟩, ⟨589, true, (122137/1000000)⟩, ⟨359, true, (180803/1000000)⟩, ⟨259, true, (151359/1000000)⟩, ⟨59, true, (62061/500000)⟩, ⟨235, true, (79261/200000)⟩, ⟨69, true, (1551/15625)⟩, ⟨68, true, (19893/125000)⟩, ⟨468, true, (158031/500000)⟩, ⟨345, true, (317937/1000000)⟩, ⟨129, true, (31713/100000)⟩, ⟨125, true, (185023/500000)⟩, ⟨123, true, (356953/1000000)⟩, ⟨234, true, (352519/1000000)⟩, ⟨79, true, (410049/1000000)⟩, ⟨48, true, (95647/250000)⟩, ⟨45, true, (91963/200000)⟩, ⟨89, true, (89231/125000)⟩, ⟨58, true, (89231/125000)⟩, ⟨237, true, (166519/1000000)⟩, ⟨679, true, (41391/200000)⟩, ⟨567, true, (214793/1000000)⟩, ⟨67, true, (10433/100000)⟩, ⟨57, true, (209283/500000)⟩, ⟨569, true, (116777/1000000)⟩, ⟨579, true, (5923/50000)⟩, ⟨689, false, (577077/1000000)⟩, ⟨689, true, (20553/50000)⟩, ⟨678, true, (25667/250000)⟩, ⟨169, true, (13113/100000)⟩, ⟨135, false, (171091/250000)⟩, ⟨389, true, (310713/1000000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 36, 38, 39, 40, 41, 43, 48, 51, 52, 55, 56, 58, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [7, 37, 39, 83, 25, 73, 62], ⟨168, true, (141859/1000000)⟩⟩, ⟨.polynomial 70, [25, 36, 71, 15, 24, 33, 61], ⟨469, true, (35079/125000)⟩⟩, ⟨.polynomial 71, [23, 39, 79, 80, 22, 0, 56], ⟨369, true, (49209/200000)⟩⟩, ⟨.polynomial 81, [16, 69, 22, 75, 23, 9, 41], ⟨278, true, (19421/125000)⟩⟩, ⟨.polynomial 72, [28, 69, 74, 26, 27, 37, 64], ⟨479, true, (145813/1000000)⟩⟩, ⟨.polynomial 33, [91, 89, 7], ⟨25, true, (311933/1000000)⟩⟩, ⟨.polynomial 36, [6, 11, 74], ⟨48, true, (192607/500000)⟩⟩, ⟨.polynomial 37, [90, 22, 6], ⟨18, true, (394003/1000000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (394003/1000000)⟩, ⟨48, true, (192607/500000)⟩, ⟨25, true, (311933/1000000)⟩, ⟨479, true, (145813/1000000)⟩, ⟨278, true, (19421/125000)⟩, ⟨369, true, (49209/200000)⟩, ⟨469, true, (35079/125000)⟩, ⟨168, true, (141859/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [38, 22, 36], ⟨79, true, (410549/1000000)⟩⟩, ⟨.polynomial 74, [11, 88, 17], ⟨125, true, (74511/200000)⟩⟩, ⟨.polynomial 42, [82, 13, 75], ⟨389, true, (156083/500000)⟩⟩, ⟨.polynomial 82, [40, 17, 47], ⟨568, true, (103919/250000)⟩⟩, ⟨.polynomial 44, [78, 13, 77], ⟨189, true, (442337/1000000)⟩⟩, ⟨.polynomial 77, [29, 47], ⟨489, true, (13777/100000)⟩⟩, ⟨.polynomial 78, [31], ⟨135, false, (682063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [79, 17, 99, 101, 97, 33, 82], ⟨169, true, (131877/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (131877/1000000)⟩, ⟨135, false, (682063/1000000)⟩, ⟨489, true, (13777/100000)⟩, ⟨189, true, (442337/1000000)⟩, ⟨568, true, (103919/250000)⟩, ⟨389, true, (156083/500000)⟩, ⟨125, true, (74511/200000)⟩, ⟨79, true, (410549/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [79, 89, 99, 20, 40, 33, 87], ⟨456, true, (275287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 90, 100, 21, 42, 6, 4], ⟨689, true, (207517/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 1, 102, 103, 11, 44], ⟨68, true, (6381/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [80, 2, 103, 104, 106, 40, 32], ⟨236, true, (43673/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [81, 3, 104, 105, 79, 6, 29], ⟨689, false, (57661/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [81, 9, 2, 105, 33, 46], ⟨69, true, (6223/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 28, 27, 53, 104, 89, 9], ⟨179, true, (1637/6250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [82, 88, 14, 28, 47, 93, 92], ⟨457, true, (132409/1000000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (132409/1000000)⟩, ⟨179, true, (1637/6250)⟩, ⟨69, true, (6223/62500)⟩, ⟨689, false, (57661/100000)⟩, ⟨236, true, (43673/250000)⟩, ⟨68, true, (6381/40000)⟩, ⟨689, true, (207517/500000)⟩, ⟨456, true, (275287/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [83, 89, 15, 29, 50, 33], ⟨578, true, (98319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [83, 101, 105, 52, 15, 100, 96], ⟨157, true, (15287/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [84, 102, 106, 53, 37, 36, 95], ⟨579, true, (119033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [83, 100, 106, 7, 17, 102], ⟨156, true, (154039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 101, 107, 8, 39, 38, 95], ⟨569, true, (1833/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [85, 102, 108, 9, 25, 101, 95], ⟨678, true, (51687/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [83, 98, 26, 110, 24, 54, 56], ⟨57, true, (424351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [84, 99, 27, 111, 117, 116, 12], ⟨67, true, (104523/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (104523/1000000)⟩, ⟨57, true, (424351/1000000)⟩, ⟨678, true, (51687/500000)⟩, ⟨569, true, (1833/15625)⟩, ⟨156, true, (154039/1000000)⟩, ⟨579, true, (119033/1000000)⟩, ⟨157, true, (15287/50000)⟩, ⟨578, true, (98319/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (104523/1000000)⟩, ⟨57, true, (424351/1000000)⟩, ⟨678, true, (51687/500000)⟩, ⟨569, true, (1833/15625)⟩, ⟨156, true, (154039/1000000)⟩, ⟨579, true, (119033/1000000)⟩, ⟨157, true, (15287/50000)⟩, ⟨578, true, (98319/1000000)⟩, ⟨457, true, (132409/1000000)⟩, ⟨179, true, (1637/6250)⟩, ⟨69, true, (6223/62500)⟩, ⟨689, false, (57661/100000)⟩, ⟨236, true, (43673/250000)⟩, ⟨68, true, (6381/40000)⟩, ⟨689, true, (207517/500000)⟩, ⟨456, true, (275287/1000000)⟩, ⟨169, true, (131877/1000000)⟩, ⟨135, false, (682063/1000000)⟩, ⟨489, true, (13777/100000)⟩, ⟨568, true, (103919/250000)⟩, ⟨18, true, (394003/1000000)⟩, ⟨25, true, (311933/1000000)⟩, ⟨479, true, (145813/1000000)⟩, ⟨278, true, (19421/125000)⟩, ⟨369, true, (49209/200000)⟩, ⟨168, true, (141859/1000000)⟩, ⟨47, true, (2779/20000)⟩, ⟨256, true, (125933/1000000)⟩, ⟨38, true, (127587/1000000)⟩, ⟨359, true, (180803/1000000)⟩, ⟨59, true, (62061/500000)⟩, ⟨123, true, (356953/1000000)⟩, ⟨234, true, (352519/1000000)⟩, ⟨89, true, (89231/125000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨189, false, (335098115547/500000000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 26, 27, 28, 29, 31, 32, 34, 39, 42, 44, 52, 53, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [47, 62, 23, 74, 27, 15, 19], ⟨567, true, (109673/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [46, 17, 73, 74, 75, 37, 23], ⟨467, true, (121469/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [45, 9, 68, 70, 26, 5, 16], ⟨679, true, (6627/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 63, 65, 39, 35, 34, 78], ⟨237, true, (170239/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [41, 63, 13, 64, 24, 37], ⟨78, true, (153731/1000000)⟩⟩, ⟨.polynomial 48, [5, 7], ⟨58, true, (714747/1000000)⟩⟩, ⟨.polynomial 49, [6, 8], ⟨89, true, (714747/1000000)⟩⟩, ⟨.polynomial 50, [87, 17, 79], ⟨29, true, (4462/15625)⟩⟩]
def state27 : List Endpoint := [⟨29, true, (4462/15625)⟩, ⟨89, true, (714747/1000000)⟩, ⟨58, true, (714747/1000000)⟩, ⟨78, true, (153731/1000000)⟩, ⟨237, true, (170239/1000000)⟩, ⟨679, true, (6627/31250)⟩, ⟨467, true, (121469/1000000)⟩, ⟨567, true, (109673/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [87, 86, 23], ⟨45, true, (461287/1000000)⟩⟩, ⟨.polynomial 51, [35, 4, 71], ⟨48, true, (385681/1000000)⟩⟩, ⟨.polynomial 52, [87, 23, 35], ⟨18, true, (24649/62500)⟩⟩, ⟨.polynomial 53, [11, 21, 8], ⟨79, true, (83231/200000)⟩⟩, ⟨.polynomial 54, [8, 86, 82], ⟨234, true, (356239/1000000)⟩⟩, ⟨.polynomial 55, [25, 86, 80], ⟨123, true, (90173/250000)⟩⟩, ⟨.polynomial 79, [41, 87, 18], ⟨125, true, (93243/250000)⟩⟩, ⟨.polynomial 56, [88, 87, 31], ⟨129, true, (317877/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (317877/1000000)⟩, ⟨125, true, (93243/250000)⟩, ⟨123, true, (90173/250000)⟩, ⟨234, true, (356239/1000000)⟩, ⟨79, true, (83231/200000)⟩, ⟨18, true, (24649/62500)⟩, ⟨48, true, (385681/1000000)⟩, ⟨45, true, (461287/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [86, 84, 24], ⟨345, true, (318409/1000000)⟩⟩, ⟨.polynomial 59, [85, 83, 24], ⟨358, true, (284319/1000000)⟩⟩, ⟨.polynomial 60, [16, 80, 20], ⟨468, true, (317843/1000000)⟩⟩, ⟨.polynomial 1, [25, 26, 79], ⟨158, true, (497059/1000000)⟩⟩, ⟨.polynomial 2, [80, 29, 79], ⟨189, true, (5599/12500)⟩⟩, ⟨.polynomial 3, [102, 14, 13, 49, 77], ⟨28, true, (32581/250000)⟩⟩, ⟨.polynomial 5, [101, 16, 12, 100, 77], ⟨68, true, (39931/250000)⟩⟩, ⟨.polynomial 61, [101, 16, 53, 0, 77], ⟨69, true, (99693/1000000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (99693/1000000)⟩, ⟨68, true, (39931/250000)⟩, ⟨28, true, (32581/250000)⟩, ⟨189, true, (5599/12500)⟩, ⟨158, true, (497059/1000000)⟩, ⟨468, true, (317843/1000000)⟩, ⟨358, true, (284319/1000000)⟩, ⟨345, true, (318409/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [11, 93, 10, 7, 68], ⟨235, true, (200347/500000)⟩⟩, ⟨.polynomial 8, [11, 7, 100, 94, 76], ⟨138, true, (55819/250000)⟩⟩, ⟨.polynomial 63, [17, 87, 61, 89, 67], ⟨59, true, (31107/250000)⟩⟩, ⟨.polynomial 80, [2, 88, 12, 56, 44], ⟨259, true, (153503/1000000)⟩⟩, ⟨.polynomial 14, [11, 89, 97, 91, 69], ⟨359, true, (180901/1000000)⟩⟩, ⟨.polynomial 15, [93, 90, 92, 9, 70], ⟨589, true, (15303/125000)⟩⟩, ⟨.polynomial 17, [15, 97, 103, 99, 80], ⟨156, true, (154109/1000000)⟩⟩, ⟨.polynomial 19, [9, 13, 25, 106, 77], ⟨38, true, (801/6250)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (801/6250)⟩, ⟨156, true, (154109/1000000)⟩, ⟨589, true, (15303/125000)⟩, ⟨359, true, (180901/1000000)⟩, ⟨259, true, (153503/1000000)⟩, ⟨59, true, (31107/250000)⟩, ⟨138, true, (55819/250000)⟩, ⟨235, true, (200347/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [26, 91, 27, 2, 85], ⟨578, true, (24633/250000)⟩⟩, ⟨.polynomial 20, [22, 92, 26, 93, 70], ⟨78, true, (38477/250000)⟩⟩, ⟨.polynomial 83, [97, 13, 52, 95, 72], ⟨589, true, (4901/40000)⟩⟩, ⟨.polynomial 66, [22, 113, 18, 115, 10, 114, 84], ⟨36, true, (15633/100000)⟩⟩, ⟨.polynomial 24, [104, 29, 41, 4, 7, 2, 90], ⟨379, true, (63289/500000)⟩⟩, ⟨.polynomial 25, [106, 109, 98, 49, 8, 110, 79], ⟨256, true, (126467/1000000)⟩⟩, ⟨.polynomial 68, [59, 100, 32, 112, 16, 46, 84], ⟨47, true, (27913/200000)⟩⟩, ⟨.polynomial 70, [30, 53, 103, 15, 29, 42, 93], ⟨469, true, (284151/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (284151/1000000)⟩, ⟨47, true, (27913/200000)⟩, ⟨256, true, (126467/1000000)⟩, ⟨379, true, (63289/500000)⟩, ⟨36, true, (15633/100000)⟩, ⟨589, true, (4901/40000)⟩, ⟨78, true, (38477/250000)⟩, ⟨578, true, (24633/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, true, (284151/1000000)⟩, ⟨47, true, (27913/200000)⟩, ⟨256, true, (126467/1000000)⟩, ⟨379, true, (63289/500000)⟩, ⟨36, true, (15633/100000)⟩, ⟨589, true, (4901/40000)⟩, ⟨78, true, (38477/250000)⟩, ⟨578, true, (24633/250000)⟩, ⟨38, true, (801/6250)⟩, ⟨156, true, (154109/1000000)⟩, ⟨359, true, (180901/1000000)⟩, ⟨259, true, (153503/1000000)⟩, ⟨59, true, (31107/250000)⟩, ⟨138, true, (55819/250000)⟩, ⟨235, true, (200347/500000)⟩, ⟨69, true, (99693/1000000)⟩, ⟨189, true, (5599/12500)⟩, ⟨468, true, (317843/1000000)⟩, ⟨345, true, (318409/1000000)⟩, ⟨129, true, (317877/1000000)⟩, ⟨125, true, (93243/250000)⟩, ⟨123, true, (90173/250000)⟩, ⟨234, true, (356239/1000000)⟩, ⟨79, true, (83231/200000)⟩, ⟨48, true, (385681/1000000)⟩, ⟨45, true, (461287/1000000)⟩, ⟨89, true, (714747/1000000)⟩, ⟨58, true, (714747/1000000)⟩, ⟨237, true, (170239/1000000)⟩, ⟨679, true, (6627/31250)⟩, ⟨567, true, (109673/500000)⟩, ⟨67, true, (104523/1000000)⟩, ⟨57, true, (424351/1000000)⟩, ⟨678, true, (51687/500000)⟩, ⟨579, true, (119033/1000000)⟩, ⟨689, false, (57661/100000)⟩, ⟨169, true, (131877/1000000)⟩, ⟨135, false, (682063/1000000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 21, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 41, 42, 45, 51, 56, 57, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 71, [22, 36, 74, 75, 21, 0, 51], ⟨369, true, (249871/1000000)⟩⟩, ⟨.polynomial 81, [15, 64, 21, 70, 22, 8, 38], ⟨278, true, (39399/250000)⟩⟩, ⟨.polynomial 72, [27, 64, 69, 25, 26, 36, 59], ⟨479, true, (73653/500000)⟩⟩, ⟨.polynomial 33, [86, 84, 5], ⟨25, true, (312467/1000000)⟩⟩, ⟨.polynomial 36, [5, 10, 69], ⟨48, true, (386473/1000000)⟩⟩, ⟨.polynomial 38, [36, 20, 34], ⟨79, true, (10407/25000)⟩⟩, ⟨.polynomial 74, [8, 82, 15], ⟨125, true, (46697/125000)⟩⟩, ⟨.polynomial 42, [76, 10, 69], ⟨389, true, (156289/500000)⟩⟩]
def state32 : List Endpoint := [⟨389, true, (156289/500000)⟩, ⟨125, true, (46697/125000)⟩, ⟨79, true, (10407/25000)⟩, ⟨48, true, (386473/1000000)⟩, ⟨25, true, (312467/1000000)⟩, ⟨479, true, (73653/500000)⟩, ⟨278, true, (39399/250000)⟩, ⟨369, true, (249871/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 82, [38, 15, 41], ⟨568, true, (105313/250000)⟩⟩, ⟨.polynomial 77, [26, 44], ⟨489, true, (34673/250000)⟩⟩, ⟨.polynomial 78, [28], ⟨135, false, (681591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [72, 13, 92, 94, 90, 30, 75], ⟨169, true, (66003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 82, 92, 16, 37, 30, 80], ⟨456, true, (27561/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 83, 93, 17, 39, 5, 29], ⟨689, true, (208631/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [72, 1, 95, 96, 9, 41], ⟨68, true, (79919/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 2, 96, 97, 99, 37, 29], ⟨236, true, (175869/1000000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (175869/1000000)⟩, ⟨68, true, (79919/500000)⟩, ⟨689, true, (208631/500000)⟩, ⟨456, true, (27561/100000)⟩, ⟨169, true, (66003/500000)⟩, ⟨135, false, (681591/1000000)⟩, ⟨489, true, (34673/250000)⟩, ⟨568, true, (105313/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [74, 3, 97, 98, 72, 6, 21], ⟨689, false, (28821/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [74, 8, 2, 98, 29, 43], ⟨69, true, (49883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 25, 24, 50, 97, 82, 34], ⟨179, true, (16687/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [75, 81, 13, 25, 44, 86, 85], ⟨457, true, (132567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [76, 82, 14, 26, 47, 25], ⟨578, true, (3943/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [76, 94, 98, 49, 32, 31, 87], ⟨579, true, (14929/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [75, 92, 98, 6, 15, 94], ⟨156, true, (154209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 93, 99, 7, 34, 33, 87], ⟨569, true, (23537/200000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (23537/200000)⟩, ⟨156, true, (154209/1000000)⟩, ⟨579, true, (14929/125000)⟩, ⟨578, true, (3943/40000)⟩, ⟨457, true, (132567/1000000)⟩, ⟨179, true, (16687/62500)⟩, ⟨69, true, (49883/500000)⟩, ⟨689, false, (28821/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 94, 100, 8, 22, 93, 87], ⟨678, true, (1621/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [75, 90, 23, 102, 21, 50, 52], ⟨57, true, (425837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [76, 91, 24, 103, 109, 108, 11], ⟨67, true, (52289/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [77, 92, 25, 104, 29, 14, 18], ⟨567, true, (221311/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [76, 16, 103, 104, 106, 41, 20], ⟨368, true, (78153/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [77, 17, 104, 105, 106, 69, 26], ⟨467, true, (121739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [76, 9, 99, 101, 29, 6, 16], ⟨679, true, (213719/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [73, 94, 96, 71, 53, 52, 109], ⟨237, true, (171339/1000000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (171339/1000000)⟩, ⟨679, true, (213719/1000000)⟩, ⟨467, true, (121739/1000000)⟩, ⟨368, true, (78153/500000)⟩, ⟨567, true, (221311/1000000)⟩, ⟨67, true, (52289/500000)⟩, ⟨57, true, (425837/1000000)⟩, ⟨678, true, (1621/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (171339/1000000)⟩, ⟨679, true, (213719/1000000)⟩, ⟨467, true, (121739/1000000)⟩, ⟨368, true, (78153/500000)⟩, ⟨567, true, (221311/1000000)⟩, ⟨67, true, (52289/500000)⟩, ⟨57, true, (425837/1000000)⟩, ⟨678, true, (1621/15625)⟩, ⟨569, true, (23537/200000)⟩, ⟨156, true, (154209/1000000)⟩, ⟨579, true, (14929/125000)⟩, ⟨578, true, (3943/40000)⟩, ⟨457, true, (132567/1000000)⟩, ⟨179, true, (16687/62500)⟩, ⟨69, true, (49883/500000)⟩, ⟨689, false, (28821/50000)⟩, ⟨236, true, (175869/1000000)⟩, ⟨68, true, (79919/500000)⟩, ⟨689, true, (208631/500000)⟩, ⟨456, true, (27561/100000)⟩, ⟨169, true, (66003/500000)⟩, ⟨135, false, (681591/1000000)⟩, ⟨489, true, (34673/250000)⟩, ⟨25, true, (312467/1000000)⟩, ⟨47, true, (27913/200000)⟩, ⟨256, true, (126467/1000000)⟩, ⟨589, true, (4901/40000)⟩, ⟨38, true, (801/6250)⟩, ⟨359, true, (180901/1000000)⟩, ⟨59, true, (31107/250000)⟩, ⟨89, true, (714747/1000000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨139, false, (8356443/12500000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨124, false, (803090833497/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨235, false, (13797/20000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (275262670971/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 33, 34, 37, 40, 42, 44, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [15, 55, 1, 7, 17, 30], ⟨78, true, (38607/250000)⟩⟩, ⟨.polynomial 48, [6, 8], ⟨58, true, (178793/250000)⟩⟩, ⟨.polynomial 49, [7, 9], ⟨89, true, (178793/250000)⟩⟩, ⟨.polynomial 50, [79, 17, 71], ⟨29, true, (142883/500000)⟩⟩, ⟨.polynomial 0, [79, 78, 23], ⟨45, true, (46161/100000)⟩⟩, ⟨.polynomial 51, [29, 4, 63], ⟨48, true, (386993/1000000)⟩⟩, ⟨.polynomial 53, [11, 20, 7], ⟨79, true, (418063/1000000)⟩⟩, ⟨.polynomial 54, [7, 77, 73], ⟨234, true, (357339/1000000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (357339/1000000)⟩, ⟨79, true, (418063/1000000)⟩, ⟨48, true, (386993/1000000)⟩, ⟨45, true, (46161/100000)⟩, ⟨29, true, (142883/500000)⟩, ⟨89, true, (178793/250000)⟩, ⟨58, true, (178793/250000)⟩, ⟨78, true, (38607/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [24, 77, 71], ⟨123, true, (361869/1000000)⟩⟩, ⟨.polynomial 79, [34, 78, 18], ⟨125, true, (93419/250000)⟩⟩, ⟨.polynomial 56, [79, 78, 30], ⟨129, true, (159003/500000)⟩⟩, ⟨.polynomial 57, [77, 75, 23], ⟨345, true, (318567/1000000)⟩⟩, ⟨.polynomial 59, [76, 74, 23], ⟨358, true, (11383/40000)⟩⟩, ⟨.polynomial 60, [15, 71, 20], ⟨468, true, (318483/1000000)⟩⟩, ⟨.polynomial 2, [70, 27, 69], ⟨189, true, (7078/15625)⟩⟩, ⟨.polynomial 3, [92, 12, 11, 42, 67], ⟨28, true, (130613/1000000)⟩⟩]
def state37 : List Endpoint := [⟨28, true, (130613/1000000)⟩, ⟨189, true, (7078/15625)⟩, ⟨468, true, (318483/1000000)⟩, ⟨358, true, (11383/40000)⟩, ⟨345, true, (318567/1000000)⟩, ⟨129, true, (159003/500000)⟩, ⟨125, true, (93419/250000)⟩, ⟨123, true, (361869/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 5, [91, 14, 10, 90, 67], ⟨68, true, (19997/125000)⟩⟩, ⟨.polynomial 61, [91, 14, 46, 0, 67], ⟨69, true, (12479/125000)⟩⟩, ⟨.polynomial 6, [10, 83, 9, 6, 58], ⟨235, true, (402031/1000000)⟩⟩, ⟨.polynomial 8, [10, 6, 90, 84, 66], ⟨138, true, (44779/200000)⟩⟩, ⟨.polynomial 63, [15, 77, 52, 79, 57], ⟨59, true, (24899/200000)⟩⟩, ⟨.polynomial 80, [2, 78, 11, 49, 42], ⟨259, true, (9627/62500)⟩⟩, ⟨.polynomial 14, [10, 79, 87, 81, 59], ⟨359, true, (90467/500000)⟩⟩, ⟨.polynomial 17, [13, 86, 92, 88, 69], ⟨156, true, (77113/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (77113/500000)⟩, ⟨359, true, (90467/500000)⟩, ⟨259, true, (9627/62500)⟩, ⟨59, true, (24899/200000)⟩, ⟨138, true, (44779/200000)⟩, ⟨235, true, (402031/1000000)⟩, ⟨69, true, (12479/125000)⟩, ⟨68, true, (19997/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 19, [8, 11, 22, 95, 66], ⟨38, true, (4011/31250)⟩⟩, ⟨.polynomial 64, [23, 80, 24, 51, 74], ⟨578, true, (19739/200000)⟩⟩, ⟨.polynomial 84, [9, 81, 23, 33, 41], ⟨78, true, (154527/1000000)⟩⟩, ⟨.polynomial 83, [86, 12, 49, 84, 61], ⟨589, true, (123779/1000000)⟩⟩, ⟨.polynomial 66, [20, 102, 16, 104, 9, 103, 73], ⟨36, true, (156707/1000000)⟩⟩, ⟨.polynomial 25, [94, 97, 86, 45, 6, 98, 67], ⟨256, true, (31659/250000)⟩⟩, ⟨.polynomial 68, [53, 88, 28, 100, 14, 42, 72], ⟨47, true, (34937/250000)⟩⟩, ⟨.polynomial 85, [95, 49, 41, 34, 8, 38, 62], ⟨379, true, (7931/62500)⟩⟩]
def state39 : List Endpoint := [⟨379, true, (7931/62500)⟩, ⟨47, true, (34937/250000)⟩, ⟨256, true, (31659/250000)⟩, ⟨36, true, (156707/1000000)⟩, ⟨589, true, (123779/1000000)⟩, ⟨78, true, (154527/1000000)⟩, ⟨578, true, (19739/200000)⟩, ⟨38, true, (4011/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 70, [27, 50, 92, 14, 26, 40, 82], ⟨469, true, (285853/1000000)⟩⟩, ⟨.polynomial 71, [25, 53, 100, 101, 24, 0, 77], ⟨369, true, (62823/250000)⟩⟩, ⟨.polynomial 81, [15, 90, 24, 96, 25, 8, 55], ⟨278, true, (989/6250)⟩⟩, ⟨.polynomial 72, [30, 90, 95, 28, 29, 45, 85], ⟨479, true, (2311/15625)⟩⟩, ⟨.polynomial 33, [112, 110, 6], ⟨25, true, (78159/250000)⟩⟩, ⟨.polynomial 36, [6, 10, 95], ⟨48, true, (15491/40000)⟩⟩, ⟨.polynomial 38, [43, 20, 39], ⟨79, true, (418129/1000000)⟩⟩, ⟨.polynomial 74, [9, 108, 15], ⟨125, true, (186931/500000)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (186931/500000)⟩, ⟨79, true, (418129/1000000)⟩, ⟨48, true, (15491/40000)⟩, ⟨25, true, (78159/250000)⟩, ⟨479, true, (2311/15625)⟩, ⟨278, true, (989/6250)⟩, ⟨369, true, (62823/250000)⟩, ⟨469, true, (285853/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨125, true, (186931/500000)⟩, ⟨79, true, (418129/1000000)⟩, ⟨48, true, (15491/40000)⟩, ⟨25, true, (78159/250000)⟩, ⟨479, true, (2311/15625)⟩, ⟨278, true, (989/6250)⟩, ⟨369, true, (62823/250000)⟩, ⟨379, true, (7931/62500)⟩, ⟨47, true, (34937/250000)⟩, ⟨256, true, (31659/250000)⟩, ⟨36, true, (156707/1000000)⟩, ⟨589, true, (123779/1000000)⟩, ⟨78, true, (154527/1000000)⟩, ⟨578, true, (19739/200000)⟩, ⟨38, true, (4011/31250)⟩, ⟨359, true, (90467/500000)⟩, ⟨259, true, (9627/62500)⟩, ⟨59, true, (24899/200000)⟩, ⟨138, true, (44779/200000)⟩, ⟨235, true, (402031/1000000)⟩, ⟨189, true, (7078/15625)⟩, ⟨468, true, (318483/1000000)⟩, ⟨345, true, (318567/1000000)⟩, ⟨129, true, (159003/500000)⟩, ⟨123, true, (361869/1000000)⟩, ⟨234, true, (357339/1000000)⟩, ⟨45, true, (46161/100000)⟩, ⟨89, true, (178793/250000)⟩, ⟨58, true, (178793/250000)⟩, ⟨237, true, (171339/1000000)⟩, ⟨567, true, (221311/1000000)⟩, ⟨57, true, (425837/1000000)⟩, ⟨678, true, (1621/15625)⟩, ⟨689, false, (28821/50000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨358, false, (425794748849/1000000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨129, false, (513952082589/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨234, false, (5221350477/10000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨25, false, (67019060619/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 25, 26, 28, 29, 31, 32, 35, 37, 38, 40, 44, 46, 47, 55, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [62, 7, 55], ⟨389, true, (4889/15625)⟩⟩, ⟨.polynomial 82, [31, 14, 33], ⟨568, true, (339/800)⟩⟩, ⟨.polynomial 77, [23, 35], ⟨489, true, (13903/100000)⟩⟩, ⟨.polynomial 78, [25], ⟨135, false, (681433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 13, 77, 79, 75, 27, 61], ⟨169, true, (132029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 68, 77, 15, 31, 27, 66], ⟨456, true, (27569/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 69, 78, 16, 33, 5, 26], ⟨689, true, (419021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 1, 80, 81, 9, 35], ⟨68, true, (160017/1000000)⟩⟩]
def state41 : List Endpoint := [⟨68, true, (160017/1000000)⟩, ⟨689, true, (419021/1000000)⟩, ⟨456, true, (27569/100000)⟩, ⟨169, true, (132029/1000000)⟩, ⟨135, false, (681433/1000000)⟩, ⟨489, true, (13903/100000)⟩, ⟨568, true, (339/800)⟩, ⟨389, true, (4889/15625)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 2, 81, 82, 84, 33, 27], ⟨236, true, (176223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [60, 3, 82, 83, 58, 6, 20], ⟨689, false, (576189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [60, 8, 2, 83, 27, 37], ⟨69, true, (1997/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 24, 23, 42, 82, 68, 31], ⟨179, true, (16881/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 67, 13, 24, 38, 72, 71], ⟨457, true, (66301/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [62, 68, 14, 25, 41, 24], ⟨578, true, (98933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [62, 80, 83, 43, 30, 29, 73], ⟨579, true, (119533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [62, 78, 83, 6, 15, 80], ⟨156, true, (154257/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (154257/1000000)⟩, ⟨579, true, (119533/1000000)⟩, ⟨578, true, (98933/1000000)⟩, ⟨457, true, (66301/500000)⟩, ⟨179, true, (16881/62500)⟩, ⟨69, true, (1997/20000)⟩, ⟨689, false, (576189/1000000)⟩, ⟨236, true, (176223/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 79, 84, 7, 32, 31, 73], ⟨569, true, (58889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 80, 85, 8, 22, 79, 73], ⟨678, true, (25963/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [63, 76, 23, 87, 93, 92, 10], ⟨67, true, (104609/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [62, 14, 86, 87, 89, 37, 18], ⟨368, true, (6259/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [63, 15, 87, 88, 89, 56, 24], ⟨467, true, (121847/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [62, 7, 83, 85, 27, 4, 14], ⟨679, true, (42919/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [60, 78, 80, 58, 47, 46, 92], ⟨237, true, (6867/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [13, 78, 1, 5, 15, 50], ⟨78, true, (154729/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (154729/1000000)⟩, ⟨237, true, (6867/40000)⟩, ⟨679, true, (42919/200000)⟩, ⟨467, true, (121847/1000000)⟩, ⟨368, true, (6259/40000)⟩, ⟨67, true, (104609/1000000)⟩, ⟨678, true, (25963/250000)⟩, ⟨569, true, (58889/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (154729/1000000)⟩, ⟨237, true, (6867/40000)⟩, ⟨679, true, (42919/200000)⟩, ⟨467, true, (121847/1000000)⟩, ⟨368, true, (6259/40000)⟩, ⟨67, true, (104609/1000000)⟩, ⟨678, true, (25963/250000)⟩, ⟨156, true, (154257/1000000)⟩, ⟨579, true, (119533/1000000)⟩, ⟨457, true, (66301/500000)⟩, ⟨179, true, (16881/62500)⟩, ⟨69, true, (1997/20000)⟩, ⟨689, false, (576189/1000000)⟩, ⟨236, true, (176223/1000000)⟩, ⟨689, true, (419021/1000000)⟩, ⟨456, true, (27569/100000)⟩, ⟨135, false, (681433/1000000)⟩, ⟨489, true, (13903/100000)⟩, ⟨25, true, (78159/250000)⟩, ⟨47, true, (34937/250000)⟩, ⟨256, true, (31659/250000)⟩, ⟨589, true, (123779/1000000)⟩, ⟨38, true, (4011/31250)⟩, ⟨59, true, (24899/200000)⟩, ⟨568, false, (150209/250000)⟩, ⟨15, true, (2163/15625)⟩, ⟨147, true, (197519/1000000)⟩, ⟨149, false, (222277462701/500000000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨145, false, (112060223427/250000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨258, false, (80777573049/100000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨39, false, (49350972277/62500000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 27, 32, 33, 35, 38, 41, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [5, 6], ⟨58, true, (715311/1000000)⟩⟩, ⟨.polynomial 49, [6, 7], ⟨89, true, (715311/1000000)⟩⟩, ⟨.polynomial 50, [62, 13, 55], ⟨29, true, (5717/20000)⟩⟩, ⟨.polynomial 0, [62, 61, 18], ⟨45, true, (46169/100000)⟩⟩, ⟨.polynomial 51, [23, 4, 48], ⟨48, true, (387477/1000000)⟩⟩, ⟨.polynomial 54, [6, 60, 57], ⟨234, true, (14307/40000)⟩⟩, ⟨.polynomial 55, [19, 60, 55], ⟨123, true, (362223/1000000)⟩⟩, ⟨.polynomial 79, [27, 61, 14], ⟨125, true, (373893/1000000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (373893/1000000)⟩, ⟨123, true, (362223/1000000)⟩, ⟨234, true, (14307/40000)⟩, ⟨48, true, (387477/1000000)⟩, ⟨45, true, (46169/100000)⟩, ⟨29, true, (5717/20000)⟩, ⟨89, true, (715311/1000000)⟩, ⟨58, true, (715311/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [60, 58, 17], ⟨345, true, (159301/500000)⟩⟩, ⟨.polynomial 60, [12, 53, 15], ⟨468, true, (318699/1000000)⟩⟩, ⟨.polynomial 2, [52, 20, 51], ⟨189, true, (14253/31250)⟩⟩, ⟨.polynomial 3, [72, 9, 8, 33, 50], ⟨28, true, (130713/1000000)⟩⟩, ⟨.polynomial 5, [71, 11, 7, 70, 50], ⟨68, true, (80033/500000)⟩⟩, ⟨.polynomial 61, [71, 11, 36, 0, 50], ⟨69, true, (3121/31250)⟩⟩, ⟨.polynomial 6, [8, 65, 7, 5, 45], ⟨235, true, (402431/1000000)⟩⟩, ⟨.polynomial 63, [11, 58, 40, 60, 45], ⟨59, true, (124511/1000000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (124511/1000000)⟩, ⟨235, true, (402431/1000000)⟩, ⟨69, true, (3121/31250)⟩, ⟨68, true, (80033/500000)⟩, ⟨28, true, (130713/1000000)⟩, ⟨189, true, (14253/31250)⟩, ⟨468, true, (318699/1000000)⟩, ⟨345, true, (159301/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 14, [7, 59, 67, 61, 46], ⟨359, true, (180941/1000000)⟩⟩, ⟨.polynomial 64, [16, 58, 17, 38, 53], ⟨578, true, (3093/31250)⟩⟩, ⟨.polynomial 84, [5, 59, 16, 24, 30], ⟨78, true, (77381/500000)⟩⟩, ⟨.polynomial 83, [64, 8, 36, 62, 46], ⟨589, true, (124499/1000000)⟩⟩, ⟨.polynomial 66, [14, 78, 11, 80, 5, 79, 54], ⟨36, true, (156819/1000000)⟩⟩, ⟨.polynomial 68, [39, 65, 20, 76, 9, 30, 53], ⟨47, true, (27961/200000)⟩⟩, ⟨.polynomial 85, [72, 36, 30, 26, 5, 28, 46], ⟨379, true, (63631/500000)⟩⟩, ⟨.polynomial 81, [8, 65, 15, 71, 16, 5, 39], ⟨278, true, (79281/500000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (79281/500000)⟩, ⟨379, true, (63631/500000)⟩, ⟨47, true, (27961/200000)⟩, ⟨36, true, (156819/1000000)⟩, ⟨589, true, (124499/1000000)⟩, ⟨78, true, (77381/500000)⟩, ⟨578, true, (3093/31250)⟩, ⟨359, true, (180941/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨278, true, (79281/500000)⟩, ⟨379, true, (63631/500000)⟩, ⟨47, true, (27961/200000)⟩, ⟨36, true, (156819/1000000)⟩, ⟨589, true, (124499/1000000)⟩, ⟨78, true, (77381/500000)⟩, ⟨59, true, (124511/1000000)⟩, ⟨235, true, (402431/1000000)⟩, ⟨69, true, (3121/31250)⟩, ⟨468, true, (318699/1000000)⟩, ⟨345, true, (159301/500000)⟩, ⟨123, true, (362223/1000000)⟩, ⟨234, true, (14307/40000)⟩, ⟨45, true, (46169/100000)⟩, ⟨89, true, (715311/1000000)⟩, ⟨58, true, (715311/1000000)⟩, ⟨679, true, (42919/200000)⟩, ⟨67, true, (104609/1000000)⟩, ⟨179, true, (16881/62500)⟩, ⟨689, false, (576189/1000000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨248, false, (214748307/400000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨123, false, (11181930417/20000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨58, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 17, 18, 20, 22, 23, 26, 29, 34, 36, 50, 52, 53, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [2, 5, 34], ⟨48, true, (387567/1000000)⟩⟩, ⟨.polynomial 38, [18, 9, 17], ⟨79, true, (104769/250000)⟩⟩, ⟨.polynomial 77, [11, 21], ⟨489, true, (34799/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [33, 42, 50, 6, 16, 13, 40], ⟨456, true, (275709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [34, 43, 51, 7, 2, 5, 22], ⟨679, true, (107909/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [34, 1, 53, 54, 4, 20], ⟨68, true, (160079/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [35, 2, 54, 55, 57, 18, 13], ⟨236, true, (176329/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [36, 3, 55, 56, 34, 4, 11], ⟨689, false, (28803/50000)⟩⟩]
def state47 : List Endpoint := [⟨689, false, (28803/50000)⟩, ⟨236, true, (176329/1000000)⟩, ⟨68, true, (160079/1000000)⟩, ⟨679, true, (107909/500000)⟩, ⟨456, true, (275709/1000000)⟩, ⟨489, true, (34799/250000)⟩, ⟨79, true, (104769/250000)⟩, ⟨48, true, (387567/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [35, 39, 6, 13, 21, 44, 43], ⟨457, true, (132611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [35, 48, 53, 2, 9, 47, 41], ⟨678, true, (20781/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [34, 44, 10, 55, 60, 59, 4], ⟨67, true, (104619/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [32, 43, 45, 31, 23, 22, 57], ⟨237, true, (171777/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [4, 43, 7, 2, 6, 26], ⟨78, true, (30973/200000)⟩⟩, ⟨.polynomial 48, [2, 3], ⟨58, true, (357687/500000)⟩⟩, ⟨.polynomial 49, [3, 4], ⟨89, true, (357687/500000)⟩⟩, ⟨.polynomial 0, [64, 63, 11], ⟨45, true, (461709/1000000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (461709/1000000)⟩, ⟨89, true, (357687/500000)⟩, ⟨58, true, (357687/500000)⟩, ⟨78, true, (30973/200000)⟩, ⟨237, true, (171777/1000000)⟩, ⟨67, true, (104619/1000000)⟩, ⟨678, true, (20781/200000)⟩, ⟨457, true, (132611/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [18, 3, 50], ⟨48, true, (38767/100000)⟩⟩, ⟨.polynomial 54, [5, 62, 59], ⟨234, true, (357777/1000000)⟩⟩, ⟨.polynomial 55, [11, 62, 57], ⟨123, true, (362329/1000000)⟩⟩, ⟨.polynomial 57, [61, 59, 10], ⟨345, true, (318611/1000000)⟩⟩, ⟨.polynomial 5, [69, 6, 3, 68, 49], ⟨68, true, (160103/1000000)⟩⟩, ⟨.polynomial 61, [69, 6, 27, 0, 49], ⟨69, true, (99887/1000000)⟩⟩, ⟨.polynomial 6, [4, 63, 3, 2, 45], ⟨235, true, (402551/1000000)⟩⟩, ⟨.polynomial 84, [2, 54, 8, 13, 15], ⟨78, true, (484/3125)⟩⟩]
def state49 : List Endpoint := [⟨78, true, (484/3125)⟩, ⟨235, true, (402551/1000000)⟩, ⟨69, true, (99887/1000000)⟩, ⟨68, true, (160103/1000000)⟩, ⟨345, true, (318611/1000000)⟩, ⟨123, true, (362329/1000000)⟩, ⟨234, true, (357777/1000000)⟩, ⟨48, true, (38767/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨78, true, (484/3125)⟩, ⟨235, true, (402551/1000000)⟩, ⟨69, true, (99887/1000000)⟩, ⟨345, true, (318611/1000000)⟩, ⟨123, true, (362329/1000000)⟩, ⟨234, true, (357777/1000000)⟩, ⟨45, true, (461709/1000000)⟩, ⟨67, true, (104619/1000000)⟩, ⟨679, true, (107909/500000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨134, false, (778711638391/1000000000000)⟩, ⟨245, false, (63971482167/100000000000)⟩, ⟨89, false, (432809/500000)⟩, ⟨45, false, (80091124139/125000000000)⟩, ⟨13, false, (559392497153/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (109352685799/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (553499485651/1000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 8, 13, 19, 44, 45, 46, 47, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [5, 33, 3, 35, 1, 34, 13], ⟨36, true, (156853/1000000)⟩⟩, ⟨.polynomial 38, [8, 3, 9], ⟨79, true, (105081/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [18, 26, 34, 1, 8, 5, 25], ⟨456, true, (137857/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [18, 0, 36, 37, 39, 8, 4], ⟨236, true, (88181/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [18, 21, 2, 4, 10, 26, 25], ⟨457, true, (132613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [15, 23, 25, 14, 10, 9, 36], ⟨237, true, (5369/31250)⟩⟩, ⟨.polynomial 0, [40, 39, 3], ⟨45, true, (230857/500000)⟩⟩, ⟨.polynomial 54, [1, 37, 34], ⟨234, true, (22363/62500)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (22363/62500)⟩, ⟨45, true, (230857/500000)⟩, ⟨237, true, (5369/31250)⟩, ⟨457, true, (132613/1000000)⟩, ⟨236, true, (88181/500000)⟩, ⟨456, true, (137857/500000)⟩, ⟨79, true, (105081/250000)⟩, ⟨36, true, (156853/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [4, 37, 32], ⟨123, true, (181181/500000)⟩⟩, ⟨.polynomial 57, [36, 34, 4], ⟨345, true, (318613/1000000)⟩⟩, ⟨.polynomial 6, [2, 36, 1, 0, 22], ⟨235, true, (402587/1000000)⟩⟩, ⟨.polynomial 66, [3, 44, 1, 46, 0, 45, 24], ⟨36, true, (156863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [28, 36, 44, 0, 5, 2, 35], ⟨456, true, (55143/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [28, 0, 46, 47, 49, 5, 2], ⟨236, true, (176371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 32, 34, 23, 6, 5, 45], ⟨237, true, (171817/1000000)⟩⟩, ⟨.polynomial 54, [0, 45, 42], ⟨234, true, (357817/1000000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (357817/1000000)⟩, ⟨237, true, (171817/1000000)⟩, ⟨236, true, (176371/1000000)⟩, ⟨456, true, (55143/200000)⟩, ⟨36, true, (156863/1000000)⟩, ⟨235, true, (402587/1000000)⟩, ⟨345, true, (318613/1000000)⟩, ⟨123, true, (181181/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨234, true, (357817/1000000)⟩, ⟨236, true, (176371/1000000)⟩, ⟨147, true, (197519/1000000)⟩, ⟨148, false, (630288939967/1000000000000)⟩, ⟨459, false, (130018378549/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 2, 25, 26, 27, 33, 34, 35, 36, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [1, 13, 9], ⟨123, true, (362371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [4, 7, 9, 3, 1, 0, 16], ⟨237, true, (8591/50000)⟩⟩, ⟨.polynomial 54, [0, 16, 13], ⟨234, true, (17891/50000)⟩⟩]
def state52 : List Endpoint := [⟨234, true, (17891/50000)⟩, ⟨237, true, (8591/50000)⟩, ⟨123, true, (362371/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), ((-416481621451/500000000000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-17891/50000),[])]
def factor8 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[0]), ((-67191/500000),[])]
def factor17 : Polynomial := [(1,[1]), ((-137557/1000000),[])]
def factor18 : Polynomial := [(1,[3]), ((-273753/500000),[])]
def factor19 : Polynomial := [(-1,[1]), ((188067/500000),[])]
def factor20 : Polynomial := [(-1,[3]), ((378441/500000),[])]
def factor21 : Polynomial := [(-1,[4]), ((378441/500000),[])]
def factor22 : Polynomial := [(-1,[5]), ((810461/1000000),[])]
def factor23 : Polynomial := [(-1,[9]), ((31477/62500),[])]
def factor24 : Polynomial := [(-1,[13]), (1,[])]
def factor25 : Polynomial := [(-1,[2]), ((827407/1000000),[])]
def factor26 : Polynomial := [(1,[6]), ((-158313/1000000),[])]
def factor27 : Polynomial := [(-1,[8]), ((164903/200000),[])]
def factor28 : Polynomial := [(1,[4]), ((-272181/500000),[])]
def factor29 : Polynomial := [(1,[7]), ((-144067/500000),[])]
def factor30 : Polynomial := [(1,[5]), ((-113/200),[])]
def factor31 : Polynomial := [(-1,[6]), ((188853/500000),[])]
def factor32 : Polynomial := [(-1,[10]), (1,[])]
def factor33 : Polynomial := [(-1,[12]), ((546183/1000000),[])]
def factor34 : Polynomial := [(1,[11]), ((-67191/500000),[])]
def factor35 : Polynomial := [(1,[9]), ((-7089/25000),[])]
def factor36 : Polynomial := [(1,[12]), ((-13311/50000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(27,[16, 17]), (64,[17, 18]), (10,[19, 20]), (97,[16, 21]), (2,[19, 22]), (38,[17, 23]), (29,[17, 24]), (100,[25, 18]), (69,[18, 26]), (26,[20, 27]), (45,[21, 22]), (97,[28, 29]), (63,[21, 23]), (4,[30, 26]), (34,[22, 31]), (52,[30, 27]), (52,[22, 32]), (45,[30, 33]), (29,[31, 24]), (29,[29, 33]), (25,[27, 34]), (25,[23, 32]), (76,[27, 24]), (76,[35, 33]), (76,[34, 36]), (70,[0, 32]), (45,[1]), (39,[2, 25]), (38,[3]), (27,[4]), (69,[5]), (97,[6]), (37,[7]), (38,[8]), (2,[9]), (29,[10]), (63,[11]), (63,[12]), (39,[13]), (52,[14]), (76,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (130018378549/500000000000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((130018378549/500000000000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (17891/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((17891/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (67191/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (137557/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (273753/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (188067/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (378441/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (378441/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (810461/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (31477/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (827407/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (158313/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (164903/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (272181/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (144067/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (113/200) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (188853/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (546183/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (67191/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (7089/25000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (13311/50000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact weighted_false p hbox hs hstate52


end Stage2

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpmpmmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpmp
