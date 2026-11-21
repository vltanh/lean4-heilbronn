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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppmmmppm

/-! The scalar contradiction of the HA/RE route BoundsRpmppmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmppmp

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

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-12300578407/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-739615743/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-23092596393/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((80126977147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2403438207/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-126544366097/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((11697871531/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-3269912129/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((11086185307/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-70173372467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-89818070949/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((16474331001/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨148, false, (148657/200000)⟩, ⟨138, false, (7893852189/12500000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨89, false, (874077/1000000)⟩, ⟨17, false, (29060510959/50000000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (126544366097/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨249, true, (395111381373/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨39, true, (30595143677/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (38393288757/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((38393288757/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (101540031217/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101540031217/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (148657/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((148657/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (7893852189/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7893852189/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (88881/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((88881/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (3880183239/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3880183239/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (108651/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((108651/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (215047033067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((215047033067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (29546338761/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((29546338761/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (408615635751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((408615635751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (809696409189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((809696409189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (102683132769/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102683132769/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (212636727493/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((212636727493/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108651/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108651/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (20060560083/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((20060560083/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (874077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((874077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (29060510959/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((29060510959/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (77688837837/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((77688837837/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (874077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (130057482131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((130057482131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (81660466501/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((81660466501/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (148657/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((148657/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (824363070169/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((824363070169/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (130057482131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((130057482131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81244366827/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81244366827/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (117366217749/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((117366217749/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1959837663/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1959837663/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16349/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16349/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1118149007/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1118149007/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (247291728683/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-247291728683/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (126544366097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-126544366097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (80357307671/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-80357307671/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (395111381373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-395111381373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (18755633173/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-18755633173/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (30595143677/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-30595143677/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2340419869/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2340419869/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1315609/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (38/125) (539/1000) (38/125) (1315609/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (539/1000) (145487651949/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (145487651949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-145487651949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 59, 54], ⟨147, false, (62151/125000)⟩⟩, ⟨.polynomial 1, [56, 53, 33], ⟨128, true, (9767/31250)⟩⟩, ⟨.polynomial 2, [87, 74, 84, 83, 24], ⟨25, true, (58563/250000)⟩⟩, ⟨.polynomial 3, [88, 68, 85, 83, 25], ⟨28, true, (13721/125000)⟩⟩, ⟨.polynomial 4, [85, 71, 83, 77, 21], ⟨36, true, (67717/500000)⟩⟩, ⟨.polynomial 5, [68, 53, 67, 55, 8], ⟨234, true, (56961/500000)⟩⟩, ⟨.polynomial 6, [83, 65, 82, 66, 33], ⟨147, true, (72143/500000)⟩⟩, ⟨.polynomial 7, [67, 51, 62, 57, 21], ⟨146, true, (86097/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (86097/500000)⟩, ⟨147, true, (72143/500000)⟩, ⟨234, true, (56961/500000)⟩, ⟨36, true, (67717/500000)⟩, ⟨28, true, (13721/125000)⟩, ⟨25, true, (58563/250000)⟩, ⟨128, true, (9767/31250)⟩, ⟨147, false, (62151/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 52, 63, 55, 22], ⟨156, true, (141147/1000000)⟩⟩, ⟨.polynomial 9, [72, 44, 62, 56, 20], ⟨139, true, (9041/40000)⟩⟩, ⟨.polynomial 10, [70, 45, 63, 50, 21], ⟨149, true, (122991/1000000)⟩⟩, ⟨.polynomial 11, [87, 65, 81, 70, 10], ⟨27, true, (10437/100000)⟩⟩, ⟨.polynomial 12, [8, 53, 77, 74, 19], ⟨38, true, (22127/200000)⟩⟩, ⟨.polynomial 13, [88, 46, 78, 51, 31], ⟨489, true, (4141/40000)⟩⟩, ⟨.polynomial 14, [83, 42, 79, 44, 14], ⟨78, true, (73653/500000)⟩⟩, ⟨.polynomial 15, [77, 44, 13, 56, 22], ⟨138, true, (131537/1000000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (131537/1000000)⟩, ⟨78, true, (73653/500000)⟩, ⟨489, true, (4141/40000)⟩, ⟨38, true, (22127/200000)⟩, ⟨27, true, (10437/100000)⟩, ⟨149, true, (122991/1000000)⟩, ⟨139, true, (9041/40000)⟩, ⟨156, true, (141147/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 2, 81, 53, 36], ⟨589, true, (114407/1000000)⟩⟩, ⟨.polynomial 17, [47, 91, 45, 94, 46, 93, 38], ⟨179, true, (4189/40000)⟩⟩, ⟨.polynomial 18, [81, 91, 62, 15, 73, 99, 37], ⟨236, true, (9943/62500)⟩⟩, ⟨.polynomial 19, [63, 91, 50, 100, 9, 92, 38], ⟨369, true, (157911/1000000)⟩⟩, ⟨.polynomial 20, [81, 91, 60, 103, 80, 93, 31], ⟨46, true, (62481/500000)⟩⟩, ⟨.polynomial 21, [82, 91, 61, 9, 78, 97, 34], ⟨57, true, (148247/1000000)⟩⟩, ⟨.polynomial 22, [95, 12, 89, 69, 94, 66, 45], ⟨569, true, (154099/1000000)⟩⟩, ⟨.polynomial 23, [6, 99, 88, 62, 95, 59, 41], ⟨479, true, (115697/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (115697/1000000)⟩, ⟨569, true, (154099/1000000)⟩, ⟨57, true, (148247/1000000)⟩, ⟨46, true, (62481/500000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨236, true, (9943/62500)⟩, ⟨179, true, (4189/40000)⟩, ⟨589, true, (114407/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 55, 65, 95, 89, 68, 46], ⟨168, true, (122249/1000000)⟩⟩, ⟨.polynomial 25, [109, 55, 84, 94, 101, 23, 27], ⟨27, true, (54461/500000)⟩⟩, ⟨.polynomial 26, [87, 57, 66, 77, 86, 3, 37], ⟨469, true, (176581/1000000)⟩⟩, ⟨.polynomial 27, [21, 57, 87, 70, 90, 63, 33], ⟨278, true, (58147/500000)⟩⟩, ⟨.polynomial 28, [2, 104, 87], ⟨24, true, (147461/500000)⟩⟩, ⟨.polynomial 29, [24, 100, 73], ⟨13, true, (160717/500000)⟩⟩, ⟨.polynomial 30, [25, 97, 10], ⟨39, true, (77269/200000)⟩⟩, ⟨.polynomial 31, [10, 102, 23], ⟨14, true, (97539/250000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (97539/250000)⟩, ⟨39, true, (77269/200000)⟩, ⟨13, true, (160717/500000)⟩, ⟨24, true, (147461/500000)⟩, ⟨278, true, (58147/500000)⟩, ⟨469, true, (176581/1000000)⟩, ⟨27, true, (54461/500000)⟩, ⟨168, true, (122249/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 99, 5], ⟨49, true, (394543/1000000)⟩⟩, ⟨.polynomial 33, [109, 18, 69], ⟨48, true, (166653/500000)⟩⟩, ⟨.polynomial 34, [107, 105, 25], ⟨15, true, (327147/1000000)⟩⟩, ⟨.polynomial 35, [108, 102, 12], ⟨59, true, (340099/1000000)⟩⟩, ⟨.polynomial 36, [14, 21, 70], ⟨58, true, (388553/1000000)⟩⟩, ⟨.polynomial 37, [18, 92, 81], ⟨123, true, (5392/15625)⟩⟩, ⟨.polynomial 38, [87, 80, 14], ⟨349, true, (301697/1000000)⟩⟩, ⟨.polynomial 39, [32, 75, 69], ⟨148, true, (165143/500000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (165143/500000)⟩, ⟨349, true, (301697/1000000)⟩, ⟨123, true, (5392/15625)⟩, ⟨58, true, (388553/1000000)⟩, ⟨59, true, (340099/1000000)⟩, ⟨15, true, (327147/1000000)⟩, ⟨48, true, (166653/500000)⟩, ⟨49, true, (394543/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (165143/500000)⟩, ⟨349, true, (301697/1000000)⟩, ⟨123, true, (5392/15625)⟩, ⟨58, true, (388553/1000000)⟩, ⟨59, true, (340099/1000000)⟩, ⟨15, true, (327147/1000000)⟩, ⟨48, true, (166653/500000)⟩, ⟨49, true, (394543/1000000)⟩, ⟨14, true, (97539/250000)⟩, ⟨39, true, (77269/200000)⟩, ⟨13, true, (160717/500000)⟩, ⟨24, true, (147461/500000)⟩, ⟨278, true, (58147/500000)⟩, ⟨27, true, (54461/500000)⟩, ⟨168, true, (122249/1000000)⟩, ⟨57, true, (148247/1000000)⟩, ⟨46, true, (62481/500000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨236, true, (9943/62500)⟩, ⟨179, true, (4189/40000)⟩, ⟨138, true, (131537/1000000)⟩, ⟨78, true, (73653/500000)⟩, ⟨38, true, (22127/200000)⟩, ⟨149, true, (122991/1000000)⟩, ⟨156, true, (141147/1000000)⟩, ⟨146, true, (86097/500000)⟩, ⟨36, true, (67717/500000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨89, false, (874077/1000000)⟩, ⟨17, false, (29060510959/50000000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨249, true, (395111381373/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 35, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 111, 113, 116, 118, 121, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [54, 19, 53], ⟨189, true, (11629/40000)⟩⟩, ⟨.polynomial 41, [7, 53], ⟨248, true, (128973/1000000)⟩⟩, ⟨.polynomial 42, [6, 53], ⟨259, true, (23003/125000)⟩⟩, ⟨.polynomial 43, [86, 54], ⟨279, true, (37741/250000)⟩⟩, ⟨.polynomial 44, [14, 45], ⟨37, true, (138813/1000000)⟩⟩, ⟨.polynomial 45, [7, 38], ⟨239, true, (92809/500000)⟩⟩, ⟨.polynomial 46, [6, 33], ⟨489, true, (26391/200000)⟩⟩, ⟨.polynomial 47, [12], ⟨13, true, (327147/1000000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (327147/1000000)⟩, ⟨489, true, (26391/200000)⟩, ⟨239, true, (92809/500000)⟩, ⟨37, true, (138813/1000000)⟩, ⟨279, true, (37741/250000)⟩, ⟨259, true, (23003/125000)⟩, ⟨248, true, (128973/1000000)⟩, ⟨189, true, (11629/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [60, 85, 96, 21, 30, 88, 76], ⟨378, true, (19123/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [61, 86, 97, 22, 17, 87], ⟨147, true, (160769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [62, 87, 98, 23, 17, 86], ⟨479, true, (58549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [63, 88, 99, 24, 15, 8, 69], ⟨579, true, (7157/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 83, 96, 104, 102, 93, 77], ⟨356, true, (17121/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [64, 84, 97, 105, 102, 92, 71], ⟨456, true, (148577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 83, 102, 9, 19, 81, 75], ⟨157, true, (203829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [65, 84, 103, 10, 102, 2, 1], ⟨567, true, (65523/500000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (65523/500000)⟩, ⟨157, true, (203829/1000000)⟩, ⟨456, true, (148577/1000000)⟩, ⟨356, true, (17121/50000)⟩, ⟨579, true, (7157/50000)⟩, ⟨479, true, (58549/500000)⟩, ⟨147, true, (160769/1000000)⟩, ⟨378, true, (19123/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 82, 31, 11, 22, 84, 75], ⟨478, true, (7409/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [65, 81, 103, 43, 21, 82, 74], ⟨569, true, (154939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 82, 104, 44, 39, 9, 72], ⟨678, true, (5057/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [63, 43, 105, 106, 107, 79, 9], ⟨467, true, (102691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [62, 2, 104, 107, 110, 29], ⟨36, true, (18433/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [63, 3, 105, 108, 24, 103], ⟨68, true, (40497/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [64, 4, 106, 109, 71, 51], ⟨356, false, (143891/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 87, 96, 41, 99, 24, 46], ⟨469, true, (188303/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (188303/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨68, true, (40497/250000)⟩, ⟨36, true, (18433/125000)⟩, ⟨467, true, (102691/1000000)⟩, ⟨678, true, (5057/50000)⟩, ⟨569, true, (154939/1000000)⟩, ⟨478, true, (7409/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 13, 20, 101, 104, 92, 86], ⟨378, true, (113337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [60, 81, 37, 99, 117, 112, 3], ⟨67, true, (100923/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [61, 82, 38, 100, 98, 83, 25], ⟨179, true, (137073/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [60, 82, 98, 100, 107, 47, 89], ⟨368, true, (34293/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 81, 24, 40, 107, 87, 86], ⟨457, true, (113109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [59, 18, 92, 98, 122, 40, 120], ⟨27, true, (4359/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 19, 93, 99, 32, 108, 102], ⟨127, true, (67741/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 20, 94, 100, 95, 56, 86], ⟨167, true, (10249/100000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (10249/100000)⟩, ⟨127, true, (67741/200000)⟩, ⟨27, true, (4359/31250)⟩, ⟨457, true, (113109/1000000)⟩, ⟨368, true, (34293/250000)⟩, ⟨179, true, (137073/1000000)⟩, ⟨67, true, (100923/1000000)⟩, ⟨378, true, (113337/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (10249/100000)⟩, ⟨127, true, (67741/200000)⟩, ⟨27, true, (4359/31250)⟩, ⟨457, true, (113109/1000000)⟩, ⟨368, true, (34293/250000)⟩, ⟨179, true, (137073/1000000)⟩, ⟨67, true, (100923/1000000)⟩, ⟨378, true, (113337/1000000)⟩, ⟨469, true, (188303/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨68, true, (40497/250000)⟩, ⟨36, true, (18433/125000)⟩, ⟨467, true, (102691/1000000)⟩, ⟨678, true, (5057/50000)⟩, ⟨569, true, (154939/1000000)⟩, ⟨478, true, (7409/62500)⟩, ⟨567, true, (65523/500000)⟩, ⟨157, true, (203829/1000000)⟩, ⟨356, true, (17121/50000)⟩, ⟨579, true, (7157/50000)⟩, ⟨13, true, (327147/1000000)⟩, ⟨489, true, (26391/200000)⟩, ⟨239, true, (92809/500000)⟩, ⟨248, true, (128973/1000000)⟩, ⟨123, true, (5392/15625)⟩, ⟨59, true, (340099/1000000)⟩, ⟨14, true, (97539/250000)⟩, ⟨168, true, (122249/1000000)⟩, ⟨46, true, (62481/500000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨38, true, (22127/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨89, false, (874077/1000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 26, 30, 34, 36, 40, 46, 48, 49, 54, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 56, 58, 17, 85, 20, 30], ⟨37, true, (191351/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 57, 59, 18, 19, 65, 5], ⟨367, true, (132639/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [33, 57, 7, 58, 26, 79, 24], ⟨237, true, (72593/500000)⟩⟩, ⟨.polynomial 48, [28, 56], ⟨259, true, (10151/40000)⟩⟩, ⟨.polynomial 49, [82, 57], ⟨289, true, (110383/250000)⟩⟩, ⟨.polynomial 50, [29, 41], ⟨239, true, (110543/500000)⟩⟩, ⟨.polynomial 51, [82, 42], ⟨249, true, (43977/100000)⟩⟩, ⟨.polynomial 52, [13, 20], ⟨89, true, (708913/1000000)⟩⟩]
def state9 : List Endpoint := [⟨89, true, (708913/1000000)⟩, ⟨249, true, (43977/100000)⟩, ⟨239, true, (110543/500000)⟩, ⟨289, true, (110383/250000)⟩, ⟨259, true, (10151/40000)⟩, ⟨237, true, (72593/500000)⟩, ⟨367, true, (132639/1000000)⟩, ⟨37, true, (191351/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [20, 8], ⟨124, true, (712031/1000000)⟩⟩, ⟨.polynomial 54, [11, 92, 84], ⟨24, true, (20343/62500)⟩⟩, ⟨.polynomial 55, [21, 89, 39], ⟨39, true, (3187/8000)⟩⟩, ⟨.polynomial 56, [39, 90, 19], ⟨49, true, (81253/200000)⟩⟩, ⟨.polynomial 57, [94, 91, 26], ⟨59, true, (340939/1000000)⟩⟩, ⟨.polynomial 58, [94, 19, 13], ⟨17, true, (296413/1000000)⟩⟩, ⟨.polynomial 59, [95, 24, 41], ⟨18, true, (377237/1000000)⟩⟩, ⟨.polynomial 60, [12, 88, 80], ⟨235, true, (165593/500000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (165593/500000)⟩, ⟨18, true, (377237/1000000)⟩, ⟨17, true, (296413/1000000)⟩, ⟨59, true, (340939/1000000)⟩, ⟨49, true, (81253/200000)⟩, ⟨39, true, (3187/8000)⟩, ⟨24, true, (20343/62500)⟩, ⟨124, true, (712031/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [91, 89, 19], ⟨245, true, (299109/1000000)⟩⟩, ⟨.polynomial 62, [85, 15, 29], ⟨346, true, (32833/100000)⟩⟩, ⟨.polynomial 63, [83, 16, 34], ⟨356, true, (71337/200000)⟩⟩, ⟨.polynomial 64, [84, 82, 38], ⟨359, true, (16457/50000)⟩⟩, ⟨.polynomial 65, [27, 83, 75], ⟨389, true, (299337/1000000)⟩⟩, ⟨.polynomial 66, [77, 26, 76], ⟨189, true, (323073/1000000)⟩⟩, ⟨.polynomial 2, [110, 9, 108, 107, 71], ⟨25, true, (6031/25000)⟩⟩, ⟨.polynomial 3, [111, 15, 109, 53, 72], ⟨28, true, (117419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨28, true, (117419/1000000)⟩, ⟨25, true, (6031/25000)⟩, ⟨189, true, (323073/1000000)⟩, ⟨389, true, (299337/1000000)⟩, ⟨359, true, (16457/50000)⟩, ⟨356, true, (71337/200000)⟩, ⟨346, true, (32833/100000)⟩, ⟨245, true, (299109/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [109, 103, 13, 106, 68], ⟨36, true, (9329/62500)⟩⟩, ⟨.polynomial 67, [49, 48, 102, 16, 62], ⟨234, true, (135489/1000000)⟩⟩, ⟨.polynomial 6, [52, 101, 109, 17, 80], ⟨147, true, (163443/1000000)⟩⟩, ⟨.polynomial 7, [18, 91, 99, 96, 69], ⟨146, true, (87403/500000)⟩⟩, ⟨.polynomial 9, [52, 87, 99, 94, 67], ⟨139, true, (233507/1000000)⟩⟩, ⟨.polynomial 10, [20, 88, 100, 91, 68], ⟨149, true, (15629/125000)⟩⟩, ⟨.polynomial 12, [6, 9, 22, 107, 65], ⟨38, true, (23501/200000)⟩⟩, ⟨.polynomial 68, [0, 9, 16, 10, 74], ⟨138, true, (8631/50000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (8631/50000)⟩, ⟨38, true, (23501/200000)⟩, ⟨149, true, (15629/125000)⟩, ⟨139, true, (233507/1000000)⟩, ⟨146, true, (87403/500000)⟩, ⟨147, true, (163443/1000000)⟩, ⟨234, true, (135489/1000000)⟩, ⟨36, true, (9329/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [17, 87, 24, 88, 63], ⟨78, true, (41109/250000)⟩⟩, ⟨.polynomial 16, [20, 54, 25, 93, 80], ⟨589, true, (135827/1000000)⟩⟩, ⟨.polynomial 17, [90, 22, 89, 60, 12, 117, 82], ⟨179, true, (140071/1000000)⟩⟩, ⟨.polynomial 18, [59, 117, 99, 12, 107, 120, 81], ⟨236, true, (169539/1000000)⟩⟩, ⟨.polynomial 20, [19, 117, 98, 123, 27, 118, 75], ⟨46, true, (404/3125)⟩⟩, ⟨.polynomial 21, [20, 23, 99, 39, 111, 120, 78], ⟨57, true, (82989/500000)⟩⟩, ⟨.polynomial 69, [104, 117, 102, 25, 19, 118, 87], ⟨156, true, (143287/1000000)⟩⟩, ⟨.polynomial 70, [124, 109, 19, 126, 26, 3, 88], ⟨256, true, (174841/1000000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (174841/1000000)⟩, ⟨156, true, (143287/1000000)⟩, ⟨57, true, (82989/500000)⟩, ⟨46, true, (404/3125)⟩, ⟨236, true, (169539/1000000)⟩, ⟨179, true, (140071/1000000)⟩, ⟨589, true, (135827/1000000)⟩, ⟨78, true, (41109/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (174841/1000000)⟩, ⟨156, true, (143287/1000000)⟩, ⟨57, true, (82989/500000)⟩, ⟨46, true, (404/3125)⟩, ⟨236, true, (169539/1000000)⟩, ⟨179, true, (140071/1000000)⟩, ⟨589, true, (135827/1000000)⟩, ⟨78, true, (41109/250000)⟩, ⟨138, true, (8631/50000)⟩, ⟨38, true, (23501/200000)⟩, ⟨149, true, (15629/125000)⟩, ⟨139, true, (233507/1000000)⟩, ⟨146, true, (87403/500000)⟩, ⟨147, true, (163443/1000000)⟩, ⟨234, true, (135489/1000000)⟩, ⟨36, true, (9329/62500)⟩, ⟨28, true, (117419/1000000)⟩, ⟨389, true, (299337/1000000)⟩, ⟨359, true, (16457/50000)⟩, ⟨346, true, (32833/100000)⟩, ⟨245, true, (299109/1000000)⟩, ⟨235, true, (165593/500000)⟩, ⟨59, true, (340939/1000000)⟩, ⟨24, true, (20343/62500)⟩, ⟨124, true, (712031/1000000)⟩, ⟨89, true, (708913/1000000)⟩, ⟨249, true, (43977/100000)⟩, ⟨239, true, (110543/500000)⟩, ⟨289, true, (110383/250000)⟩, ⟨259, true, (10151/40000)⟩, ⟨37, true, (191351/1000000)⟩, ⟨127, true, (67741/200000)⟩, ⟨27, true, (4359/31250)⟩, ⟨457, true, (113109/1000000)⟩, ⟨378, true, (113337/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨478, true, (7409/62500)⟩, ⟨123, true, (5392/15625)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 27, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 47, 49, 55, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [85, 11, 82, 72, 22, 70, 56], ⟨569, true, (164027/1000000)⟩⟩, ⟨.polynomial 71, [11, 5, 78, 20, 27, 71, 49], ⟨369, true, (44207/250000)⟩⟩, ⟨.polynomial 23, [8, 88, 27, 35, 24, 38, 53], ⟨479, true, (76213/500000)⟩⟩, ⟨.polynomial 24, [12, 66, 20, 87, 28, 73, 58], ⟨168, true, (127001/1000000)⟩⟩, ⟨.polynomial 27, [18, 66, 28, 38, 41, 40, 45], ⟨278, true, (77201/500000)⟩⟩, ⟨.polynomial 29, [20, 89, 75], ⟨13, true, (10477/31250)⟩⟩, ⟨.polynomial 30, [21, 88, 4], ⟨39, true, (104773/250000)⟩⟩, ⟨.polynomial 31, [10, 91, 19], ⟨14, true, (198543/500000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (198543/500000)⟩, ⟨39, true, (104773/250000)⟩, ⟨13, true, (10477/31250)⟩, ⟨278, true, (77201/500000)⟩, ⟨168, true, (127001/1000000)⟩, ⟨479, true, (76213/500000)⟩, ⟨369, true, (44207/250000)⟩, ⟨569, true, (164027/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [94, 15, 44], ⟨48, true, (18799/50000)⟩⟩, ⟨.polynomial 34, [94, 93, 10], ⟨15, true, (329287/1000000)⟩⟩, ⟨.polynomial 35, [95, 92, 9], ⟨59, true, (350027/1000000)⟩⟩, ⟨.polynomial 36, [13, 18, 75], ⟨58, true, (211707/500000)⟩⟩, ⟨.polynomial 37, [16, 90, 82], ⟨123, true, (355539/1000000)⟩⟩, ⟨.polynomial 72, [13, 91, 14], ⟨125, true, (51391/125000)⟩⟩, ⟨.polynomial 73, [93, 9, 78], ⟨258, true, (170201/500000)⟩⟩, ⟨.polynomial 38, [89, 84, 12], ⟨349, true, (169213/500000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (169213/500000)⟩, ⟨258, true, (170201/500000)⟩, ⟨125, true, (51391/125000)⟩, ⟨123, true, (355539/1000000)⟩, ⟨58, true, (211707/500000)⟩, ⟨59, true, (350027/1000000)⟩, ⟨15, true, (329287/1000000)⟩, ⟨48, true, (18799/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [29, 52, 78], ⟨148, true, (374987/1000000)⟩⟩, ⟨.polynomial 40, [79, 22, 78], ⟨189, true, (326071/1000000)⟩⟩, ⟨.polynomial 41, [9, 78], ⟨248, true, (72743/500000)⟩⟩, ⟨.polynomial 74, [50, 62], ⟨279, true, (36437/200000)⟩⟩, ⟨.polynomial 46, [3, 58], ⟨489, true, (74907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 101, 107, 53, 13, 45], ⟨147, true, (164471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [82, 102, 108, 54, 11, 51, 88], ⟨579, true, (38739/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 99, 105, 113, 111, 44, 41], ⟨356, true, (383033/1000000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (383033/1000000)⟩, ⟨579, true, (38739/250000)⟩, ⟨147, true, (164471/1000000)⟩, ⟨489, true, (74907/500000)⟩, ⟨279, true, (36437/200000)⟩, ⟨248, true, (72743/500000)⟩, ⟨189, true, (326071/1000000)⟩, ⟨148, true, (374987/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [82, 98, 110, 54, 14, 96, 92], ⟨157, true, (102037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 96, 27, 55, 16, 98, 92], ⟨478, true, (3077/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 96, 110, 41, 33, 60, 88], ⟨678, true, (26531/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 97, 111, 42, 52, 44, 9], ⟨689, true, (22753/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [80, 29, 112, 113, 51, 48, 52], ⟨246, true, (181987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [81, 30, 113, 114, 115, 62, 7], ⟨467, true, (106097/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [80, 29, 112, 115, 118, 23], ⟨36, true, (38091/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [81, 30, 113, 116, 19, 56], ⟨68, true, (42359/250000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (42359/250000)⟩, ⟨36, true, (38091/250000)⟩, ⟨467, true, (106097/1000000)⟩, ⟨246, true, (181987/500000)⟩, ⟨689, true, (22753/62500)⟩, ⟨678, true, (26531/250000)⟩, ⟨478, true, (3077/25000)⟩, ⟨157, true, (102037/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [82, 31, 114, 117, 48, 17, 60], ⟨268, true, (199283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 103, 111, 37, 59, 17, 43], ⟨469, true, (25193/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 31, 14, 114, 115, 107, 51], ⟨378, true, (115561/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [80, 99, 30, 114, 125, 120, 3], ⟨67, true, (101779/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [81, 100, 31, 115, 113, 101, 18], ⟨179, true, (141133/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [80, 100, 113, 115, 118, 45, 54], ⟨368, true, (74627/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [80, 99, 18, 33, 58, 105, 104], ⟨457, true, (115283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [79, 36, 108, 113, 130, 62, 128], ⟨27, true, (143151/1000000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (143151/1000000)⟩, ⟨457, true, (115283/1000000)⟩, ⟨368, true, (74627/500000)⟩, ⟨179, true, (141133/1000000)⟩, ⟨67, true, (101779/1000000)⟩, ⟨378, true, (115561/1000000)⟩, ⟨469, true, (25193/125000)⟩, ⟨268, true, (199283/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨27, true, (143151/1000000)⟩, ⟨457, true, (115283/1000000)⟩, ⟨368, true, (74627/500000)⟩, ⟨179, true, (141133/1000000)⟩, ⟨67, true, (101779/1000000)⟩, ⟨378, true, (115561/1000000)⟩, ⟨469, true, (25193/125000)⟩, ⟨268, true, (199283/1000000)⟩, ⟨68, true, (42359/250000)⟩, ⟨36, true, (38091/250000)⟩, ⟨467, true, (106097/1000000)⟩, ⟨246, true, (181987/500000)⟩, ⟨689, true, (22753/62500)⟩, ⟨678, true, (26531/250000)⟩, ⟨478, true, (3077/25000)⟩, ⟨157, true, (102037/500000)⟩, ⟨356, true, (383033/1000000)⟩, ⟨579, true, (38739/250000)⟩, ⟨489, true, (74907/500000)⟩, ⟨248, true, (72743/500000)⟩, ⟨125, true, (51391/125000)⟩, ⟨123, true, (355539/1000000)⟩, ⟨59, true, (350027/1000000)⟩, ⟨14, true, (198543/500000)⟩, ⟨13, true, (10477/31250)⟩, ⟨168, true, (127001/1000000)⟩, ⟨479, true, (76213/500000)⟩, ⟨369, true, (44207/250000)⟩, ⟨46, true, (404/3125)⟩, ⟨38, true, (23501/200000)⟩, ⟨146, true, (87403/500000)⟩, ⟨124, true, (712031/1000000)⟩, ⟨89, true, (708913/1000000)⟩, ⟨239, true, (110543/500000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 26, 27, 29, 32, 34, 36, 37, 38, 43, 49, 52, 64, 65, 67, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 26, 65, 70, 21, 31, 73], ⟨127, true, (345927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 27, 66, 71, 67, 31, 60], ⟨167, true, (102803/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 60, 62, 17, 86, 26, 31], ⟨37, true, (197577/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 61, 63, 18, 19, 69, 5], ⟨367, true, (140337/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [39, 61, 7, 62, 25, 81, 37], ⟨237, true, (76069/500000)⟩⟩, ⟨.polynomial 48, [27, 60], ⟨259, true, (261183/1000000)⟩⟩, ⟨.polynomial 49, [38, 61], ⟨289, true, (22551/50000)⟩⟩, ⟨.polynomial 51, [38, 47], ⟨249, true, (90239/200000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (90239/200000)⟩, ⟨289, true, (22551/50000)⟩, ⟨259, true, (261183/1000000)⟩, ⟨237, true, (76069/500000)⟩, ⟨367, true, (140337/1000000)⟩, ⟨37, true, (197577/1000000)⟩, ⟨167, true, (102803/1000000)⟩, ⟨127, true, (345927/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [12, 21], ⟨89, true, (714753/1000000)⟩⟩, ⟨.polynomial 53, [19, 7], ⟨124, true, (2863/4000)⟩⟩, ⟨.polynomial 54, [10, 92, 86], ⟨24, true, (329151/1000000)⟩⟩, ⟨.polynomial 55, [20, 89, 38], ⟨39, true, (26387/62500)⟩⟩, ⟨.polynomial 56, [40, 90, 18], ⟨49, true, (26489/62500)⟩⟩, ⟨.polynomial 58, [93, 17, 11], ⟨17, true, (148791/500000)⟩⟩, ⟨.polynomial 59, [94, 22, 39], ⟨18, true, (389437/1000000)⟩⟩, ⟨.polynomial 60, [10, 90, 82], ⟨235, true, (169069/500000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (169069/500000)⟩, ⟨18, true, (389437/1000000)⟩, ⟨17, true, (148791/500000)⟩, ⟨49, true, (26489/62500)⟩, ⟨39, true, (26387/62500)⟩, ⟨24, true, (329151/1000000)⟩, ⟨124, true, (2863/4000)⟩, ⟨89, true, (714753/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [92, 91, 17], ⟨245, true, (301283/1000000)⟩⟩, ⟨.polynomial 1, [91, 24, 42], ⟨128, true, (104821/250000)⟩⟩, ⟨.polynomial 64, [85, 83, 35], ⟨359, true, (85239/250000)⟩⟩, ⟨.polynomial 65, [24, 84, 76], ⟨389, true, (301561/1000000)⟩⟩, ⟨.polynomial 75, [30, 34, 33], ⟨468, true, (335301/1000000)⟩⟩, ⟨.polynomial 66, [79, 24, 78], ⟨189, true, (327133/1000000)⟩⟩, ⟨.polynomial 2, [109, 44, 107, 106, 74], ⟨25, true, (48453/200000)⟩⟩, ⟨.polynomial 3, [110, 14, 108, 52, 75], ⟨28, true, (120403/1000000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (120403/1000000)⟩, ⟨25, true, (48453/200000)⟩, ⟨189, true, (327133/1000000)⟩, ⟨468, true, (335301/1000000)⟩, ⟨389, true, (301561/1000000)⟩, ⟨359, true, (85239/250000)⟩, ⟨128, true, (104821/250000)⟩, ⟨245, true, (301283/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [108, 102, 12, 105, 71], ⟨36, true, (38207/250000)⟩⟩, ⟨.polynomial 67, [46, 44, 102, 15, 66], ⟨234, true, (28949/200000)⟩⟩, ⟨.polynomial 76, [0, 99, 47, 18, 71], ⟨239, true, (28877/125000)⟩⟩, ⟨.polynomial 6, [50, 103, 109, 17, 83], ⟨147, true, (82511/500000)⟩⟩, ⟨.polynomial 7, [18, 94, 102, 99, 74], ⟨146, true, (35069/200000)⟩⟩, ⟨.polynomial 9, [50, 90, 102, 97, 72], ⟨139, true, (234691/1000000)⟩⟩, ⟨.polynomial 10, [20, 91, 103, 94, 73], ⟨149, true, (125453/1000000)⟩⟩, ⟨.polynomial 12, [7, 11, 22, 108, 70], ⟨38, true, (59743/500000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (59743/500000)⟩, ⟨149, true, (125453/1000000)⟩, ⟨139, true, (234691/1000000)⟩, ⟨146, true, (35069/200000)⟩, ⟨147, true, (82511/500000)⟩, ⟨239, true, (28877/125000)⟩, ⟨234, true, (28949/200000)⟩, ⟨36, true, (38207/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [17, 89, 23, 90, 67], ⟨78, true, (167167/1000000)⟩⟩, ⟨.polynomial 15, [110, 11, 15, 13, 72], ⟨138, true, (182359/1000000)⟩⟩, ⟨.polynomial 16, [56, 52, 25, 96, 84], ⟨589, true, (9101/62500)⟩⟩, ⟨.polynomial 17, [93, 22, 92, 58, 13, 117, 86], ⟨179, true, (143643/1000000)⟩⟩, ⟨.polynomial 18, [57, 117, 102, 13, 110, 120, 85], ⟨236, true, (8559/50000)⟩⟩, ⟨.polynomial 20, [20, 117, 101, 123, 27, 118, 80], ⟨46, true, (129947/1000000)⟩⟩, ⟨.polynomial 21, [21, 24, 102, 38, 58, 120, 83], ⟨57, true, (6747/40000)⟩⟩, ⟨.polynomial 69, [107, 117, 105, 61, 55, 118, 91], ⟨156, true, (29457/200000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (29457/200000)⟩, ⟨57, true, (6747/40000)⟩, ⟨46, true, (129947/1000000)⟩, ⟨236, true, (8559/50000)⟩, ⟨179, true, (143643/1000000)⟩, ⟨589, true, (9101/62500)⟩, ⟨138, true, (182359/1000000)⟩, ⟨78, true, (167167/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨156, true, (29457/200000)⟩, ⟨57, true, (6747/40000)⟩, ⟨46, true, (129947/1000000)⟩, ⟨236, true, (8559/50000)⟩, ⟨179, true, (143643/1000000)⟩, ⟨589, true, (9101/62500)⟩, ⟨138, true, (182359/1000000)⟩, ⟨78, true, (167167/1000000)⟩, ⟨38, true, (59743/500000)⟩, ⟨149, true, (125453/1000000)⟩, ⟨139, true, (234691/1000000)⟩, ⟨146, true, (35069/200000)⟩, ⟨147, true, (82511/500000)⟩, ⟨239, true, (28877/125000)⟩, ⟨234, true, (28949/200000)⟩, ⟨36, true, (38207/250000)⟩, ⟨28, true, (120403/1000000)⟩, ⟨468, true, (335301/1000000)⟩, ⟨389, true, (301561/1000000)⟩, ⟨359, true, (85239/250000)⟩, ⟨245, true, (301283/1000000)⟩, ⟨235, true, (169069/500000)⟩, ⟨24, true, (329151/1000000)⟩, ⟨124, true, (2863/4000)⟩, ⟨89, true, (714753/1000000)⟩, ⟨249, true, (90239/200000)⟩, ⟨289, true, (22551/50000)⟩, ⟨259, true, (261183/1000000)⟩, ⟨367, true, (140337/1000000)⟩, ⟨37, true, (197577/1000000)⟩, ⟨127, true, (345927/1000000)⟩, ⟨27, true, (143151/1000000)⟩, ⟨457, true, (115283/1000000)⟩, ⟨378, true, (115561/1000000)⟩, ⟨246, true, (181987/500000)⟩, ⟨689, true, (22753/62500)⟩, ⟨478, true, (3077/25000)⟩, ⟨123, true, (355539/1000000)⟩, ⟨59, true, (350027/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 45, 51, 52, 54, 61, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 77, [86, 75, 66, 89, 38, 34, 55], ⟨256, true, (46991/250000)⟩⟩, ⟨.polynomial 22, [85, 11, 82, 73, 39, 71, 59], ⟨569, true, (20687/125000)⟩⟩, ⟨.polynomial 23, [7, 87, 26, 34, 40, 38, 55], ⟨479, true, (3181/20000)⟩⟩, ⟨.polynomial 78, [40, 39, 9, 82, 83, 15, 49], ⟨347, true, (93077/1000000)⟩⟩, ⟨.polynomial 24, [12, 68, 22, 87, 28, 74, 61], ⟨168, true, (64067/500000)⟩⟩, ⟨.polynomial 79, [42, 40, 11, 80, 85, 69, 51], ⟨369, true, (37943/200000)⟩⟩, ⟨.polynomial 80, [92, 68, 72, 13, 44, 42, 61], ⟨578, true, (46577/500000)⟩⟩, ⟨.polynomial 27, [21, 70, 30, 40, 44, 43, 50], ⟨278, true, (16099/100000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (16099/100000)⟩, ⟨578, true, (46577/500000)⟩, ⟨369, true, (37943/200000)⟩, ⟨168, true, (64067/500000)⟩, ⟨347, true, (93077/1000000)⟩, ⟨479, true, (3181/20000)⟩, ⟨569, true, (20687/125000)⟩, ⟨256, true, (46991/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [23, 91, 78], ⟨13, true, (84707/250000)⟩⟩, ⟨.polynomial 30, [24, 90, 3], ⟨39, true, (435543/1000000)⟩⟩, ⟨.polynomial 31, [12, 93, 21], ⟨14, true, (99573/250000)⟩⟩, ⟨.polynomial 33, [96, 18, 47], ⟨48, true, (383247/1000000)⟩⟩, ⟨.polynomial 34, [96, 95, 12], ⟨15, true, (66657/200000)⟩⟩, ⟨.polynomial 35, [97, 94, 11], ⟨59, true, (43937/125000)⟩⟩, ⟨.polynomial 36, [15, 21, 7], ⟨58, true, (107249/250000)⟩⟩, ⟨.polynomial 37, [18, 92, 85], ⟨123, true, (17859/50000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (17859/50000)⟩, ⟨58, true, (107249/250000)⟩, ⟨59, true, (43937/125000)⟩, ⟨15, true, (66657/200000)⟩, ⟨48, true, (383247/1000000)⟩, ⟨14, true, (99573/250000)⟩, ⟨39, true, (435543/1000000)⟩, ⟨13, true, (84707/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [15, 93, 16], ⟨125, true, (428249/1000000)⟩⟩, ⟨.polynomial 73, [95, 9, 10], ⟨258, true, (43393/125000)⟩⟩, ⟨.polynomial 38, [14, 87, 15], ⟨349, true, (345127/1000000)⟩⟩, ⟨.polynomial 39, [31, 55, 82], ⟨148, true, (190551/500000)⟩⟩, ⟨.polynomial 40, [83, 24, 82], ⟨189, true, (329643/1000000)⟩⟩, ⟨.polynomial 41, [9, 82], ⟨248, true, (74149/500000)⟩⟩, ⟨.polynomial 74, [52, 67], ⟨279, true, (186069/1000000)⟩⟩, ⟨.polynomial 46, [3, 63], ⟨489, true, (152257/1000000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (152257/1000000)⟩, ⟨279, true, (186069/1000000)⟩, ⟨248, true, (74149/500000)⟩, ⟨189, true, (329643/1000000)⟩, ⟨148, true, (190551/500000)⟩, ⟨349, true, (345127/1000000)⟩, ⟨258, true, (43393/125000)⟩, ⟨125, true, (428249/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [85, 103, 109, 55, 13, 47], ⟨147, true, (165201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [86, 104, 110, 56, 12, 8, 93], ⟨157, true, (204929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [87, 105, 111, 57, 12, 53, 92], ⟨579, true, (9767/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 102, 108, 116, 114, 48, 46], ⟨356, true, (390401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [88, 103, 109, 117, 114, 48, 94], ⟨456, true, (152991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [88, 25, 114, 58, 113, 1, 0], ⟨567, true, (2213/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 100, 113, 45, 37, 63, 93], ⟨678, true, (106833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 101, 114, 46, 55, 49, 10], ⟨689, true, (91813/250000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (91813/250000)⟩, ⟨678, true, (106833/1000000)⟩, ⟨567, true, (2213/15625)⟩, ⟨456, true, (152991/1000000)⟩, ⟨356, true, (390401/1000000)⟩, ⟨579, true, (9767/62500)⟩, ⟨157, true, (204929/1000000)⟩, ⟨147, true, (165201/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 32, 115, 116, 54, 52, 55], ⟨246, true, (366869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [87, 33, 116, 117, 118, 65, 8], ⟨467, true, (6657/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [86, 32, 115, 118, 121, 24], ⟨36, true, (77413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [87, 33, 116, 119, 20, 59], ⟨68, true, (34229/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [88, 34, 117, 120, 52, 18, 62], ⟨268, true, (203803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 107, 114, 40, 62, 18, 46], ⟨469, true, (204469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 35, 15, 117, 118, 111, 56], ⟨378, true, (28951/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [86, 32, 31, 117, 128, 123, 3], ⟨67, true, (4079/40000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (4079/40000)⟩, ⟨378, true, (28951/250000)⟩, ⟨469, true, (204469/1000000)⟩, ⟨268, true, (203803/1000000)⟩, ⟨68, true, (34229/200000)⟩, ⟨36, true, (77413/500000)⟩, ⟨467, true, (6657/62500)⟩, ⟨246, true, (366869/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨67, true, (4079/40000)⟩, ⟨378, true, (28951/250000)⟩, ⟨469, true, (204469/1000000)⟩, ⟨268, true, (203803/1000000)⟩, ⟨68, true, (34229/200000)⟩, ⟨36, true, (77413/500000)⟩, ⟨467, true, (6657/62500)⟩, ⟨246, true, (366869/1000000)⟩, ⟨689, true, (91813/250000)⟩, ⟨678, true, (106833/1000000)⟩, ⟨567, true, (2213/15625)⟩, ⟨356, true, (390401/1000000)⟩, ⟨579, true, (9767/62500)⟩, ⟨157, true, (204929/1000000)⟩, ⟨489, true, (152257/1000000)⟩, ⟨279, true, (186069/1000000)⟩, ⟨248, true, (74149/500000)⟩, ⟨189, true, (329643/1000000)⟩, ⟨125, true, (428249/1000000)⟩, ⟨123, true, (17859/50000)⟩, ⟨59, true, (43937/125000)⟩, ⟨14, true, (99573/250000)⟩, ⟨39, true, (435543/1000000)⟩, ⟨13, true, (84707/250000)⟩, ⟨278, true, (16099/100000)⟩, ⟨578, true, (46577/500000)⟩, ⟨369, true, (37943/200000)⟩, ⟨168, true, (64067/500000)⟩, ⟨347, true, (93077/1000000)⟩, ⟨479, true, (3181/20000)⟩, ⟨46, true, (129947/1000000)⟩, ⟨179, true, (143643/1000000)⟩, ⟨138, true, (182359/1000000)⟩, ⟨38, true, (59743/500000)⟩, ⟨146, true, (35069/200000)⟩, ⟨239, true, (28877/125000)⟩, ⟨468, true, (335301/1000000)⟩, ⟨389, true, (301561/1000000)⟩, ⟨245, true, (301283/1000000)⟩, ⟨24, true, (329151/1000000)⟩, ⟨124, true, (2863/4000)⟩, ⟨89, true, (714753/1000000)⟩, ⟨367, true, (140337/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 23, 24, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 44, 46, 48, 51, 53, 57, 58, 60, 62, 63, 64, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 68, 79, 81, 84, 32, 37], ⟨368, true, (18951/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 67, 16, 25, 39, 72, 71], ⟨457, true, (57759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [48, 31, 75, 30, 95, 41, 93], ⟨27, true, (17951/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 32, 76, 31, 22, 43, 83], ⟨127, true, (347363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 33, 77, 32, 78, 38, 72], ⟨167, true, (25717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 15, 47, 80, 82, 76, 41], ⟨478, true, (777/6250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 73, 31, 19, 17, 80, 5], ⟨367, true, (141833/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [51, 73, 38, 74, 30, 40, 29], ⟨37, true, (100271/500000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (100271/500000)⟩, ⟨367, true, (141833/1000000)⟩, ⟨478, true, (777/6250)⟩, ⟨167, true, (25717/250000)⟩, ⟨127, true, (347363/1000000)⟩, ⟨27, true, (17951/125000)⟩, ⟨457, true, (57759/500000)⟩, ⟨368, true, (18951/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [52, 74, 39, 75, 27, 92, 43], ⟨237, true, (153889/1000000)⟩⟩, ⟨.polynomial 48, [29, 73], ⟨259, true, (262279/1000000)⟩⟩, ⟨.polynomial 49, [51, 74], ⟨289, true, (90947/200000)⟩⟩, ⟨.polynomial 51, [51, 60], ⟨249, true, (28347/62500)⟩⟩, ⟨.polynomial 52, [12, 21], ⟨89, true, (357829/500000)⟩⟩, ⟨.polynomial 53, [19, 8], ⟨124, true, (71623/100000)⟩⟩, ⟨.polynomial 54, [11, 103, 97], ⟨24, true, (41201/125000)⟩⟩, ⟨.polynomial 55, [20, 100, 41], ⟨39, true, (437541/1000000)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (437541/1000000)⟩, ⟨24, true, (41201/125000)⟩, ⟨124, true, (71623/100000)⟩, ⟨89, true, (357829/500000)⟩, ⟨249, true, (28347/62500)⟩, ⟨289, true, (90947/200000)⟩, ⟨259, true, (262279/1000000)⟩, ⟨237, true, (153889/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [46, 101, 18], ⟨49, true, (53427/125000)⟩⟩, ⟨.polynomial 58, [104, 17, 12], ⟨17, true, (297843/1000000)⟩⟩, ⟨.polynomial 59, [105, 22, 45], ⟨18, true, (392279/1000000)⟩⟩, ⟨.polynomial 60, [10, 101, 94], ⟨235, true, (339889/1000000)⟩⟩, ⟨.polynomial 61, [103, 102, 18], ⟨245, true, (150759/500000)⟩⟩, ⟨.polynomial 1, [102, 24, 48], ⟨128, true, (424937/1000000)⟩⟩, ⟨.polynomial 64, [97, 95, 34], ⟨359, true, (5348/15625)⟩⟩, ⟨.polynomial 65, [24, 96, 89], ⟨389, true, (75451/250000)⟩⟩]
def state31 : List Endpoint := [⟨389, true, (75451/250000)⟩, ⟨359, true, (5348/15625)⟩, ⟨128, true, (424937/1000000)⟩, ⟨245, true, (150759/500000)⟩, ⟨235, true, (339889/1000000)⟩, ⟨18, true, (392279/1000000)⟩, ⟨17, true, (297843/1000000)⟩, ⟨49, true, (53427/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨389, true, (75451/250000)⟩, ⟨359, true, (5348/15625)⟩, ⟨128, true, (424937/1000000)⟩, ⟨245, true, (150759/500000)⟩, ⟨235, true, (339889/1000000)⟩, ⟨18, true, (392279/1000000)⟩, ⟨17, true, (297843/1000000)⟩, ⟨49, true, (53427/125000)⟩, ⟨39, true, (437541/1000000)⟩, ⟨24, true, (41201/125000)⟩, ⟨124, true, (71623/100000)⟩, ⟨89, true, (357829/500000)⟩, ⟨249, true, (28347/62500)⟩, ⟨289, true, (90947/200000)⟩, ⟨259, true, (262279/1000000)⟩, ⟨37, true, (100271/500000)⟩, ⟨367, true, (141833/1000000)⟩, ⟨478, true, (777/6250)⟩, ⟨127, true, (347363/1000000)⟩, ⟨27, true, (17951/125000)⟩, ⟨457, true, (57759/500000)⟩, ⟨378, true, (28951/250000)⟩, ⟨467, true, (6657/62500)⟩, ⟨246, true, (366869/1000000)⟩, ⟨689, true, (91813/250000)⟩, ⟨678, true, (106833/1000000)⟩, ⟨356, true, (390401/1000000)⟩, ⟨489, true, (152257/1000000)⟩, ⟨248, true, (74149/500000)⟩, ⟨189, true, (329643/1000000)⟩, ⟨125, true, (428249/1000000)⟩, ⟨123, true, (17859/50000)⟩, ⟨59, true, (43937/125000)⟩, ⟨14, true, (99573/250000)⟩, ⟨38, true, (59743/500000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 30, 31, 32, 33, 35, 38, 40, 41, 42, 43, 44, 45, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 75, [22, 17, 25], ⟨468, true, (67533/200000)⟩⟩, ⟨.polynomial 2, [86, 33, 84, 83, 54], ⟨25, true, (242431/1000000)⟩⟩, ⟨.polynomial 3, [87, 13, 85, 36, 55], ⟨28, true, (4847/40000)⟩⟩, ⟨.polynomial 4, [85, 80, 11, 83, 51], ⟨36, true, (1241/8000)⟩⟩, ⟨.polynomial 67, [35, 32, 80, 14, 46], ⟨234, true, (146321/1000000)⟩⟩, ⟨.polynomial 76, [0, 77, 36, 17, 51], ⟨239, true, (116671/500000)⟩⟩, ⟨.polynomial 81, [15, 70, 39, 9, 52], ⟨45, true, (187759/1000000)⟩⟩, ⟨.polynomial 6, [40, 82, 88, 17, 64], ⟨147, true, (20659/125000)⟩⟩]
def state32 : List Endpoint := [⟨147, true, (20659/125000)⟩, ⟨45, true, (187759/1000000)⟩, ⟨239, true, (116671/500000)⟩, ⟨234, true, (146321/1000000)⟩, ⟨36, true, (1241/8000)⟩, ⟨28, true, (4847/40000)⟩, ⟨25, true, (242431/1000000)⟩, ⟨468, true, (67533/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 7, [18, 74, 81, 78, 55], ⟨146, true, (35083/200000)⟩⟩, ⟨.polynomial 9, [40, 70, 81, 77, 53], ⟨139, true, (58719/250000)⟩⟩, ⟨.polynomial 10, [20, 71, 82, 74, 54], ⟨149, true, (125507/1000000)⟩⟩, ⟨.polynomial 12, [8, 11, 22, 87, 51], ⟨38, true, (119889/1000000)⟩⟩, ⟨.polynomial 14, [17, 70, 23, 71, 48], ⟨78, true, (83867/500000)⟩⟩, ⟨.polynomial 15, [89, 42, 15, 13, 53], ⟨138, true, (46183/250000)⟩⟩, ⟨.polynomial 16, [46, 41, 25, 76, 65], ⟨589, true, (919/6250)⟩⟩, ⟨.polynomial 17, [74, 22, 73, 48, 44, 96, 67], ⟨179, true, (144557/1000000)⟩⟩]
def state33 : List Endpoint := [⟨179, true, (144557/1000000)⟩, ⟨589, true, (919/6250)⟩, ⟨138, true, (46183/250000)⟩, ⟨78, true, (83867/500000)⟩, ⟨38, true, (119889/1000000)⟩, ⟨149, true, (125507/1000000)⟩, ⟨139, true, (58719/250000)⟩, ⟨146, true, (35083/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [47, 96, 82, 14, 89, 98, 66], ⟨236, true, (85719/500000)⟩⟩, ⟨.polynomial 20, [20, 96, 81, 101, 27, 97, 61], ⟨46, true, (32507/250000)⟩⟩, ⟨.polynomial 21, [21, 24, 82, 37, 48, 99, 64], ⟨57, true, (170747/1000000)⟩⟩, ⟨.polynomial 69, [87, 96, 85, 51, 45, 97, 72], ⟨156, true, (148281/1000000)⟩⟩, ⟨.polynomial 77, [13, 91, 82, 104, 52, 43, 71], ⟨256, true, (2967/15625)⟩⟩, ⟨.polynomial 22, [101, 11, 98, 89, 53, 87, 75], ⟨569, true, (165733/1000000)⟩⟩, ⟨.polynomial 23, [7, 103, 33, 42, 54, 39, 71], ⟨479, true, (160219/1000000)⟩⟩, ⟨.polynomial 78, [54, 40, 9, 98, 99, 15, 65], ⟨347, true, (18833/200000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (18833/200000)⟩, ⟨479, true, (160219/1000000)⟩, ⟨569, true, (165733/1000000)⟩, ⟨256, true, (2967/15625)⟩, ⟨156, true, (148281/1000000)⟩, ⟨57, true, (170747/1000000)⟩, ⟨46, true, (32507/250000)⟩, ⟨236, true, (85719/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [12, 84, 24, 103, 35, 90, 77], ⟨168, true, (128309/1000000)⟩⟩, ⟨.polynomial 79, [56, 49, 11, 96, 101, 85, 67], ⟨369, true, (192117/1000000)⟩⟩, ⟨.polynomial 80, [19, 84, 88, 13, 58, 43, 77], ⟨578, true, (93997/1000000)⟩⟩, ⟨.polynomial 27, [22, 86, 37, 48, 58, 44, 66], ⟨278, true, (40541/250000)⟩⟩, ⟨.polynomial 29, [24, 107, 94], ⟨13, true, (2729/8000)⟩⟩, ⟨.polynomial 30, [25, 106, 3], ⟨39, true, (220121/500000)⟩⟩, ⟨.polynomial 31, [12, 109, 21], ⟨14, true, (398443/1000000)⟩⟩, ⟨.polynomial 33, [112, 18, 48], ⟨48, true, (192527/500000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (192527/500000)⟩, ⟨14, true, (398443/1000000)⟩, ⟨39, true, (220121/500000)⟩, ⟨13, true, (2729/8000)⟩, ⟨278, true, (40541/250000)⟩, ⟨578, true, (93997/1000000)⟩, ⟨369, true, (192117/1000000)⟩, ⟨168, true, (128309/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [112, 111, 12], ⟨15, true, (334281/1000000)⟩⟩, ⟨.polynomial 35, [113, 110, 11], ⟨59, true, (351733/1000000)⟩⟩, ⟨.polynomial 36, [15, 21, 7], ⟨58, true, (216239/500000)⟩⟩, ⟨.polynomial 37, [18, 108, 101], ⟨123, true, (178719/500000)⟩⟩, ⟨.polynomial 72, [15, 109, 16], ⟨125, true, (431169/1000000)⟩⟩, ⟨.polynomial 73, [111, 9, 10], ⟨258, true, (349161/1000000)⟩⟩, ⟨.polynomial 38, [14, 103, 15], ⟨349, true, (43423/125000)⟩⟩, ⟨.polynomial 39, [31, 56, 98], ⟨148, true, (5978/15625)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (5978/15625)⟩, ⟨349, true, (43423/125000)⟩, ⟨258, true, (349161/1000000)⟩, ⟨125, true, (431169/1000000)⟩, ⟨123, true, (178719/500000)⟩, ⟨58, true, (216239/500000)⟩, ⟨59, true, (351733/1000000)⟩, ⟨15, true, (334281/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [99, 24, 98], ⟨189, true, (330557/1000000)⟩⟩, ⟨.polynomial 41, [9, 98], ⟨248, true, (148997/1000000)⟩⟩, ⟨.polynomial 74, [60, 83], ⟨279, true, (93421/500000)⟩⟩, ⟨.polynomial 46, [3, 79], ⟨489, true, (38213/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [101, 119, 125, 63, 13, 54], ⟨147, true, (33059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [102, 120, 126, 64, 12, 8, 109], ⟨157, true, (20551/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [103, 121, 127, 65, 12, 60, 108], ⟨579, true, (15647/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [103, 118, 124, 131, 129, 51, 48], ⟨356, true, (391719/1000000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (391719/1000000)⟩, ⟨579, true, (15647/100000)⟩, ⟨157, true, (20551/100000)⟩, ⟨147, true, (33059/200000)⟩, ⟨489, true, (38213/250000)⟩, ⟨279, true, (93421/500000)⟩, ⟨248, true, (148997/1000000)⟩, ⟨189, true, (330557/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨356, true, (391719/1000000)⟩, ⟨579, true, (15647/100000)⟩, ⟨157, true, (20551/100000)⟩, ⟨147, true, (33059/200000)⟩, ⟨489, true, (38213/250000)⟩, ⟨279, true, (93421/500000)⟩, ⟨248, true, (148997/1000000)⟩, ⟨189, true, (330557/1000000)⟩, ⟨349, true, (43423/125000)⟩, ⟨258, true, (349161/1000000)⟩, ⟨125, true, (431169/1000000)⟩, ⟨123, true, (178719/500000)⟩, ⟨58, true, (216239/500000)⟩, ⟨59, true, (351733/1000000)⟩, ⟨14, true, (398443/1000000)⟩, ⟨39, true, (220121/500000)⟩, ⟨13, true, (2729/8000)⟩, ⟨278, true, (40541/250000)⟩, ⟨578, true, (93997/1000000)⟩, ⟨369, true, (192117/1000000)⟩, ⟨168, true, (128309/1000000)⟩, ⟨347, true, (18833/200000)⟩, ⟨479, true, (160219/1000000)⟩, ⟨569, true, (165733/1000000)⟩, ⟨156, true, (148281/1000000)⟩, ⟨46, true, (32507/250000)⟩, ⟨236, true, (85719/500000)⟩, ⟨179, true, (144557/1000000)⟩, ⟨138, true, (46183/250000)⟩, ⟨78, true, (83867/500000)⟩, ⟨38, true, (119889/1000000)⟩, ⟨149, true, (125507/1000000)⟩, ⟨146, true, (35083/200000)⟩, ⟨45, true, (187759/1000000)⟩, ⟨239, true, (116671/500000)⟩, ⟨36, true, (1241/8000)⟩, ⟨28, true, (4847/40000)⟩, ⟨468, true, (67533/200000)⟩, ⟨389, true, (75451/250000)⟩, ⟨245, true, (150759/500000)⟩, ⟨24, true, (41201/125000)⟩, ⟨124, true, (71623/100000)⟩, ⟨89, true, (357829/500000)⟩, ⟨249, true, (28347/62500)⟩, ⟨289, true, (90947/200000)⟩, ⟨37, true, (100271/500000)⟩, ⟨367, true, (141833/1000000)⟩, ⟨457, true, (57759/500000)⟩, ⟨378, true, (28951/250000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 37, 39, 41, 42, 44, 45, 47, 48, 51, 57, 58, 59, 60, 61, 63, 64, 68, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [70, 85, 91, 98, 33, 39, 76], ⟨456, true, (76539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [70, 22, 96, 46, 95, 1, 0], ⟨567, true, (142023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 82, 95, 37, 31, 50, 75], ⟨678, true, (106949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 83, 96, 38, 45, 41, 10], ⟨689, true, (367849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 28, 97, 98, 44, 43, 45], ⟨246, true, (5738/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 29, 98, 99, 100, 52, 8], ⟨467, true, (106559/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [68, 29, 97, 100, 102, 21], ⟨36, true, (155529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [69, 30, 98, 101, 19, 49], ⟨68, true, (171801/1000000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (171801/1000000)⟩, ⟨36, true, (155529/1000000)⟩, ⟨467, true, (106559/1000000)⟩, ⟨246, true, (5738/15625)⟩, ⟨689, true, (367849/1000000)⟩, ⟨678, true, (106949/1000000)⟩, ⟨567, true, (142023/1000000)⟩, ⟨456, true, (76539/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [70, 31, 99, 102, 44, 17, 52], ⟨268, true, (102601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 89, 96, 35, 52, 17, 40], ⟨469, true, (25647/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 32, 15, 99, 100, 93, 48], ⟨378, true, (11583/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [68, 29, 28, 99, 109, 105, 3], ⟨67, true, (2041/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 86, 97, 99, 102, 40, 50], ⟨368, true, (76061/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 85, 18, 30, 52, 90, 89], ⟨457, true, (14443/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [66, 36, 93, 35, 113, 54, 111], ⟨27, true, (35981/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 37, 94, 36, 26, 56, 101], ⟨127, true, (347591/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (347591/1000000)⟩, ⟨27, true, (35981/250000)⟩, ⟨457, true, (14443/125000)⟩, ⟨368, true, (76061/500000)⟩, ⟨67, true, (2041/20000)⟩, ⟨378, true, (11583/100000)⟩, ⟨469, true, (25647/125000)⟩, ⟨268, true, (102601/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 38, 95, 37, 96, 48, 90], ⟨167, true, (25719/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 15, 63, 98, 100, 94, 54], ⟨478, true, (62313/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 91, 36, 20, 18, 98, 5], ⟨367, true, (35539/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [69, 91, 46, 92, 35, 49, 34], ⟨37, true, (100941/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [70, 92, 47, 93, 31, 110, 54], ⟨237, true, (154281/1000000)⟩⟩, ⟨.polynomial 48, [34, 91], ⟨259, true, (32807/125000)⟩⟩, ⟨.polynomial 49, [64, 92], ⟨289, true, (455311/1000000)⟩⟩, ⟨.polynomial 51, [64, 78], ⟨249, true, (14183/31250)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (14183/31250)⟩, ⟨289, true, (455311/1000000)⟩, ⟨259, true, (32807/125000)⟩, ⟨237, true, (154281/1000000)⟩, ⟨37, true, (100941/500000)⟩, ⟨367, true, (35539/250000)⟩, ⟨478, true, (62313/500000)⟩, ⟨167, true, (25719/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨249, true, (14183/31250)⟩, ⟨289, true, (455311/1000000)⟩, ⟨259, true, (32807/125000)⟩, ⟨237, true, (154281/1000000)⟩, ⟨37, true, (100941/500000)⟩, ⟨367, true, (35539/250000)⟩, ⟨478, true, (62313/500000)⟩, ⟨167, true, (25719/250000)⟩, ⟨127, true, (347591/1000000)⟩, ⟨27, true, (35981/250000)⟩, ⟨457, true, (14443/125000)⟩, ⟨67, true, (2041/20000)⟩, ⟨378, true, (11583/100000)⟩, ⟨469, true, (25647/125000)⟩, ⟨268, true, (102601/500000)⟩, ⟨68, true, (171801/1000000)⟩, ⟨36, true, (155529/1000000)⟩, ⟨467, true, (106559/1000000)⟩, ⟨246, true, (5738/15625)⟩, ⟨689, true, (367849/1000000)⟩, ⟨678, true, (106949/1000000)⟩, ⟨356, true, (391719/1000000)⟩, ⟨579, true, (15647/100000)⟩, ⟨489, true, (38213/250000)⟩, ⟨248, true, (148997/1000000)⟩, ⟨189, true, (330557/1000000)⟩, ⟨125, true, (431169/1000000)⟩, ⟨123, true, (178719/500000)⟩, ⟨59, true, (351733/1000000)⟩, ⟨14, true, (398443/1000000)⟩, ⟨369, true, (192117/1000000)⟩, ⟨168, true, (128309/1000000)⟩, ⟨46, true, (32507/250000)⟩, ⟨38, true, (119889/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 30, 31, 34, 35, 37, 38, 43, 44, 49, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [11, 20], ⟨89, true, (715849/1000000)⟩⟩, ⟨.polynomial 53, [18, 8], ⟨124, true, (143257/200000)⟩⟩, ⟨.polynomial 54, [11, 82, 76], ⟨24, true, (82481/250000)⟩⟩, ⟨.polynomial 55, [19, 79, 33], ⟨39, true, (220323/500000)⟩⟩, ⟨.polynomial 56, [36, 80, 17], ⟨49, true, (107051/250000)⟩⟩, ⟨.polynomial 58, [83, 16, 12], ⟨17, true, (148963/500000)⟩⟩, ⟨.polynomial 59, [84, 21, 37], ⟨18, true, (39311/100000)⟩⟩, ⟨.polynomial 60, [10, 80, 73], ⟨235, true, (340281/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (340281/1000000)⟩, ⟨18, true, (39311/100000)⟩, ⟨17, true, (148963/500000)⟩, ⟨49, true, (107051/250000)⟩, ⟨39, true, (220323/500000)⟩, ⟨24, true, (82481/250000)⟩, ⟨124, true, (143257/200000)⟩, ⟨89, true, (715849/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 61, [82, 81, 18], ⟨245, true, (37693/125000)⟩⟩, ⟨.polynomial 1, [81, 23, 40], ⟨128, true, (426511/1000000)⟩⟩, ⟨.polynomial 64, [76, 74, 32], ⟨359, true, (34247/100000)⟩⟩, ⟨.polynomial 65, [23, 75, 68], ⟨389, true, (30183/100000)⟩⟩, ⟨.polynomial 75, [29, 18, 32], ⟨468, true, (169067/500000)⟩⟩, ⟨.polynomial 2, [97, 41, 95, 94, 65], ⟨25, true, (242457/1000000)⟩⟩, ⟨.polynomial 3, [98, 13, 96, 47, 66], ⟨28, true, (121333/1000000)⟩⟩, ⟨.polynomial 4, [96, 91, 11, 94, 62], ⟨36, true, (155589/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (155589/1000000)⟩, ⟨28, true, (121333/1000000)⟩, ⟨25, true, (242457/1000000)⟩, ⟨468, true, (169067/500000)⟩, ⟨389, true, (30183/100000)⟩, ⟨359, true, (34247/100000)⟩, ⟨128, true, (426511/1000000)⟩, ⟨245, true, (37693/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [43, 40, 91, 14, 57], ⟨234, true, (3667/25000)⟩⟩, ⟨.polynomial 76, [0, 88, 44, 17, 62], ⟨239, true, (233717/1000000)⟩⟩, ⟨.polynomial 82, [15, 79, 13, 9, 62], ⟨45, true, (37577/200000)⟩⟩, ⟨.polynomial 6, [48, 93, 99, 17, 75], ⟨147, true, (165303/1000000)⟩⟩, ⟨.polynomial 7, [18, 85, 92, 89, 66], ⟨146, true, (175423/1000000)⟩⟩, ⟨.polynomial 9, [48, 81, 92, 88, 64], ⟨139, true, (117453/500000)⟩⟩, ⟨.polynomial 10, [20, 82, 93, 85, 65], ⟨149, true, (62757/500000)⟩⟩, ⟨.polynomial 12, [8, 11, 22, 98, 62], ⟨38, true, (3749/31250)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (3749/31250)⟩, ⟨149, true, (62757/500000)⟩, ⟨139, true, (117453/500000)⟩, ⟨146, true, (175423/1000000)⟩, ⟨147, true, (165303/1000000)⟩, ⟨45, true, (37577/200000)⟩, ⟨239, true, (233717/1000000)⟩, ⟨234, true, (3667/25000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 14, [17, 81, 23, 82, 59], ⟨78, true, (167889/1000000)⟩⟩, ⟨.polynomial 15, [100, 50, 15, 13, 64], ⟨138, true, (46349/250000)⟩⟩, ⟨.polynomial 16, [54, 49, 25, 87, 76], ⟨589, true, (73681/500000)⟩⟩, ⟨.polynomial 17, [85, 22, 84, 56, 52, 107, 78], ⟨179, true, (144789/1000000)⟩⟩, ⟨.polynomial 18, [55, 107, 93, 14, 100, 109, 77], ⟨236, true, (171479/1000000)⟩⟩, ⟨.polynomial 20, [20, 107, 92, 112, 27, 108, 72], ⟨46, true, (65019/500000)⟩⟩, ⟨.polynomial 21, [21, 24, 93, 39, 56, 110, 75], ⟨57, true, (34229/200000)⟩⟩, ⟨.polynomial 69, [98, 107, 96, 59, 52, 108, 83], ⟨156, true, (148457/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (148457/1000000)⟩, ⟨57, true, (34229/200000)⟩, ⟨46, true, (65019/500000)⟩, ⟨236, true, (171479/1000000)⟩, ⟨179, true, (144789/1000000)⟩, ⟨589, true, (73681/500000)⟩, ⟨138, true, (46349/250000)⟩, ⟨78, true, (167889/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 77, [13, 102, 93, 115, 60, 50, 82], ⟨256, true, (38033/200000)⟩⟩, ⟨.polynomial 22, [112, 11, 109, 100, 61, 98, 86], ⟨569, true, (165771/1000000)⟩⟩, ⟨.polynomial 23, [7, 114, 33, 44, 62, 40, 82], ⟨479, true, (160457/1000000)⟩⟩, ⟨.polynomial 78, [62, 41, 9, 109, 110, 15, 76], ⟨347, true, (94417/1000000)⟩⟩, ⟨.polynomial 24, [12, 95, 24, 114, 35, 101, 88], ⟨168, true, (64171/500000)⟩⟩, ⟨.polynomial 79, [64, 56, 11, 107, 112, 96, 78], ⟨369, true, (192569/1000000)⟩⟩, ⟨.polynomial 80, [19, 95, 99, 13, 66, 44, 88], ⟨578, true, (94197/1000000)⟩⟩, ⟨.polynomial 27, [22, 97, 37, 51, 66, 45, 77], ⟨278, true, (81197/500000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (81197/500000)⟩, ⟨578, true, (94197/1000000)⟩, ⟨369, true, (192569/1000000)⟩, ⟨168, true, (64171/500000)⟩, ⟨347, true, (94417/1000000)⟩, ⟨479, true, (160457/1000000)⟩, ⟨569, true, (165771/1000000)⟩, ⟨256, true, (38033/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨278, true, (81197/500000)⟩, ⟨578, true, (94197/1000000)⟩, ⟨369, true, (192569/1000000)⟩, ⟨168, true, (64171/500000)⟩, ⟨347, true, (94417/1000000)⟩, ⟨479, true, (160457/1000000)⟩, ⟨569, true, (165771/1000000)⟩, ⟨256, true, (38033/200000)⟩, ⟨156, true, (148457/1000000)⟩, ⟨57, true, (34229/200000)⟩, ⟨46, true, (65019/500000)⟩, ⟨236, true, (171479/1000000)⟩, ⟨179, true, (144789/1000000)⟩, ⟨138, true, (46349/250000)⟩, ⟨78, true, (167889/1000000)⟩, ⟨38, true, (3749/31250)⟩, ⟨149, true, (62757/500000)⟩, ⟨146, true, (175423/1000000)⟩, ⟨147, true, (165303/1000000)⟩, ⟨45, true, (37577/200000)⟩, ⟨239, true, (233717/1000000)⟩, ⟨36, true, (155589/1000000)⟩, ⟨28, true, (121333/1000000)⟩, ⟨468, true, (169067/500000)⟩, ⟨389, true, (30183/100000)⟩, ⟨359, true, (34247/100000)⟩, ⟨245, true, (37693/125000)⟩, ⟨235, true, (340281/1000000)⟩, ⟨24, true, (82481/250000)⟩, ⟨124, true, (143257/200000)⟩, ⟨89, true, (715849/1000000)⟩, ⟨249, true, (14183/31250)⟩, ⟨289, true, (455311/1000000)⟩, ⟨259, true, (32807/125000)⟩, ⟨37, true, (100941/500000)⟩, ⟨367, true, (35539/250000)⟩, ⟨478, true, (62313/500000)⟩, ⟨127, true, (347591/1000000)⟩, ⟨27, true, (35981/250000)⟩, ⟨457, true, (14443/125000)⟩, ⟨378, true, (11583/100000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [21, 85, 72], ⟨13, true, (341589/1000000)⟩⟩, ⟨.polynomial 30, [22, 84, 3], ⟨39, true, (220579/500000)⟩⟩, ⟨.polynomial 31, [12, 87, 19], ⟨14, true, (398461/1000000)⟩⟩, ⟨.polynomial 33, [90, 17, 39], ⟨48, true, (77103/200000)⟩⟩, ⟨.polynomial 34, [90, 89, 12], ⟨15, true, (334457/1000000)⟩⟩, ⟨.polynomial 35, [91, 88, 11], ⟨59, true, (351771/1000000)⟩⟩, ⟨.polynomial 36, [15, 20, 7], ⟨58, true, (433231/1000000)⟩⟩, ⟨.polynomial 37, [18, 86, 79], ⟨123, true, (357479/1000000)⟩⟩]
def state46 : List Endpoint := [⟨123, true, (357479/1000000)⟩, ⟨58, true, (433231/1000000)⟩, ⟨59, true, (351771/1000000)⟩, ⟨15, true, (334457/1000000)⟩, ⟨48, true, (77103/200000)⟩, ⟨14, true, (398461/1000000)⟩, ⟨39, true, (220579/500000)⟩, ⟨13, true, (341589/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [15, 87, 16], ⟨125, true, (215811/500000)⟩⟩, ⟨.polynomial 73, [89, 9, 10], ⟨258, true, (349591/1000000)⟩⟩, ⟨.polynomial 38, [14, 81, 15], ⟨349, true, (173937/500000)⟩⟩, ⟨.polynomial 39, [29, 47, 76], ⟨148, true, (382929/1000000)⟩⟩, ⟨.polynomial 40, [77, 24, 76], ⟨189, true, (330789/1000000)⟩⟩, ⟨.polynomial 41, [9, 76], ⟨248, true, (5967/40000)⟩⟩, ⟨.polynomial 74, [51, 61], ⟨279, true, (46741/250000)⟩⟩, ⟨.polynomial 46, [3, 57], ⟨489, true, (152987/1000000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (152987/1000000)⟩, ⟨279, true, (46741/250000)⟩, ⟨248, true, (5967/40000)⟩, ⟨189, true, (330789/1000000)⟩, ⟨148, true, (382929/1000000)⟩, ⟨349, true, (173937/500000)⟩, ⟨258, true, (349591/1000000)⟩, ⟨125, true, (215811/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [79, 97, 103, 54, 13, 45], ⟨147, true, (82653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [80, 98, 104, 55, 12, 8, 87], ⟨157, true, (205603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [81, 99, 105, 56, 12, 51, 86], ⟨579, true, (156501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 96, 102, 109, 107, 46, 44], ⟨356, true, (78399/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [82, 97, 103, 110, 39, 46, 88], ⟨456, true, (38277/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [82, 25, 108, 55, 107, 1, 0], ⟨567, true, (142161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 94, 107, 43, 36, 62, 87], ⟨678, true, (4279/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 95, 108, 44, 53, 47, 10], ⟨689, true, (367969/1000000)⟩⟩]
def state48 : List Endpoint := [⟨689, true, (367969/1000000)⟩, ⟨678, true, (4279/40000)⟩, ⟨567, true, (142161/1000000)⟩, ⟨456, true, (38277/250000)⟩, ⟨356, true, (78399/200000)⟩, ⟨579, true, (156501/1000000)⟩, ⟨157, true, (205603/1000000)⟩, ⟨147, true, (82653/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [80, 32, 109, 110, 52, 50, 53], ⟨246, true, (45917/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [81, 33, 110, 111, 112, 64, 8], ⟨467, true, (26641/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [80, 32, 109, 112, 114, 24], ⟨36, true, (77833/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [81, 33, 110, 113, 20, 57], ⟨68, true, (171943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [82, 34, 111, 114, 50, 18, 60], ⟨268, true, (205463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 101, 108, 40, 60, 18, 45], ⟨469, true, (12831/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 35, 15, 111, 112, 105, 54], ⟨378, true, (115833/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [80, 32, 31, 111, 121, 117, 3], ⟨67, true, (102067/1000000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (102067/1000000)⟩, ⟨378, true, (115833/1000000)⟩, ⟨469, true, (12831/62500)⟩, ⟨268, true, (205463/1000000)⟩, ⟨68, true, (171943/1000000)⟩, ⟨36, true, (77833/500000)⟩, ⟨467, true, (26641/250000)⟩, ⟨246, true, (45917/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [79, 98, 109, 111, 114, 45, 56], ⟨368, true, (76129/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 97, 18, 33, 59, 102, 101], ⟨457, true, (57773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [78, 39, 105, 38, 125, 62, 123], ⟨27, true, (72011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [79, 40, 106, 39, 27, 64, 113], ⟨127, true, (34763/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [80, 41, 107, 40, 108, 53, 102], ⟨167, true, (102877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [78, 15, 72, 110, 112, 106, 60], ⟨478, true, (124687/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [81, 103, 39, 20, 18, 110, 5], ⟨367, true, (142229/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [81, 103, 51, 104, 38, 54, 37], ⟨37, true, (101073/500000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (101073/500000)⟩, ⟨367, true, (142229/1000000)⟩, ⟨478, true, (124687/1000000)⟩, ⟨167, true, (102877/1000000)⟩, ⟨127, true, (34763/100000)⟩, ⟨27, true, (72011/500000)⟩, ⟨457, true, (57773/500000)⟩, ⟨368, true, (76129/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨37, true, (101073/500000)⟩, ⟨367, true, (142229/1000000)⟩, ⟨478, true, (124687/1000000)⟩, ⟨167, true, (102877/1000000)⟩, ⟨127, true, (34763/100000)⟩, ⟨27, true, (72011/500000)⟩, ⟨457, true, (57773/500000)⟩, ⟨67, true, (102067/1000000)⟩, ⟨378, true, (115833/1000000)⟩, ⟨469, true, (12831/62500)⟩, ⟨268, true, (205463/1000000)⟩, ⟨68, true, (171943/1000000)⟩, ⟨36, true, (77833/500000)⟩, ⟨467, true, (26641/250000)⟩, ⟨246, true, (45917/125000)⟩, ⟨689, true, (367969/1000000)⟩, ⟨678, true, (4279/40000)⟩, ⟨356, true, (78399/200000)⟩, ⟨579, true, (156501/1000000)⟩, ⟨147, true, (82653/500000)⟩, ⟨489, true, (152987/1000000)⟩, ⟨248, true, (5967/40000)⟩, ⟨189, true, (330789/1000000)⟩, ⟨125, true, (215811/500000)⟩, ⟨123, true, (357479/1000000)⟩, ⟨59, true, (351771/1000000)⟩, ⟨14, true, (398461/1000000)⟩, ⟨369, true, (192569/1000000)⟩, ⟨168, true, (64171/500000)⟩, ⟨46, true, (65019/500000)⟩, ⟨179, true, (144789/1000000)⟩, ⟨38, true, (3749/31250)⟩, ⟨149, true, (62757/500000)⟩, ⟨239, true, (233717/1000000)⟩, ⟨124, true, (143257/200000)⟩, ⟨89, true, (715849/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 26, 27, 31, 32, 34, 37, 42, 43, 50, 52, 55, 56, 60, 69, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [37, 59, 30, 60, 24, 77, 33], ⟨237, true, (19293/125000)⟩⟩, ⟨.polynomial 48, [26, 58], ⟨259, true, (65621/250000)⟩⟩, ⟨.polynomial 49, [37, 59], ⟨289, true, (56929/125000)⟩⟩, ⟨.polynomial 51, [37, 45], ⟨249, true, (453891/1000000)⟩⟩, ⟨.polynomial 52, [11, 20], ⟨89, true, (178973/250000)⟩⟩, ⟨.polynomial 53, [18, 8], ⟨124, true, (716291/1000000)⟩⟩, ⟨.polynomial 54, [11, 88, 82], ⟨24, true, (165011/500000)⟩⟩, ⟨.polynomial 55, [19, 85, 34], ⟨39, true, (88247/200000)⟩⟩]
def state51 : List Endpoint := [⟨39, true, (88247/200000)⟩, ⟨24, true, (165011/500000)⟩, ⟨124, true, (716291/1000000)⟩, ⟨89, true, (178973/250000)⟩, ⟨249, true, (453891/1000000)⟩, ⟨289, true, (56929/125000)⟩, ⟨259, true, (65621/250000)⟩, ⟨237, true, (19293/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [37, 86, 17], ⟨49, true, (214167/500000)⟩⟩, ⟨.polynomial 58, [89, 16, 12], ⟨17, true, (37243/125000)⟩⟩, ⟨.polynomial 59, [90, 21, 38], ⟨18, true, (78657/200000)⟩⟩, ⟨.polynomial 60, [10, 86, 79], ⟨235, true, (42543/125000)⟩⟩, ⟨.polynomial 61, [88, 87, 18], ⟨245, true, (150773/500000)⟩⟩, ⟨.polynomial 1, [87, 23, 41], ⟨128, true, (85361/200000)⟩⟩, ⟨.polynomial 64, [82, 80, 32], ⟨359, true, (342501/1000000)⟩⟩, ⟨.polynomial 65, [23, 81, 74], ⟨389, true, (301833/1000000)⟩⟩]
def state52 : List Endpoint := [⟨389, true, (301833/1000000)⟩, ⟨359, true, (342501/1000000)⟩, ⟨128, true, (85361/200000)⟩, ⟨245, true, (150773/500000)⟩, ⟨235, true, (42543/125000)⟩, ⟨18, true, (78657/200000)⟩, ⟨17, true, (37243/125000)⟩, ⟨49, true, (214167/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [35, 18, 76], ⟨148, true, (382993/1000000)⟩⟩, ⟨.polynomial 75, [30, 19, 33], ⟨468, true, (169113/500000)⟩⟩, ⟨.polynomial 2, [104, 43, 102, 101, 72], ⟨25, true, (121231/500000)⟩⟩, ⟨.polynomial 3, [105, 14, 103, 50, 73], ⟨28, true, (24273/200000)⟩⟩, ⟨.polynomial 4, [103, 98, 12, 101, 69], ⟨36, true, (77839/500000)⟩⟩, ⟨.polynomial 67, [45, 42, 98, 15, 64], ⟨234, true, (73383/500000)⟩⟩, ⟨.polynomial 76, [0, 95, 46, 18, 69], ⟨239, true, (11689/50000)⟩⟩, ⟨.polynomial 82, [16, 86, 14, 10, 69], ⟨45, true, (187943/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (187943/1000000)⟩, ⟨239, true, (11689/50000)⟩, ⟨234, true, (73383/500000)⟩, ⟨36, true, (77839/500000)⟩, ⟨28, true, (24273/200000)⟩, ⟨25, true, (121231/500000)⟩, ⟨468, true, (169113/500000)⟩, ⟨148, true, (382993/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 7, [18, 91, 98, 95, 72], ⟨146, true, (2741/15625)⟩⟩, ⟨.polynomial 9, [49, 87, 98, 94, 70], ⟨139, true, (23491/100000)⟩⟩, ⟨.polynomial 12, [6, 10, 21, 103, 67], ⟨38, true, (23997/200000)⟩⟩, ⟨.polynomial 14, [16, 86, 22, 87, 64], ⟨78, true, (83961/500000)⟩⟩, ⟨.polynomial 15, [105, 50, 14, 12, 69], ⟨138, true, (7421/40000)⟩⟩, ⟨.polynomial 16, [54, 49, 24, 92, 81], ⟨589, true, (18429/125000)⟩⟩, ⟨.polynomial 17, [90, 21, 89, 56, 52, 112, 83], ⟨179, true, (144837/1000000)⟩⟩, ⟨.polynomial 18, [55, 112, 98, 12, 105, 114, 82], ⟨236, true, (85743/500000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (85743/500000)⟩, ⟨179, true, (144837/1000000)⟩, ⟨589, true, (18429/125000)⟩, ⟨138, true, (7421/40000)⟩, ⟨78, true, (83961/500000)⟩, ⟨38, true, (23997/200000)⟩, ⟨139, true, (23491/100000)⟩, ⟨146, true, (2741/15625)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 20, [19, 112, 97, 117, 26, 113, 77], ⟨46, true, (130039/1000000)⟩⟩, ⟨.polynomial 21, [20, 23, 98, 38, 56, 115, 80], ⟨57, true, (34243/200000)⟩⟩, ⟨.polynomial 69, [103, 112, 101, 59, 51, 113, 88], ⟨156, true, (37123/250000)⟩⟩, ⟨.polynomial 77, [11, 107, 98, 120, 60, 49, 87], ⟨256, true, (190233/1000000)⟩⟩, ⟨.polynomial 22, [117, 10, 114, 105, 61, 103, 91], ⟨569, true, (165777/1000000)⟩⟩, ⟨.polynomial 23, [7, 119, 32, 43, 62, 39, 87], ⟨479, true, (160501/1000000)⟩⟩, ⟨.polynomial 78, [62, 40, 9, 114, 115, 57, 81], ⟨347, true, (18893/200000)⟩⟩, ⟨.polynomial 24, [12, 100, 23, 119, 34, 106, 93], ⟨168, true, (2567/20000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (2567/20000)⟩, ⟨347, true, (18893/200000)⟩, ⟨479, true, (160501/1000000)⟩, ⟨569, true, (165777/1000000)⟩, ⟨256, true, (190233/1000000)⟩, ⟨156, true, (37123/250000)⟩, ⟨57, true, (34243/200000)⟩, ⟨46, true, (130039/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨168, true, (2567/20000)⟩, ⟨347, true, (18893/200000)⟩, ⟨479, true, (160501/1000000)⟩, ⟨569, true, (165777/1000000)⟩, ⟨256, true, (190233/1000000)⟩, ⟨156, true, (37123/250000)⟩, ⟨57, true, (34243/200000)⟩, ⟨46, true, (130039/1000000)⟩, ⟨236, true, (85743/500000)⟩, ⟨179, true, (144837/1000000)⟩, ⟨138, true, (7421/40000)⟩, ⟨78, true, (83961/500000)⟩, ⟨38, true, (23997/200000)⟩, ⟨146, true, (2741/15625)⟩, ⟨45, true, (187943/1000000)⟩, ⟨239, true, (11689/50000)⟩, ⟨234, true, (73383/500000)⟩, ⟨36, true, (77839/500000)⟩, ⟨28, true, (24273/200000)⟩, ⟨25, true, (121231/500000)⟩, ⟨468, true, (169113/500000)⟩, ⟨148, true, (382993/1000000)⟩, ⟨389, true, (301833/1000000)⟩, ⟨359, true, (342501/1000000)⟩, ⟨245, true, (150773/500000)⟩, ⟨235, true, (42543/125000)⟩, ⟨24, true, (165011/500000)⟩, ⟨124, true, (716291/1000000)⟩, ⟨89, true, (178973/250000)⟩, ⟨249, true, (453891/1000000)⟩, ⟨289, true, (56929/125000)⟩, ⟨259, true, (65621/250000)⟩, ⟨37, true, (101073/500000)⟩, ⟨367, true, (142229/1000000)⟩, ⟨478, true, (124687/1000000)⟩, ⟨167, true, (102877/1000000)⟩, ⟨127, true, (34763/100000)⟩, ⟨27, true, (72011/500000)⟩, ⟨457, true, (57773/500000)⟩, ⟨378, true, (115833/1000000)⟩, ⟨689, true, (367969/1000000)⟩, ⟨123, true, (357479/1000000)⟩, ⟨59, true, (351771/1000000)⟩, ⟨149, true, (62757/500000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 55, 64, 65, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 79, [41, 40, 10, 78, 83, 68, 51], ⟨369, true, (38531/200000)⟩⟩, ⟨.polynomial 80, [15, 67, 71, 12, 43, 35, 61], ⟨578, true, (94239/1000000)⟩⟩, ⟨.polynomial 27, [18, 69, 29, 41, 43, 36, 50], ⟨278, true, (162437/1000000)⟩⟩, ⟨.polynomial 29, [20, 88, 77], ⟨13, true, (170839/500000)⟩⟩, ⟨.polynomial 30, [21, 88, 3], ⟨39, true, (441333/1000000)⟩⟩, ⟨.polynomial 31, [12, 90, 18], ⟨14, true, (398463/1000000)⟩⟩, ⟨.polynomial 33, [93, 17, 40], ⟨48, true, (385609/1000000)⟩⟩, ⟨.polynomial 34, [93, 92, 12], ⟨15, true, (83623/250000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (83623/250000)⟩, ⟨48, true, (385609/1000000)⟩, ⟨14, true, (398463/1000000)⟩, ⟨39, true, (441333/1000000)⟩, ⟨13, true, (170839/500000)⟩, ⟨278, true, (162437/1000000)⟩, ⟨578, true, (94239/1000000)⟩, ⟨369, true, (38531/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [94, 92, 11], ⟨59, true, (351777/1000000)⟩⟩, ⟨.polynomial 36, [15, 20, 7], ⟨58, true, (13543/31250)⟩⟩, ⟨.polynomial 37, [18, 90, 84], ⟨123, true, (178743/500000)⟩⟩, ⟨.polynomial 72, [15, 91, 16], ⟨125, true, (17269/40000)⟩⟩, ⟨.polynomial 73, [93, 9, 10], ⟨258, true, (87419/250000)⟩⟩, ⟨.polynomial 38, [14, 86, 15], ⟨349, true, (173983/500000)⟩⟩, ⟨.polynomial 40, [81, 23, 80], ⟨189, true, (330837/1000000)⟩⟩, ⟨.polynomial 41, [8, 80], ⟨248, true, (37303/250000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (37303/250000)⟩, ⟨189, true, (330837/1000000)⟩, ⟨349, true, (173983/500000)⟩, ⟨258, true, (87419/250000)⟩, ⟨125, true, (17269/40000)⟩, ⟨123, true, (178743/500000)⟩, ⟨58, true, (13543/31250)⟩, ⟨59, true, (351777/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [52, 66], ⟨279, true, (37397/200000)⟩⟩, ⟨.polynomial 46, [38, 62], ⟨489, true, (38253/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [83, 100, 105, 55, 12, 45], ⟨147, true, (165307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [84, 101, 106, 56, 11, 7, 91], ⟨157, true, (25703/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [85, 102, 107, 57, 11, 51, 90], ⟨579, true, (78253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 99, 105, 111, 109, 46, 44], ⟨356, true, (392039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [86, 100, 106, 112, 36, 46, 92], ⟨456, true, (957/6250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [86, 24, 110, 55, 109, 1, 0], ⟨567, true, (142189/1000000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (142189/1000000)⟩, ⟨456, true, (957/6250)⟩, ⟨356, true, (392039/1000000)⟩, ⟨579, true, (78253/500000)⟩, ⟨157, true, (25703/125000)⟩, ⟨147, true, (165307/1000000)⟩, ⟨489, true, (38253/250000)⟩, ⟨279, true, (37397/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 98, 109, 41, 35, 63, 91], ⟨678, true, (5349/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [84, 30, 110, 111, 112, 63, 6], ⟨467, true, (21313/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [83, 29, 110, 112, 114, 21], ⟨36, true, (38923/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [84, 30, 111, 113, 17, 55], ⟨68, true, (171971/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [85, 31, 112, 114, 46, 15, 58], ⟨268, true, (51379/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 103, 109, 37, 58, 15, 72], ⟨469, true, (102657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 32, 13, 112, 113, 107, 52], ⟨378, true, (57917/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [83, 29, 28, 112, 121, 117, 3], ⟨67, true, (10207/100000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (10207/100000)⟩, ⟨378, true, (57917/500000)⟩, ⟨469, true, (102657/500000)⟩, ⟨268, true, (51379/250000)⟩, ⟨68, true, (171971/1000000)⟩, ⟨36, true, (38923/250000)⟩, ⟨467, true, (21313/200000)⟩, ⟨678, true, (5349/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨67, true, (10207/100000)⟩, ⟨378, true, (57917/500000)⟩, ⟨469, true, (102657/500000)⟩, ⟨268, true, (51379/250000)⟩, ⟨68, true, (171971/1000000)⟩, ⟨36, true, (38923/250000)⟩, ⟨467, true, (21313/200000)⟩, ⟨678, true, (5349/50000)⟩, ⟨567, true, (142189/1000000)⟩, ⟨356, true, (392039/1000000)⟩, ⟨579, true, (78253/500000)⟩, ⟨157, true, (25703/125000)⟩, ⟨147, true, (165307/1000000)⟩, ⟨489, true, (38253/250000)⟩, ⟨279, true, (37397/200000)⟩, ⟨248, true, (37303/250000)⟩, ⟨189, true, (330837/1000000)⟩, ⟨125, true, (17269/40000)⟩, ⟨123, true, (178743/500000)⟩, ⟨59, true, (351777/1000000)⟩, ⟨39, true, (441333/1000000)⟩, ⟨13, true, (170839/500000)⟩, ⟨278, true, (162437/1000000)⟩, ⟨578, true, (94239/1000000)⟩, ⟨369, true, (38531/200000)⟩, ⟨168, true, (2567/20000)⟩, ⟨347, true, (18893/200000)⟩, ⟨479, true, (160501/1000000)⟩, ⟨46, true, (130039/1000000)⟩, ⟨179, true, (144837/1000000)⟩, ⟨138, true, (7421/40000)⟩, ⟨38, true, (23997/200000)⟩, ⟨239, true, (11689/50000)⟩, ⟨25, true, (121231/500000)⟩, ⟨468, true, (169113/500000)⟩, ⟨389, true, (301833/1000000)⟩, ⟨245, true, (150773/500000)⟩, ⟨24, true, (165011/500000)⟩, ⟨367, true, (142229/1000000)⟩, ⟨167, true, (102877/1000000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 39, 41, 42, 44, 47, 51, 52, 54, 56, 58, 65, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [46, 62, 72, 74, 77, 30, 35], ⟨368, true, (38071/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 61, 15, 23, 37, 66, 65], ⟨457, true, (115547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [45, 29, 69, 28, 87, 39, 85], ⟨27, true, (28809/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 11, 41, 72, 74, 68, 37], ⟨478, true, (124699/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 65, 27, 15, 13, 72, 3], ⟨367, true, (71121/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [46, 65, 34, 66, 26, 36, 25], ⟨37, true, (202197/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [47, 66, 35, 67, 24, 83, 38], ⟨237, true, (77177/500000)⟩⟩, ⟨.polynomial 52, [7, 14], ⟨89, true, (7159/10000)⟩⟩]
def state60 : List Endpoint := [⟨89, true, (7159/10000)⟩, ⟨237, true, (77177/500000)⟩, ⟨37, true, (202197/1000000)⟩, ⟨367, true, (71121/500000)⟩, ⟨478, true, (124699/1000000)⟩, ⟨27, true, (28809/200000)⟩, ⟨457, true, (115547/1000000)⟩, ⟨368, true, (38071/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 53, [14, 47], ⟨124, true, (179073/250000)⟩⟩, ⟨.polynomial 54, [6, 90, 85], ⟨24, true, (66009/200000)⟩⟩, ⟨.polynomial 55, [15, 88, 34], ⟨39, true, (441347/1000000)⟩⟩, ⟨.polynomial 56, [39, 89, 13], ⟨49, true, (428353/1000000)⟩⟩, ⟨.polynomial 58, [91, 12, 51], ⟨17, true, (297947/1000000)⟩⟩, ⟨.polynomial 59, [92, 17, 38], ⟨18, true, (393321/1000000)⟩⟩, ⟨.polynomial 60, [7, 89, 83], ⟨235, true, (170177/500000)⟩⟩, ⟨.polynomial 61, [91, 90, 13], ⟨245, true, (301547/1000000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (301547/1000000)⟩, ⟨235, true, (170177/500000)⟩, ⟨18, true, (393321/1000000)⟩, ⟨17, true, (297947/1000000)⟩, ⟨49, true, (428353/1000000)⟩, ⟨39, true, (441347/1000000)⟩, ⟨24, true, (66009/200000)⟩, ⟨124, true, (179073/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [90, 19, 41], ⟨128, true, (213433/500000)⟩⟩, ⟨.polynomial 64, [86, 84, 27], ⟨359, true, (171253/500000)⟩⟩, ⟨.polynomial 65, [19, 85, 78], ⟨389, true, (150917/500000)⟩⟩, ⟨.polynomial 75, [25, 15, 26], ⟨468, true, (84561/250000)⟩⟩, ⟨.polynomial 3, [105, 12, 103, 51, 76], ⟨28, true, (121371/1000000)⟩⟩, ⟨.polynomial 4, [103, 99, 10, 101, 73], ⟨36, true, (77847/500000)⟩⟩, ⟨.polynomial 67, [40, 37, 99, 13, 69], ⟨234, true, (146783/1000000)⟩⟩, ⟨.polynomial 82, [13, 87, 11, 7, 73], ⟨45, true, (11747/62500)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (11747/62500)⟩, ⟨234, true, (146783/1000000)⟩, ⟨36, true, (77847/500000)⟩, ⟨28, true, (121371/1000000)⟩, ⟨468, true, (84561/250000)⟩, ⟨389, true, (150917/500000)⟩, ⟨359, true, (171253/500000)⟩, ⟨128, true, (213433/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨45, true, (11747/62500)⟩, ⟨234, true, (146783/1000000)⟩, ⟨36, true, (77847/500000)⟩, ⟨28, true, (121371/1000000)⟩, ⟨468, true, (84561/250000)⟩, ⟨389, true, (150917/500000)⟩, ⟨359, true, (171253/500000)⟩, ⟨128, true, (213433/500000)⟩, ⟨245, true, (301547/1000000)⟩, ⟨235, true, (170177/500000)⟩, ⟨18, true, (393321/1000000)⟩, ⟨17, true, (297947/1000000)⟩, ⟨124, true, (179073/250000)⟩, ⟨89, true, (7159/10000)⟩, ⟨37, true, (202197/1000000)⟩, ⟨367, true, (71121/500000)⟩, ⟨478, true, (124699/1000000)⟩, ⟨27, true, (28809/200000)⟩, ⟨457, true, (115547/1000000)⟩, ⟨378, true, (57917/500000)⟩, ⟨467, true, (21313/200000)⟩, ⟨147, true, (165307/1000000)⟩, ⟨489, true, (38253/250000)⟩, ⟨189, true, (330837/1000000)⟩, ⟨125, true, (17269/40000)⟩, ⟨123, true, (178743/500000)⟩, ⟨59, true, (351777/1000000)⟩, ⟨25, true, (121231/500000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨289, false, (215047033067/250000000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 25, 30, 36, 37, 40, 41, 42, 43, 57, 64, 65, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 9, [25, 48, 58, 55, 35], ⟨139, true, (234911/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 14, 63, 33], ⟨38, true, (29997/250000)⟩⟩, ⟨.polynomial 14, [12, 47, 15, 48, 31], ⟨78, true, (167929/1000000)⟩⟩, ⟨.polynomial 15, [65, 26, 10, 8, 35], ⟨138, true, (185553/1000000)⟩⟩, ⟨.polynomial 16, [30, 26, 17, 53, 44], ⟨589, true, (29489/200000)⟩⟩, ⟨.polynomial 18, [30, 70, 58, 32, 64, 72, 44], ⟨236, true, (171487/1000000)⟩⟩, ⟨.polynomial 21, [14, 17, 57, 23, 30, 72, 42], ⟨57, true, (171231/1000000)⟩⟩, ⟨.polynomial 22, [72, 6, 70, 62, 33, 60, 49], ⟨569, true, (82889/500000)⟩⟩]
def state63 : List Endpoint := [⟨569, true, (82889/500000)⟩, ⟨57, true, (171231/1000000)⟩, ⟨236, true, (171487/1000000)⟩, ⟨589, true, (29489/200000)⟩, ⟨138, true, (185553/1000000)⟩, ⟨78, true, (167929/1000000)⟩, ⟨38, true, (29997/250000)⟩, ⟨139, true, (234911/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 23, [3, 74, 21, 26, 34, 24, 46], ⟨479, true, (16051/100000)⟩⟩, ⟨.polynomial 78, [34, 25, 5, 70, 71, 30, 42], ⟨347, true, (3779/40000)⟩⟩, ⟨.polynomial 24, [8, 57, 15, 74, 23, 63, 51], ⟨168, true, (128351/1000000)⟩⟩, ⟨.polynomial 80, [11, 56, 60, 8, 37, 27, 51], ⟨578, true, (94247/1000000)⟩⟩, ⟨.polynomial 27, [13, 58, 24, 31, 37, 28, 43], ⟨278, true, (81223/500000)⟩⟩, ⟨.polynomial 35, [78, 76, 5], ⟨59, true, (175889/500000)⟩⟩, ⟨.polynomial 36, [7, 11, 2], ⟨58, true, (433407/1000000)⟩⟩, ⟨.polynomial 37, [9, 74, 68], ⟨123, true, (357487/1000000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (357487/1000000)⟩, ⟨58, true, (433407/1000000)⟩, ⟨59, true, (175889/500000)⟩, ⟨278, true, (81223/500000)⟩, ⟨578, true, (94247/1000000)⟩, ⟨168, true, (128351/1000000)⟩, ⟨347, true, (3779/40000)⟩, ⟨479, true, (16051/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨123, true, (357487/1000000)⟩, ⟨58, true, (433407/1000000)⟩, ⟨59, true, (175889/500000)⟩, ⟨278, true, (81223/500000)⟩, ⟨578, true, (94247/1000000)⟩, ⟨168, true, (128351/1000000)⟩, ⟨347, true, (3779/40000)⟩, ⟨479, true, (16051/100000)⟩, ⟨569, true, (82889/500000)⟩, ⟨78, true, (167929/1000000)⟩, ⟨45, true, (11747/62500)⟩, ⟨36, true, (77847/500000)⟩, ⟨468, true, (84561/250000)⟩, ⟨359, true, (171253/500000)⟩, ⟨245, true, (301547/1000000)⟩, ⟨235, true, (170177/500000)⟩, ⟨124, true, (179073/250000)⟩, ⟨89, true, (7159/10000)⟩, ⟨37, true, (202197/1000000)⟩, ⟨367, true, (71121/500000)⟩, ⟨378, true, (57917/500000)⟩, ⟨467, true, (21313/200000)⟩, ⟨356, false, (143891/200000)⟩, ⟨189, false, (38393288757/62500000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨258, false, (809696409189/1000000000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 16, 18, 20, 22, 24, 25, 28, 29, 30, 31, 35, 36, 44, 45, 46, 50, 53, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [29, 39, 44, 50, 48, 15, 13], ⟨356, true, (196023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [30, 40, 45, 51, 11, 15, 34], ⟨456, true, (76561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [30, 8, 49, 20, 48, 1, 0], ⟨567, true, (71097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [30, 39, 48, 14, 12, 23, 34], ⟨678, true, (106981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [30, 12, 48, 50, 5, 21], ⟨68, true, (171977/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [30, 9, 8, 47, 55, 51, 0], ⟨67, true, (102071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [31, 10, 9, 48, 55, 8, 23], ⟨79, true, (171891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 14, 42, 13, 7, 23, 47], ⟨127, true, (173819/500000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (173819/500000)⟩, ⟨79, true, (171891/500000)⟩, ⟨67, true, (102071/1000000)⟩, ⟨68, true, (171977/1000000)⟩, ⟨678, true, (106981/1000000)⟩, ⟨567, true, (71097/500000)⟩, ⟨456, true, (76561/500000)⟩, ⟨356, true, (196023/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [30, 5, 27, 45, 46, 42, 20], ⟨478, true, (124701/1000000)⟩⟩, ⟨.polynomial 52, [3, 5], ⟨89, true, (357951/500000)⟩⟩, ⟨.polynomial 59, [55, 5, 15], ⟨18, true, (24583/62500)⟩⟩, ⟨.polynomial 75, [32, 2, 7], ⟨468, true, (338247/1000000)⟩⟩, ⟨.polynomial 14, [1, 42, 2, 43, 35], ⟨78, true, (16793/100000)⟩⟩, ⟨.polynomial 33, [60, 0, 4], ⟨48, true, (385631/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (385631/1000000)⟩, ⟨78, true, (16793/100000)⟩, ⟨468, true, (338247/1000000)⟩, ⟨18, true, (24583/62500)⟩, ⟨89, true, (357951/500000)⟩, ⟨478, true, (124701/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-385631/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-357951/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-175889/500000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-357487/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-338247/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-16793/100000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-106981/1000000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-171891/500000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-173819/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (385631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((385631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (357951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((357951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (175889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((175889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (357487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((357487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨468, true, (338247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((338247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨78, true, (16793/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((16793/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (106981/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((106981/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (171891/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((171891/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (173819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((173819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((63751/500000),(407629/1000000)), ((29029/200000),(741/1600)), ((311947/500000),(874543/1000000)), ((32047/62500),(868743/1000000)), ((568913/1000000),(874543/1000000)), ((154939/250000),(868743/1000000)), ((149497/1000000),(75067/200000)), ((381873/1000000),(122937/200000)), ((432511/1000000),(781587/1000000)), ((301323/1000000),(135019/200000)), ((820161/1000000),1), ((63751/500000),(471439/1000000)), ((16601/100000),(1179/2500)), ((843023/1000000),1)]

def box0 : Box := [((125923/1000000),(207759/500000)), ((70297/500000),(14577/31250)), ((15589/25000),(874883/1000000)), ((255777/500000),(108651/125000)), ((566291/1000000),(874883/1000000)), ((123903/200000),(108651/125000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(618747/1000000)), ((84913/200000),(195487/250000)), ((284173/1000000),(338721/500000)), ((819037/1000000),1), ((126653/1000000),(483577/1000000)), ((32767/200000),(472427/1000000)), ((33673/40000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(70297/500000)⟩, ⟨1,3,true,(255777/500000)⟩, ⟨1,11,false,(483577/1000000)⟩, ⟨2,10,true,(819037/1000000)⟩, ⟨2,13,true,(33673/40000)⟩, ⟨3,4,true,(566291/1000000)⟩, ⟨3,12,false,(472427/1000000)⟩, ⟨4,11,true,(126653/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125923/1000000),(207759/500000)), ((70297/500000),(115901/250000)), ((15589/25000),(874757/1000000)), ((255777/500000),(108651/125000)), ((566291/1000000),(874883/1000000)), ((123903/200000),(434439/500000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(617263/1000000)), ((84913/200000),(195487/250000)), ((37433/125000),(338721/500000)), ((819037/1000000),1), ((126653/1000000),(473003/1000000)), ((82811/500000),(472427/1000000)), ((33673/40000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(115901/250000)⟩, ⟨6,12,true,(82811/500000)⟩, ⟨7,2,false,(874757/1000000)⟩, ⟨8,5,false,(434439/500000)⟩, ⟨9,11,false,(473003/1000000)⟩, ⟨10,7,false,(617263/1000000)⟩, ⟨11,9,true,(147081/500000)⟩, ⟨12,9,true,(37433/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125923/1000000),(206389/500000)), ((70297/500000),(115901/250000)), ((15589/25000),(874757/1000000)), ((255777/500000),(108651/125000)), ((566291/1000000),(874883/1000000)), ((123903/200000),(434439/500000)), ((36937/250000),(376051/1000000)), ((378371/1000000),(617263/1000000)), ((431199/1000000),(781843/1000000)), ((37433/125000),(676683/1000000)), ((819037/1000000),1), ((126653/1000000),(473003/1000000)), ((82811/500000),(472427/1000000)), ((33673/40000),1)]
def cutGroup2 : List Cut := [⟨13,0,false,(206389/500000)⟩, ⟨13,7,true,(378371/1000000)⟩, ⟨14,9,false,(676683/1000000)⟩, ⟨15,6,true,(36937/250000)⟩, ⟨16,6,false,(376051/1000000)⟩, ⟨17,8,false,(781843/1000000)⟩, ⟨18,8,true,(426191/1000000)⟩, ⟨19,8,true,(431199/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63337/500000),(206389/500000)), ((70297/500000),(115901/250000)), ((15589/25000),(437349/500000)), ((255777/500000),(217211/250000)), ((566291/1000000),(437349/500000)), ((123903/200000),(217211/250000)), ((36937/250000),(376051/1000000)), ((378371/1000000),(617263/1000000)), ((431199/1000000),(781843/1000000)), ((37433/125000),(676683/1000000)), ((819037/1000000),1), ((63337/500000),(473003/1000000)), ((82811/500000),(472427/1000000)), ((33673/40000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(434439/500000)⟩, ⟨21,4,false,(874757/1000000)⟩, ⟨22,0,true,(63337/500000)⟩, ⟨23,11,true,(63337/500000)⟩, ⟨24,2,false,(437349/500000)⟩, ⟨25,4,false,(437349/500000)⟩, ⟨26,3,false,(217211/250000)⟩, ⟨27,5,false,(217211/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25337/200000),(206389/500000)), ((143033/1000000),(115901/250000)), ((623821/1000000),(437349/500000)), ((102461/200000),(217211/250000)), ((568429/1000000),(437349/500000)), ((619647/1000000),(217211/250000)), ((36937/250000),(376051/1000000)), ((378371/1000000),(617263/1000000)), ((431199/1000000),(781843/1000000)), ((37433/125000),(676683/1000000)), ((409873/500000),1), ((63337/500000),(473003/1000000)), ((82811/500000),(472427/1000000)), ((842581/1000000),1)]
def cutGroup4 : List Cut := [⟨28,2,true,(623821/1000000)⟩, ⟨28,5,true,(619647/1000000)⟩, ⟨29,0,true,(25337/200000)⟩, ⟨0,1,true,(143033/1000000)⟩, ⟨1,3,true,(102461/200000)⟩, ⟨2,10,true,(409873/500000)⟩, ⟨2,13,true,(842581/1000000)⟩, ⟨3,4,true,(568429/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25337/200000),(206389/500000)), ((143033/1000000),(463247/1000000)), ((623821/1000000),(874619/1000000)), ((102461/200000),(217211/250000)), ((568429/1000000),(437349/500000)), ((619647/1000000),(108599/125000)), ((36937/250000),(376051/1000000)), ((378371/1000000),(615697/1000000)), ((431199/1000000),(781843/1000000)), ((37433/125000),(676683/1000000)), ((409873/500000),1), ((127107/1000000),(235979/500000)), ((33181/200000),(471891/1000000)), ((842581/1000000),1)]
def cutGroup5 : List Cut := [⟨3,12,false,(471891/1000000)⟩, ⟨4,11,true,(127107/1000000)⟩, ⟨5,1,false,(463247/1000000)⟩, ⟨6,12,true,(33181/200000)⟩, ⟨7,2,false,(874619/1000000)⟩, ⟨8,5,false,(108599/125000)⟩, ⟨9,11,false,(235979/500000)⟩, ⟨10,7,false,(615697/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25337/200000),(409659/1000000)), ((143033/1000000),(463247/1000000)), ((623821/1000000),(874619/1000000)), ((102461/200000),(217211/250000)), ((568429/1000000),(437349/500000)), ((619647/1000000),(108599/125000)), ((148713/1000000),(37557/100000)), ((380521/1000000),(615697/1000000)), ((215967/500000),(781673/1000000)), ((300477/1000000),(67567/100000)), ((409873/500000),1), ((127107/1000000),(235979/500000)), ((33181/200000),(471891/1000000)), ((842581/1000000),1)]
def cutGroup6 : List Cut := [⟨12,9,true,(300477/1000000)⟩, ⟨13,0,false,(409659/1000000)⟩, ⟨13,7,true,(380521/1000000)⟩, ⟨14,9,false,(67567/100000)⟩, ⟨15,6,true,(148713/1000000)⟩, ⟨16,6,false,(37557/100000)⟩, ⟨17,8,false,(781673/1000000)⟩, ⟨19,8,true,(215967/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127121/1000000),(409659/1000000)), ((143033/1000000),(463247/1000000)), ((623821/1000000),(54663/62500)), ((102461/200000),(34751/40000)), ((568429/1000000),(54663/62500)), ((619647/1000000),(34751/40000)), ((148713/1000000),(37557/100000)), ((380521/1000000),(615697/1000000)), ((215967/500000),(781673/1000000)), ((300477/1000000),(67567/100000)), ((409873/500000),1), ((127121/1000000),(235979/500000)), ((33181/200000),(471891/1000000)), ((842581/1000000),1)]
def cutGroup7 : List Cut := [⟨20,3,false,(108599/125000)⟩, ⟨21,4,false,(874619/1000000)⟩, ⟨22,0,true,(127121/1000000)⟩, ⟨23,11,true,(127121/1000000)⟩, ⟨24,2,false,(54663/62500)⟩, ⟨25,4,false,(54663/62500)⟩, ⟨26,3,false,(34751/40000)⟩, ⟨27,5,false,(34751/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127121/1000000),(409659/1000000)), ((29029/200000),(463247/1000000)), ((623871/1000000),(54663/62500)), ((32047/62500),(34751/40000)), ((568913/1000000),(54663/62500)), ((61971/100000),(34751/40000)), ((148713/1000000),(37557/100000)), ((380521/1000000),(615697/1000000)), ((215967/500000),(781673/1000000)), ((300477/1000000),(67567/100000)), ((820161/1000000),1), ((127121/1000000),(235979/500000)), ((33181/200000),(1179/2500)), ((843023/1000000),1)]
def cutGroup8 : List Cut := [⟨28,2,true,(623871/1000000)⟩, ⟨28,5,true,(61971/100000)⟩, ⟨0,1,true,(29029/200000)⟩, ⟨1,3,true,(32047/62500)⟩, ⟨2,10,true,(820161/1000000)⟩, ⟨2,13,true,(843023/1000000)⟩, ⟨3,4,true,(568913/1000000)⟩, ⟨3,12,false,(1179/2500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127121/1000000),(409659/1000000)), ((29029/200000),(741/1600)), ((623871/1000000),(874543/1000000)), ((32047/62500),(34751/40000)), ((568913/1000000),(54663/62500)), ((61971/100000),(173751/200000)), ((148713/1000000),(37557/100000)), ((380521/1000000),(122937/200000)), ((215967/500000),(781673/1000000)), ((301323/1000000),(67567/100000)), ((820161/1000000),1), ((127491/1000000),(471439/1000000)), ((16601/100000),(1179/2500)), ((843023/1000000),1)]
def cutGroup9 : List Cut := [⟨4,11,true,(127491/1000000)⟩, ⟨5,1,false,(741/1600)⟩, ⟨6,12,true,(16601/100000)⟩, ⟨7,2,false,(874543/1000000)⟩, ⟨8,5,false,(173751/200000)⟩, ⟨9,11,false,(471439/1000000)⟩, ⟨10,7,false,(122937/200000)⟩, ⟨12,9,true,(301323/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127121/1000000),(407629/1000000)), ((29029/200000),(741/1600)), ((623871/1000000),(874543/1000000)), ((32047/62500),(173751/200000)), ((568913/1000000),(54663/62500)), ((61971/100000),(173751/200000)), ((149497/1000000),(75067/200000)), ((381873/1000000),(122937/200000)), ((432511/1000000),(781587/1000000)), ((301323/1000000),(135019/200000)), ((820161/1000000),1), ((127491/1000000),(471439/1000000)), ((16601/100000),(1179/2500)), ((843023/1000000),1)]
def cutGroup10 : List Cut := [⟨13,0,false,(407629/1000000)⟩, ⟨13,7,true,(381873/1000000)⟩, ⟨14,9,false,(135019/200000)⟩, ⟨15,6,true,(149497/1000000)⟩, ⟨16,6,false,(75067/200000)⟩, ⟨17,8,false,(781587/1000000)⟩, ⟨19,8,true,(432511/1000000)⟩, ⟨20,3,false,(173751/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,4,false,(874543/1000000)⟩, ⟨22,0,true,(63751/500000)⟩, ⟨23,11,true,(63751/500000)⟩, ⟨26,3,false,(868743/1000000)⟩, ⟨27,5,false,(868743/1000000)⟩, ⟨28,2,true,(311947/500000)⟩, ⟨28,5,true,(154939/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-83334858261/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-51225844431/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-25294018449/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((8545555317/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-112954516173/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-9220988063/62500000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((290683441/8000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-42952600803/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((71913472683/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2809232751/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((63256958647/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-99563702189/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((408902287/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨138, false, (38804213639/62500000000)⟩, ⟨359, false, (708533/1000000)⟩, ⟨135, false, (874543/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨89, false, (436249/500000)⟩, ⟨17, false, (579344329467/1000000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨35, false, (874543/1000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2809232751/25000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨349, true, (312372965647/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (9220988063/62500000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (12743055019/31250000000)⟩, ⟨249, true, (2185284653/5000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (414801136387/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (94553489549/500000000000)⟩, ⟨39, true, (169655097263/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (765488733/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((765488733/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (405370644961/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((405370644961/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (741241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((741241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (38804213639/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((38804213639/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (708533/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((708533/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874543/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874543/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (193472379953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((193472379953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (868743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((868743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (85219467077/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((85219467077/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (18819503877/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((18819503877/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (20276907773/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((20276907773/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (50051483279/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((50051483279/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (410270753787/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((410270753787/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (10551955369/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((10551955369/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (316829703357/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((316829703357/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (436249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((436249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (579344329467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((579344329467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (309096812717/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((309096812717/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (648247127863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((648247127863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (323417059/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((323417059/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (741241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((741241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (411583480807/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((411583480807/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (648247127863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((648247127863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874543/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874543/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (405446510451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((405446510451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (18663186231/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((18663186231/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (496945937/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((496945937/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2809232751/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2809232751/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131257/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131257/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (576129641117/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-576129641117/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (312372965647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-312372965647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (131544100207/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-131544100207/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (9220988063/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-9220988063/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (12743055019/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-12743055019/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (2185284653/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-2185284653/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (414801136387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-414801136387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (94553489549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-94553489549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (169655097263/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-169655097263/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (601482149951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-601482149951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (339889/250000)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (38/125) (279/500) (38/125) (339889/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (279/500) (312372965647/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (312372965647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-312372965647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 70, 37], ⟨49, true, (298369/1000000)⟩⟩, ⟨.polynomial 1, [15, 63, 58], ⟨147, false, (496743/1000000)⟩⟩, ⟨.polynomial 2, [60, 57, 35], ⟨128, true, (66707/200000)⟩⟩, ⟨.polynomial 3, [91, 78, 88, 87, 26], ⟨25, true, (29423/125000)⟩⟩, ⟨.polynomial 4, [92, 72, 89, 87, 27], ⟨28, true, (109927/1000000)⟩⟩, ⟨.polynomial 5, [89, 75, 87, 82, 23], ⟨36, true, (141531/1000000)⟩⟩, ⟨.polynomial 6, [83, 74, 82, 76, 24], ⟨68, true, (83403/500000)⟩⟩, ⟨.polynomial 7, [73, 57, 72, 60, 10], ⟨234, true, (120607/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (120607/1000000)⟩, ⟨68, true, (83403/500000)⟩, ⟨36, true, (141531/1000000)⟩, ⟨28, true, (109927/1000000)⟩, ⟨25, true, (29423/125000)⟩, ⟨128, true, (66707/200000)⟩, ⟨147, false, (496743/1000000)⟩, ⟨49, true, (298369/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 70, 86, 71, 36], ⟨147, true, (18209/125000)⟩⟩, ⟨.polynomial 9, [72, 54, 67, 62, 24], ⟨146, true, (179081/1000000)⟩⟩, ⟨.polynomial 10, [70, 55, 68, 58, 25], ⟨156, true, (36101/250000)⟩⟩, ⟨.polynomial 11, [77, 46, 67, 59, 23], ⟨139, true, (227517/1000000)⟩⟩, ⟨.polynomial 12, [75, 47, 68, 53, 24], ⟨149, true, (123287/1000000)⟩⟩, ⟨.polynomial 13, [91, 70, 86, 75, 11], ⟨27, true, (26117/250000)⟩⟩, ⟨.polynomial 14, [9, 56, 82, 79, 22], ⟨38, true, (4469/40000)⟩⟩, ⟨.polynomial 15, [87, 44, 83, 46, 15], ⟨78, true, (147763/1000000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (147763/1000000)⟩, ⟨38, true, (4469/40000)⟩, ⟨27, true, (26117/250000)⟩, ⟨149, true, (123287/1000000)⟩, ⟨139, true, (227517/1000000)⟩, ⟨156, true, (36101/250000)⟩, ⟨146, true, (179081/1000000)⟩, ⟨147, true, (18209/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 46, 13, 58, 24], ⟨138, true, (139643/1000000)⟩⟩, ⟨.polynomial 17, [48, 16, 46, 97, 47, 95, 39], ⟨179, true, (26861/250000)⟩⟩, ⟨.polynomial 18, [84, 95, 63, 14, 76, 102, 38], ⟨236, true, (80043/500000)⟩⟩, ⟨.polynomial 19, [83, 93, 60, 105, 82, 96, 31], ⟨46, true, (31289/250000)⟩⟩, ⟨.polynomial 20, [84, 93, 61, 6, 80, 98, 34], ⟨57, true, (74519/500000)⟩⟩, ⟨.polynomial 21, [98, 9, 91, 69, 96, 66, 45], ⟨569, true, (3883/25000)⟩⟩, ⟨.polynomial 22, [9, 3, 78, 74, 83, 67, 36], ⟨369, true, (159107/1000000)⟩⟩, ⟨.polynomial 23, [8, 55, 65, 97, 91, 68, 46], ⟨168, true, (2451/20000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (2451/20000)⟩, ⟨369, true, (159107/1000000)⟩, ⟨569, true, (3883/25000)⟩, ⟨57, true, (74519/500000)⟩, ⟨46, true, (31289/250000)⟩, ⟨236, true, (80043/500000)⟩, ⟨179, true, (26861/250000)⟩, ⟨138, true, (139643/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [111, 55, 86, 96, 102, 21, 26], ⟨27, true, (6991/62500)⟩⟩, ⟨.polynomial 25, [89, 57, 66, 79, 88, 3, 37], ⟨469, true, (35573/200000)⟩⟩, ⟨.polynomial 26, [18, 57, 89, 70, 92, 62, 33], ⟨278, true, (117071/1000000)⟩⟩, ⟨.polynomial 27, [2, 105, 89], ⟨24, true, (4654/15625)⟩⟩, ⟨.polynomial 28, [22, 102, 73], ⟨13, true, (327531/1000000)⟩⟩, ⟨.polynomial 29, [23, 99, 6], ⟨39, true, (196819/500000)⟩⟩, ⟨.polynomial 30, [10, 104, 20], ⟨14, true, (397237/1000000)⟩⟩, ⟨.polynomial 31, [11, 101, 5], ⟨49, true, (396021/1000000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (396021/1000000)⟩, ⟨14, true, (397237/1000000)⟩, ⟨39, true, (196819/500000)⟩, ⟨13, true, (327531/1000000)⟩, ⟨24, true, (4654/15625)⟩, ⟨278, true, (117071/1000000)⟩, ⟨469, true, (35573/200000)⟩, ⟨27, true, (6991/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [110, 16, 68], ⟨48, true, (333763/1000000)⟩⟩, ⟨.polynomial 33, [110, 107, 22], ⟨15, true, (82601/250000)⟩⟩, ⟨.polynomial 34, [111, 104, 12], ⟨59, true, (8533/25000)⟩⟩, ⟨.polynomial 35, [109, 28, 11], ⟨18, true, (95589/250000)⟩⟩, ⟨.polynomial 36, [17, 94, 81], ⟨123, true, (173043/500000)⟩⟩, ⟨.polynomial 37, [28, 73, 68], ⟨148, true, (41459/125000)⟩⟩, ⟨.polynomial 38, [69, 20, 67], ⟨189, true, (73361/250000)⟩⟩, ⟨.polynomial 39, [6, 67], ⟨248, true, (16387/125000)⟩⟩]
def state4 : List Endpoint := [⟨248, true, (16387/125000)⟩, ⟨189, true, (73361/250000)⟩, ⟨148, true, (41459/125000)⟩, ⟨123, true, (173043/500000)⟩, ⟨18, true, (95589/250000)⟩, ⟨59, true, (8533/25000)⟩, ⟨15, true, (82601/250000)⟩, ⟨48, true, (333763/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5, 67], ⟨259, true, (185647/1000000)⟩⟩, ⟨.polynomial 41, [110, 68], ⟨279, true, (151751/1000000)⟩⟩, ⟨.polynomial 42, [13, 59], ⟨37, true, (142043/1000000)⟩⟩, ⟨.polynomial 43, [6, 52], ⟨239, true, (186917/1000000)⟩⟩, ⟨.polynomial 44, [6, 44], ⟨489, true, (213/1600)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [73, 107, 123, 20, 30, 110, 95], ⟨378, true, (95803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 108, 124, 21, 15, 109], ⟨147, true, (163373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [75, 109, 125, 22, 15, 108], ⟨479, true, (124723/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (124723/1000000)⟩, ⟨147, true, (163373/1000000)⟩, ⟨378, true, (95803/1000000)⟩, ⟨489, true, (213/1600)⟩, ⟨239, true, (186917/1000000)⟩, ⟨37, true, (142043/1000000)⟩, ⟨279, true, (151751/1000000)⟩, ⟨259, true, (185647/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨479, true, (124723/1000000)⟩, ⟨147, true, (163373/1000000)⟩, ⟨378, true, (95803/1000000)⟩, ⟨489, true, (213/1600)⟩, ⟨239, true, (186917/1000000)⟩, ⟨37, true, (142043/1000000)⟩, ⟨279, true, (151751/1000000)⟩, ⟨259, true, (185647/1000000)⟩, ⟨248, true, (16387/125000)⟩, ⟨189, true, (73361/250000)⟩, ⟨123, true, (173043/500000)⟩, ⟨18, true, (95589/250000)⟩, ⟨59, true, (8533/25000)⟩, ⟨15, true, (82601/250000)⟩, ⟨48, true, (333763/1000000)⟩, ⟨14, true, (397237/1000000)⟩, ⟨39, true, (196819/500000)⟩, ⟨24, true, (4654/15625)⟩, ⟨278, true, (117071/1000000)⟩, ⟨27, true, (6991/62500)⟩, ⟨369, true, (159107/1000000)⟩, ⟨569, true, (3883/25000)⟩, ⟨57, true, (74519/500000)⟩, ⟨46, true, (31289/250000)⟩, ⟨236, true, (80043/500000)⟩, ⟨138, true, (139643/1000000)⟩, ⟨78, true, (147763/1000000)⟩, ⟨38, true, (4469/40000)⟩, ⟨149, true, (123287/1000000)⟩, ⟨156, true, (36101/250000)⟩, ⟨146, true, (179081/1000000)⟩, ⟨68, true, (83403/500000)⟩, ⟨36, true, (141531/1000000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨359, false, (708533/1000000)⟩, ⟨135, false, (874543/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨89, false, (436249/500000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨35, false, (874543/1000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨349, true, (312372965647/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (12743055019/31250000000)⟩, ⟨249, true, (2185284653/5000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (94553489549/500000000000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 31, 32, 33, 35, 37, 38, 41, 42, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118, 119, 122, 125, 126, 129, 132, 133, 134, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [59, 85, 95, 19, 12, 7, 65], ⟨579, true, (144047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 80, 92, 100, 98, 90, 73], ⟨356, true, (171639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 79, 97, 7, 15, 76, 70], ⟨157, true, (102559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 76, 25, 8, 17, 79, 69], ⟨478, true, (118603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 75, 97, 36, 30, 6, 65], ⟨678, true, (50629/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 34, 98, 99, 22, 92, 91], ⟨246, true, (342737/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [57, 35, 99, 100, 101, 73, 7], ⟨467, true, (20619/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [56, 28, 98, 101, 104, 23], ⟨36, true, (18713/125000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (18713/125000)⟩, ⟨467, true, (20619/200000)⟩, ⟨246, true, (342737/1000000)⟩, ⟨678, true, (50629/500000)⟩, ⟨478, true, (118603/1000000)⟩, ⟨157, true, (102559/500000)⟩, ⟨356, true, (171639/500000)⟩, ⟨579, true, (144047/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [57, 29, 99, 102, 64, 44], ⟨356, false, (179501/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 80, 90, 33, 93, 84, 37], ⟨469, true, (197089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 10, 16, 95, 98, 86, 79], ⟨378, true, (113491/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [54, 74, 29, 93, 110, 105, 42], ⟨67, true, (101571/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [55, 75, 30, 94, 92, 76, 21], ⟨179, true, (137877/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [54, 75, 92, 94, 101, 38, 82], ⟨368, true, (27797/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 74, 20, 32, 101, 80, 79], ⟨457, true, (56649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [53, 15, 85, 92, 115, 32, 113], ⟨27, true, (13997/100000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (13997/100000)⟩, ⟨457, true, (56649/500000)⟩, ⟨368, true, (27797/200000)⟩, ⟨179, true, (137877/1000000)⟩, ⟨67, true, (101571/1000000)⟩, ⟨378, true, (113491/1000000)⟩, ⟨469, true, (197089/1000000)⟩, ⟨356, false, (179501/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 16, 86, 93, 26, 102, 96], ⟨127, true, (339683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 17, 87, 94, 88, 47, 79], ⟨167, true, (6459/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 79, 81, 15, 16, 89, 4], ⟨367, true, (133343/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [52, 79, 6, 80, 29, 107, 23], ⟨237, true, (145697/1000000)⟩⟩, ⟨.polynomial 45, [32, 78], ⟨259, true, (127609/500000)⟩⟩, ⟨.polynomial 46, [111, 79], ⟨289, true, (443083/1000000)⟩⟩, ⟨.polynomial 47, [32, 63], ⟨239, true, (226319/1000000)⟩⟩, ⟨.polynomial 48, [109, 64], ⟨249, true, (220491/500000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (220491/500000)⟩, ⟨239, true, (226319/1000000)⟩, ⟨289, true, (443083/1000000)⟩, ⟨259, true, (127609/500000)⟩, ⟨237, true, (145697/1000000)⟩, ⟨367, true, (133343/1000000)⟩, ⟨167, true, (6459/62500)⟩, ⟨127, true, (339683/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨249, true, (220491/500000)⟩, ⟨239, true, (226319/1000000)⟩, ⟨289, true, (443083/1000000)⟩, ⟨259, true, (127609/500000)⟩, ⟨237, true, (145697/1000000)⟩, ⟨367, true, (133343/1000000)⟩, ⟨167, true, (6459/62500)⟩, ⟨127, true, (339683/1000000)⟩, ⟨27, true, (13997/100000)⟩, ⟨457, true, (56649/500000)⟩, ⟨179, true, (137877/1000000)⟩, ⟨67, true, (101571/1000000)⟩, ⟨378, true, (113491/1000000)⟩, ⟨469, true, (197089/1000000)⟩, ⟨356, false, (179501/250000)⟩, ⟨36, true, (18713/125000)⟩, ⟨467, true, (20619/200000)⟩, ⟨246, true, (342737/1000000)⟩, ⟨678, true, (50629/500000)⟩, ⟨478, true, (118603/1000000)⟩, ⟨157, true, (102559/500000)⟩, ⟨579, true, (144047/1000000)⟩, ⟨489, true, (213/1600)⟩, ⟨248, true, (16387/125000)⟩, ⟨123, true, (173043/500000)⟩, ⟨18, true, (95589/250000)⟩, ⟨59, true, (8533/25000)⟩, ⟨14, true, (397237/1000000)⟩, ⟨369, true, (159107/1000000)⟩, ⟨46, true, (31289/250000)⟩, ⟨38, true, (4469/40000)⟩, ⟨156, true, (36101/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨135, false, (874543/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨89, false, (436249/500000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (12743055019/31250000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (94553489549/500000000000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 32, 34, 35, 36, 39, 44, 47, 51, 53, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 112, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [11, 18], ⟨89, true, (709679/1000000)⟩⟩, ⟨.polynomial 50, [17, 7], ⟨124, true, (713289/1000000)⟩⟩, ⟨.polynomial 51, [10, 85, 79], ⟨24, true, (32597/100000)⟩⟩, ⟨.polynomial 52, [18, 82, 31], ⟨39, true, (401811/1000000)⟩⟩, ⟨.polynomial 0, [33, 83, 17], ⟨49, true, (83049/200000)⟩⟩, ⟨.polynomial 53, [86, 16, 11], ⟨17, true, (59583/200000)⟩⟩, ⟨.polynomial 54, [10, 81, 73], ⟨235, true, (331697/1000000)⟩⟩, ⟨.polynomial 55, [84, 82, 16], ⟨245, true, (149649/500000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (149649/500000)⟩, ⟨235, true, (331697/1000000)⟩, ⟨17, true, (59583/200000)⟩, ⟨49, true, (83049/200000)⟩, ⟨39, true, (401811/1000000)⟩, ⟨24, true, (32597/100000)⟩, ⟨124, true, (713289/1000000)⟩, ⟨89, true, (709679/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [78, 13, 24], ⟨346, true, (164719/500000)⟩⟩, ⟨.polynomial 57, [76, 74, 30], ⟨359, true, (330047/1000000)⟩⟩, ⟨.polynomial 58, [22, 75, 67], ⟨389, true, (299491/1000000)⟩⟩, ⟨.polynomial 59, [69, 21, 68], ⟨189, true, (323877/1000000)⟩⟩, ⟨.polynomial 3, [100, 38, 98, 97, 64], ⟨25, true, (9697/40000)⟩⟩, ⟨.polynomial 4, [101, 12, 99, 43, 65], ⟨28, true, (23609/200000)⟩⟩, ⟨.polynomial 5, [99, 93, 10, 96, 61], ⟨36, true, (150933/1000000)⟩⟩, ⟨.polynomial 60, [39, 38, 93, 13, 55], ⟨234, true, (68863/500000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (68863/500000)⟩, ⟨36, true, (150933/1000000)⟩, ⟨28, true, (23609/200000)⟩, ⟨25, true, (9697/40000)⟩, ⟨189, true, (323877/1000000)⟩, ⟨389, true, (299491/1000000)⟩, ⟨359, true, (330047/1000000)⟩, ⟨346, true, (164719/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [43, 93, 99, 14, 72], ⟨147, true, (166261/1000000)⟩⟩, ⟨.polynomial 9, [15, 83, 91, 88, 62], ⟨146, true, (22739/125000)⟩⟩, ⟨.polynomial 11, [42, 79, 91, 86, 60], ⟨139, true, (2939/12500)⟩⟩, ⟨.polynomial 12, [17, 80, 92, 83, 61], ⟨149, true, (125473/1000000)⟩⟩, ⟨.polynomial 14, [6, 9, 19, 98, 58], ⟨38, true, (29733/250000)⟩⟩, ⟨.polynomial 61, [0, 9, 46, 10, 67], ⟨138, true, (87697/500000)⟩⟩, ⟨.polynomial 15, [47, 79, 21, 80, 54], ⟨78, true, (2073/12500)⟩⟩, ⟨.polynomial 62, [49, 45, 22, 85, 73], ⟨589, true, (68913/500000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (68913/500000)⟩, ⟨78, true, (2073/12500)⟩, ⟨138, true, (87697/500000)⟩, ⟨38, true, (29733/250000)⟩, ⟨149, true, (125473/1000000)⟩, ⟨139, true, (2939/12500)⟩, ⟨146, true, (22739/125000)⟩, ⟨147, true, (166261/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [82, 19, 81, 51, 12, 107, 75], ⟨179, true, (142573/1000000)⟩⟩, ⟨.polynomial 18, [49, 107, 91, 12, 99, 110, 74], ⟨236, true, (1067/6250)⟩⟩, ⟨.polynomial 19, [18, 107, 90, 113, 24, 108, 68], ⟨46, true, (129643/1000000)⟩⟩, ⟨.polynomial 20, [19, 21, 91, 35, 103, 110, 71], ⟨57, true, (83719/500000)⟩⟩, ⟨.polynomial 63, [112, 100, 90, 115, 54, 45, 78], ⟨256, true, (44283/250000)⟩⟩, ⟨.polynomial 21, [111, 10, 108, 97, 55, 95, 82], ⟨569, true, (20669/125000)⟩⟩, ⟨.polynomial 22, [10, 4, 103, 21, 30, 96, 74], ⟨369, true, (35533/200000)⟩⟩, ⟨.polynomial 64, [7, 114, 30, 40, 57, 50, 79], ⟨479, true, (153243/1000000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (153243/1000000)⟩, ⟨369, true, (35533/200000)⟩, ⟨569, true, (20669/125000)⟩, ⟨256, true, (44283/250000)⟩, ⟨57, true, (83719/500000)⟩, ⟨46, true, (129643/1000000)⟩, ⟨236, true, (1067/6250)⟩, ⟨179, true, (142573/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [11, 91, 21, 113, 31, 98, 84], ⟨168, true, (127451/1000000)⟩⟩, ⟨.polynomial 65, [12, 8, 22, 27, 29, 91, 79], ⟨137, true, (6581/40000)⟩⟩, ⟨.polynomial 26, [18, 92, 32, 46, 58, 53, 71], ⟨278, true, (6207/40000)⟩⟩, ⟨.polynomial 28, [20, 116, 101], ⟨13, true, (336933/1000000)⟩⟩, ⟨.polynomial 29, [21, 115, 5], ⟨39, true, (210799/500000)⟩⟩, ⟨.polynomial 30, [10, 118, 19], ⟨14, true, (80911/200000)⟩⟩, ⟨.polynomial 32, [121, 15, 57], ⟨48, true, (377443/1000000)⟩⟩, ⟨.polynomial 34, [121, 118, 9], ⟨59, true, (43919/125000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (43919/125000)⟩, ⟨48, true, (377443/1000000)⟩, ⟨14, true, (80911/200000)⟩, ⟨39, true, (210799/500000)⟩, ⟨13, true, (336933/1000000)⟩, ⟨278, true, (6207/40000)⟩, ⟨137, true, (6581/40000)⟩, ⟨168, true, (127451/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (43919/125000)⟩, ⟨48, true, (377443/1000000)⟩, ⟨14, true, (80911/200000)⟩, ⟨39, true, (210799/500000)⟩, ⟨13, true, (336933/1000000)⟩, ⟨278, true, (6207/40000)⟩, ⟨137, true, (6581/40000)⟩, ⟨168, true, (127451/1000000)⟩, ⟨479, true, (153243/1000000)⟩, ⟨369, true, (35533/200000)⟩, ⟨569, true, (20669/125000)⟩, ⟨256, true, (44283/250000)⟩, ⟨57, true, (83719/500000)⟩, ⟨46, true, (129643/1000000)⟩, ⟨236, true, (1067/6250)⟩, ⟨179, true, (142573/1000000)⟩, ⟨78, true, (2073/12500)⟩, ⟨138, true, (87697/500000)⟩, ⟨38, true, (29733/250000)⟩, ⟨149, true, (125473/1000000)⟩, ⟨146, true, (22739/125000)⟩, ⟨147, true, (166261/1000000)⟩, ⟨36, true, (150933/1000000)⟩, ⟨28, true, (23609/200000)⟩, ⟨389, true, (299491/1000000)⟩, ⟨359, true, (330047/1000000)⟩, ⟨245, true, (149649/500000)⟩, ⟨235, true, (331697/1000000)⟩, ⟨24, true, (32597/100000)⟩, ⟨124, true, (713289/1000000)⟩, ⟨89, true, (709679/1000000)⟩, ⟨249, true, (220491/500000)⟩, ⟨239, true, (226319/1000000)⟩, ⟨289, true, (443083/1000000)⟩, ⟨259, true, (127609/500000)⟩, ⟨127, true, (339683/1000000)⟩, ⟨27, true, (13997/100000)⟩, ⟨457, true, (56649/500000)⟩, ⟨378, true, (113491/1000000)⟩, ⟨356, false, (179501/250000)⟩, ⟨478, true, (118603/1000000)⟩, ⟨157, true, (102559/500000)⟩, ⟨156, true, (36101/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨135, false, (874543/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 29, 30, 32, 33, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 52, 54, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [12, 16, 70], ⟨58, true, (213139/500000)⟩⟩, ⟨.polynomial 36, [15, 85, 77], ⟨123, true, (4459/12500)⟩⟩, ⟨.polynomial 67, [13, 86, 44], ⟨125, true, (51817/125000)⟩⟩, ⟨.polynomial 68, [88, 8, 73], ⟨258, true, (13647/40000)⟩⟩, ⟨.polynomial 69, [84, 79, 12], ⟨349, true, (339243/1000000)⟩⟩, ⟨.polynomial 37, [26, 45, 73], ⟨148, true, (47233/125000)⟩⟩, ⟨.polynomial 38, [74, 21, 73], ⟨189, true, (328573/1000000)⟩⟩, ⟨.polynomial 39, [8, 73], ⟨248, true, (148253/1000000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (148253/1000000)⟩, ⟨189, true, (328573/1000000)⟩, ⟨148, true, (47233/125000)⟩, ⟨349, true, (339243/1000000)⟩, ⟨258, true, (13647/40000)⟩, ⟨125, true, (51817/125000)⟩, ⟨123, true, (4459/12500)⟩, ⟨58, true, (213139/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [43, 58], ⟨279, true, (183459/1000000)⟩⟩, ⟨.polynomial 44, [3, 52], ⟨489, true, (75833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [76, 96, 102, 46, 12, 39], ⟨147, true, (167357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [77, 97, 103, 47, 11, 45, 83], ⟨579, true, (31193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 94, 100, 107, 105, 39, 37], ⟨356, true, (384479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 89, 103, 35, 29, 51, 81], ⟨678, true, (106389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 90, 104, 36, 44, 38, 7], ⟨689, true, (365109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [74, 57, 105, 106, 43, 41, 44], ⟨246, true, (45579/125000)⟩⟩]
def state15 : List Endpoint := [⟨246, true, (45579/125000)⟩, ⟨689, true, (365109/1000000)⟩, ⟨678, true, (106389/1000000)⟩, ⟨356, true, (384479/1000000)⟩, ⟨579, true, (31193/200000)⟩, ⟨147, true, (167357/1000000)⟩, ⟨489, true, (75833/500000)⟩, ⟨279, true, (183459/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 58, 106, 107, 108, 53, 5], ⟨467, true, (106579/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 27, 105, 108, 110, 20], ⟨36, true, (15391/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [75, 28, 106, 109, 17, 48], ⟨68, true, (170891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [76, 29, 107, 110, 42, 15, 52], ⟨268, true, (20051/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 96, 104, 34, 51, 15, 39], ⟨469, true, (203153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [77, 97, 105, 35, 18, 99], ⟨156, true, (36349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 30, 13, 108, 109, 101, 46], ⟨378, true, (28937/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [75, 93, 28, 108, 118, 114, 4], ⟨67, true, (20409/200000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (20409/200000)⟩, ⟨378, true, (28937/250000)⟩, ⟨156, true, (36349/250000)⟩, ⟨469, true, (203153/1000000)⟩, ⟨268, true, (20051/100000)⟩, ⟨68, true, (170891/1000000)⟩, ⟨36, true, (15391/100000)⟩, ⟨467, true, (106579/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 93, 106, 108, 111, 41, 48], ⟨368, true, (150103/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 92, 16, 30, 51, 98, 97], ⟨457, true, (115513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [73, 34, 101, 106, 122, 54, 120], ⟨27, true, (35837/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [74, 35, 102, 107, 25, 56, 110], ⟨127, true, (346579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 36, 103, 108, 104, 48, 97], ⟨167, true, (25921/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [75, 70, 35, 106, 108, 102, 23], ⟨478, true, (30823/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [74, 98, 100, 71, 123, 34, 48], ⟨37, true, (49823/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 99, 101, 72, 18, 107, 6], ⟨367, true, (70441/500000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (70441/500000)⟩, ⟨37, true, (49823/250000)⟩, ⟨478, true, (30823/250000)⟩, ⟨167, true, (25921/250000)⟩, ⟨127, true, (346579/1000000)⟩, ⟨27, true, (35837/250000)⟩, ⟨457, true, (115513/1000000)⟩, ⟨368, true, (150103/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨367, true, (70441/500000)⟩, ⟨37, true, (49823/250000)⟩, ⟨478, true, (30823/250000)⟩, ⟨167, true, (25921/250000)⟩, ⟨127, true, (346579/1000000)⟩, ⟨27, true, (35837/250000)⟩, ⟨457, true, (115513/1000000)⟩, ⟨67, true, (20409/200000)⟩, ⟨378, true, (28937/250000)⟩, ⟨156, true, (36349/250000)⟩, ⟨469, true, (203153/1000000)⟩, ⟨268, true, (20051/100000)⟩, ⟨68, true, (170891/1000000)⟩, ⟨36, true, (15391/100000)⟩, ⟨467, true, (106579/1000000)⟩, ⟨246, true, (45579/125000)⟩, ⟨689, true, (365109/1000000)⟩, ⟨678, true, (106389/1000000)⟩, ⟨356, true, (384479/1000000)⟩, ⟨579, true, (31193/200000)⟩, ⟨489, true, (75833/500000)⟩, ⟨248, true, (148253/1000000)⟩, ⟨189, true, (328573/1000000)⟩, ⟨123, true, (4459/12500)⟩, ⟨59, true, (43919/125000)⟩, ⟨14, true, (80911/200000)⟩, ⟨168, true, (127451/1000000)⟩, ⟨369, true, (35533/200000)⟩, ⟨256, true, (44283/250000)⟩, ⟨46, true, (129643/1000000)⟩, ⟨179, true, (142573/1000000)⟩, ⟨38, true, (29733/250000)⟩, ⟨124, true, (713289/1000000)⟩, ⟨89, true, (709679/1000000)⟩, ⟨239, true, (226319/1000000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 30, 32, 34, 39, 41, 43, 45, 47, 50, 61, 62, 64, 71, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [36, 59, 30, 60, 23, 77, 34], ⟨237, true, (30659/200000)⟩⟩, ⟨.polynomial 45, [25, 58], ⟨259, true, (821/3125)⟩⟩, ⟨.polynomial 46, [35, 59], ⟨289, true, (226547/500000)⟩⟩, ⟨.polynomial 48, [35, 45], ⟨249, true, (226619/500000)⟩⟩, ⟨.polynomial 49, [11, 21], ⟨89, true, (178821/250000)⟩⟩, ⟨.polynomial 50, [19, 8], ⟨124, true, (717113/1000000)⟩⟩, ⟨.polynomial 51, [11, 88, 82], ⟨24, true, (82337/250000)⟩⟩, ⟨.polynomial 52, [20, 85, 34], ⟨39, true, (16983/40000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (16983/40000)⟩, ⟨24, true, (82337/250000)⟩, ⟨124, true, (717113/1000000)⟩, ⟨89, true, (178821/250000)⟩, ⟨249, true, (226619/500000)⟩, ⟨289, true, (226547/500000)⟩, ⟨259, true, (821/3125)⟩, ⟨237, true, (30659/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [37, 86, 18], ⟨49, true, (106449/250000)⟩⟩, ⟨.polynomial 53, [89, 16, 12], ⟨17, true, (298729/1000000)⟩⟩, ⟨.polynomial 71, [90, 22, 36], ⟨18, true, (195671/500000)⟩⟩, ⟨.polynomial 54, [10, 86, 79], ⟨235, true, (67859/200000)⟩⟩, ⟨.polynomial 55, [88, 87, 18], ⟨245, true, (301513/1000000)⟩⟩, ⟨.polynomial 72, [41, 87, 22], ⟨125, true, (51941/125000)⟩⟩, ⟨.polynomial 2, [88, 25, 40], ⟨128, true, (420961/1000000)⟩⟩, ⟨.polynomial 57, [83, 81, 34], ⟨359, true, (68393/200000)⟩⟩]
def state19 : List Endpoint := [⟨359, true, (68393/200000)⟩, ⟨128, true, (420961/1000000)⟩, ⟨125, true, (51941/125000)⟩, ⟨245, true, (301513/1000000)⟩, ⟨235, true, (67859/200000)⟩, ⟨18, true, (195671/500000)⟩, ⟨17, true, (298729/1000000)⟩, ⟨49, true, (106449/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [24, 82, 75], ⟨389, true, (75437/250000)⟩⟩, ⟨.polynomial 73, [31, 19, 34], ⟨468, true, (16813/50000)⟩⟩, ⟨.polynomial 3, [104, 42, 102, 101, 72], ⟨25, true, (121779/500000)⟩⟩, ⟨.polynomial 4, [105, 14, 103, 50, 73], ⟨28, true, (121121/1000000)⟩⟩, ⟨.polynomial 5, [103, 98, 12, 101, 69], ⟨36, true, (77179/500000)⟩⟩, ⟨.polynomial 60, [44, 42, 98, 15, 64], ⟨234, true, (147429/1000000)⟩⟩, ⟨.polynomial 74, [0, 95, 45, 18, 69], ⟨239, true, (116727/500000)⟩⟩, ⟨.polynomial 75, [16, 88, 48, 10, 70], ⟨45, true, (23771/125000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (23771/125000)⟩, ⟨239, true, (116727/500000)⟩, ⟨234, true, (147429/1000000)⟩, ⟨36, true, (77179/500000)⟩, ⟨28, true, (121121/1000000)⟩, ⟨25, true, (121779/500000)⟩, ⟨468, true, (16813/50000)⟩, ⟨389, true, (75437/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 8, [49, 100, 106, 18, 82], ⟨147, true, (167929/1000000)⟩⟩, ⟨.polynomial 9, [19, 92, 99, 96, 73], ⟨146, true, (182473/1000000)⟩⟩, ⟨.polynomial 11, [49, 88, 99, 95, 71], ⟨139, true, (9453/40000)⟩⟩, ⟨.polynomial 12, [21, 89, 100, 92, 72], ⟨149, true, (125907/1000000)⟩⟩, ⟨.polynomial 14, [8, 11, 23, 105, 69], ⟨38, true, (24189/200000)⟩⟩, ⟨.polynomial 15, [18, 88, 24, 89, 65], ⟨78, true, (21007/125000)⟩⟩, ⟨.polynomial 16, [107, 52, 15, 13, 71], ⟨138, true, (11557/62500)⟩⟩, ⟨.polynomial 62, [55, 51, 26, 94, 83], ⟨589, true, (148179/1000000)⟩⟩]
def state21 : List Endpoint := [⟨589, true, (148179/1000000)⟩, ⟨138, true, (11557/62500)⟩, ⟨78, true, (21007/125000)⟩, ⟨38, true, (24189/200000)⟩, ⟨149, true, (125907/1000000)⟩, ⟨139, true, (9453/40000)⟩, ⟨146, true, (182473/1000000)⟩, ⟨147, true, (167929/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [92, 23, 91, 57, 54, 114, 85], ⟨179, true, (36351/250000)⟩⟩, ⟨.polynomial 18, [56, 114, 100, 14, 107, 116, 84], ⟨236, true, (172409/1000000)⟩⟩, ⟨.polynomial 19, [21, 114, 99, 119, 28, 115, 79], ⟨46, true, (130327/1000000)⟩⟩, ⟨.polynomial 20, [22, 25, 100, 40, 21, 117, 82], ⟨57, true, (8491/50000)⟩⟩, ⟨.polynomial 76, [105, 114, 103, 60, 54, 115, 90], ⟨156, true, (148223/1000000)⟩⟩, ⟨.polynomial 63, [13, 109, 100, 122, 61, 52, 89], ⟨256, true, (191021/1000000)⟩⟩, ⟨.polynomial 21, [119, 11, 116, 107, 62, 105, 93], ⟨569, true, (41741/250000)⟩⟩, ⟨.polynomial 64, [7, 121, 34, 45, 63, 41, 89], ⟨479, true, (80071/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (80071/500000)⟩, ⟨569, true, (41741/250000)⟩, ⟨256, true, (191021/1000000)⟩, ⟨156, true, (148223/1000000)⟩, ⟨57, true, (8491/50000)⟩, ⟨46, true, (130327/1000000)⟩, ⟨236, true, (172409/1000000)⟩, ⟨179, true, (36351/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (80071/500000)⟩, ⟨569, true, (41741/250000)⟩, ⟨256, true, (191021/1000000)⟩, ⟨156, true, (148223/1000000)⟩, ⟨57, true, (8491/50000)⟩, ⟨46, true, (130327/1000000)⟩, ⟨236, true, (172409/1000000)⟩, ⟨179, true, (36351/250000)⟩, ⟨138, true, (11557/62500)⟩, ⟨78, true, (21007/125000)⟩, ⟨38, true, (24189/200000)⟩, ⟨149, true, (125907/1000000)⟩, ⟨146, true, (182473/1000000)⟩, ⟨147, true, (167929/1000000)⟩, ⟨45, true, (23771/125000)⟩, ⟨239, true, (116727/500000)⟩, ⟨234, true, (147429/1000000)⟩, ⟨36, true, (77179/500000)⟩, ⟨28, true, (121121/1000000)⟩, ⟨468, true, (16813/50000)⟩, ⟨389, true, (75437/250000)⟩, ⟨359, true, (68393/200000)⟩, ⟨245, true, (301513/1000000)⟩, ⟨235, true, (67859/200000)⟩, ⟨24, true, (82337/250000)⟩, ⟨124, true, (717113/1000000)⟩, ⟨89, true, (178821/250000)⟩, ⟨249, true, (226619/500000)⟩, ⟨289, true, (226547/500000)⟩, ⟨259, true, (821/3125)⟩, ⟨367, true, (70441/500000)⟩, ⟨37, true, (49823/250000)⟩, ⟨478, true, (30823/250000)⟩, ⟨127, true, (346579/1000000)⟩, ⟨27, true, (35837/250000)⟩, ⟨457, true, (115513/1000000)⟩, ⟨378, true, (28937/250000)⟩, ⟨689, true, (365109/1000000)⟩, ⟨123, true, (4459/12500)⟩, ⟨59, true, (43919/125000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 56, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 77, [38, 32, 8, 81, 82, 13, 48], ⟨347, true, (47341/500000)⟩⟩, ⟨.polynomial 23, [11, 67, 21, 86, 27, 73, 60], ⟨168, true, (64283/500000)⟩⟩, ⟨.polynomial 78, [40, 39, 10, 79, 84, 68, 50], ⟨369, true, (48111/250000)⟩⟩, ⟨.polynomial 79, [17, 67, 71, 12, 42, 35, 60], ⟨578, true, (4739/50000)⟩⟩, ⟨.polynomial 26, [20, 69, 29, 40, 42, 36, 49], ⟨278, true, (161953/1000000)⟩⟩, ⟨.polynomial 28, [22, 90, 77], ⟨13, true, (170179/500000)⟩⟩, ⟨.polynomial 29, [23, 89, 3], ⟨39, true, (219901/500000)⟩⟩, ⟨.polynomial 30, [12, 92, 19], ⟨14, true, (2029/5000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (2029/5000)⟩, ⟨39, true, (219901/500000)⟩, ⟨13, true, (170179/500000)⟩, ⟨278, true, (161953/1000000)⟩, ⟨578, true, (4739/50000)⟩, ⟨369, true, (48111/250000)⟩, ⟨168, true, (64283/500000)⟩, ⟨347, true, (47341/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [95, 17, 40], ⟨48, true, (96087/250000)⟩⟩, ⟨.polynomial 33, [95, 94, 12], ⟨15, true, (334223/1000000)⟩⟩, ⟨.polynomial 34, [96, 93, 11], ⟨59, true, (88241/250000)⟩⟩, ⟨.polynomial 66, [15, 20, 7], ⟨58, true, (27041/62500)⟩⟩, ⟨.polynomial 36, [18, 91, 84], ⟨123, true, (358409/1000000)⟩⟩, ⟨.polynomial 67, [15, 92, 16], ⟨125, true, (108061/250000)⟩⟩, ⟨.polynomial 68, [94, 9, 10], ⟨258, true, (349733/1000000)⟩⟩, ⟨.polynomial 69, [14, 86, 15], ⟨349, true, (21739/62500)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (21739/62500)⟩, ⟨258, true, (349733/1000000)⟩, ⟨125, true, (108061/250000)⟩, ⟨123, true, (358409/1000000)⟩, ⟨58, true, (27041/62500)⟩, ⟨59, true, (88241/250000)⟩, ⟨15, true, (334223/1000000)⟩, ⟨48, true, (96087/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [29, 48, 81], ⟨148, true, (384221/1000000)⟩⟩, ⟨.polynomial 38, [82, 24, 81], ⟨189, true, (82851/250000)⟩⟩, ⟨.polynomial 39, [9, 81], ⟨248, true, (30193/200000)⟩⟩, ⟨.polynomial 70, [52, 66], ⟨279, true, (187183/1000000)⟩⟩, ⟨.polynomial 44, [3, 61], ⟨489, true, (154217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 102, 108, 55, 13, 46], ⟨147, true, (42029/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [85, 103, 109, 56, 12, 8, 92], ⟨157, true, (103353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [86, 104, 110, 57, 12, 52, 91], ⟨579, true, (157329/1000000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (157329/1000000)⟩, ⟨157, true, (103353/500000)⟩, ⟨147, true, (42029/250000)⟩, ⟨489, true, (154217/1000000)⟩, ⟨279, true, (187183/1000000)⟩, ⟨248, true, (30193/200000)⟩, ⟨189, true, (82851/250000)⟩, ⟨148, true, (384221/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 101, 107, 114, 112, 47, 45], ⟨356, true, (392087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [87, 102, 108, 115, 39, 47, 93], ⟨456, true, (153929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [87, 25, 113, 57, 112, 1, 0], ⟨567, true, (35569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 99, 112, 44, 36, 63, 92], ⟨678, true, (107031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 100, 113, 45, 54, 48, 10], ⟨689, true, (368137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 32, 114, 115, 53, 51, 54], ⟨246, true, (367501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [86, 33, 115, 116, 117, 65, 8], ⟨467, true, (53503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [85, 32, 114, 117, 119, 24], ⟨36, true, (156649/1000000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (156649/1000000)⟩, ⟨467, true, (53503/500000)⟩, ⟨246, true, (367501/1000000)⟩, ⟨689, true, (368137/1000000)⟩, ⟨678, true, (107031/1000000)⟩, ⟨567, true, (35569/250000)⟩, ⟨456, true, (153929/1000000)⟩, ⟨356, true, (392087/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [86, 33, 115, 118, 20, 58], ⟨68, true, (86347/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [87, 34, 116, 119, 51, 18, 61], ⟨268, true, (102727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 106, 113, 40, 61, 18, 45], ⟨469, true, (103259/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 35, 15, 116, 117, 110, 55], ⟨378, true, (115997/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [85, 32, 31, 116, 126, 122, 3], ⟨67, true, (51127/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [84, 103, 114, 116, 119, 45, 57], ⟨368, true, (15243/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 102, 18, 33, 60, 107, 106], ⟨457, true, (23151/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [83, 39, 110, 38, 130, 63, 128], ⟨27, true, (72079/500000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (72079/500000)⟩, ⟨457, true, (23151/200000)⟩, ⟨368, true, (15243/100000)⟩, ⟨67, true, (51127/500000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨469, true, (103259/500000)⟩, ⟨268, true, (102727/500000)⟩, ⟨68, true, (86347/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨27, true, (72079/500000)⟩, ⟨457, true, (23151/200000)⟩, ⟨368, true, (15243/100000)⟩, ⟨67, true, (51127/500000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨469, true, (103259/500000)⟩, ⟨268, true, (102727/500000)⟩, ⟨68, true, (86347/500000)⟩, ⟨36, true, (156649/1000000)⟩, ⟨467, true, (53503/500000)⟩, ⟨246, true, (367501/1000000)⟩, ⟨689, true, (368137/1000000)⟩, ⟨678, true, (107031/1000000)⟩, ⟨567, true, (35569/250000)⟩, ⟨356, true, (392087/1000000)⟩, ⟨579, true, (157329/1000000)⟩, ⟨157, true, (103353/500000)⟩, ⟨489, true, (154217/1000000)⟩, ⟨248, true, (30193/200000)⟩, ⟨189, true, (82851/250000)⟩, ⟨125, true, (108061/250000)⟩, ⟨123, true, (358409/1000000)⟩, ⟨59, true, (88241/250000)⟩, ⟨14, true, (2029/5000)⟩, ⟨39, true, (219901/500000)⟩, ⟨13, true, (170179/500000)⟩, ⟨578, true, (4739/50000)⟩, ⟨369, true, (48111/250000)⟩, ⟨168, true, (64283/500000)⟩, ⟨347, true, (47341/500000)⟩, ⟨479, true, (80071/500000)⟩, ⟨46, true, (130327/1000000)⟩, ⟨179, true, (36351/250000)⟩, ⟨38, true, (24189/200000)⟩, ⟨146, true, (182473/1000000)⟩, ⟨239, true, (116727/500000)⟩, ⟨468, true, (16813/50000)⟩, ⟨124, true, (717113/1000000)⟩, ⟨89, true, (178821/250000)⟩, ⟨367, true, (70441/500000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 26, 27, 29, 32, 33, 34, 36, 37, 38, 39, 40, 45, 47, 50, 52, 55, 59, 65, 66, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 30, 71, 29, 21, 37, 78], ⟨127, true, (348081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 31, 72, 30, 73, 35, 67], ⟨167, true, (12969/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [42, 15, 41, 75, 77, 71, 38], ⟨478, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 68, 29, 19, 17, 75, 5], ⟨367, true, (7123/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 68, 36, 69, 29, 37, 28], ⟨37, true, (3167/15625)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [46, 69, 37, 70, 26, 87, 40], ⟨237, true, (30927/200000)⟩⟩, ⟨.polynomial 45, [28, 68], ⟨259, true, (10557/40000)⟩⟩, ⟨.polynomial 46, [45, 69], ⟨289, true, (14271/31250)⟩⟩]
def state28 : List Endpoint := [⟨289, true, (14271/31250)⟩, ⟨259, true, (10557/40000)⟩, ⟨237, true, (30927/200000)⟩, ⟨37, true, (3167/15625)⟩, ⟨367, true, (7123/50000)⟩, ⟨478, true, (31127/250000)⟩, ⟨167, true, (12969/125000)⟩, ⟨127, true, (348081/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [45, 55], ⟨249, true, (113917/250000)⟩⟩, ⟨.polynomial 49, [12, 21], ⟨89, true, (143227/200000)⟩⟩, ⟨.polynomial 50, [19, 8], ⟨124, true, (89701/125000)⟩⟩, ⟨.polynomial 51, [11, 98, 92], ⟨24, true, (165079/500000)⟩⟩, ⟨.polynomial 52, [20, 95, 39], ⟨39, true, (442093/1000000)⟩⟩, ⟨.polynomial 0, [44, 96, 18], ⟨49, true, (85969/200000)⟩⟩, ⟨.polynomial 53, [99, 17, 12], ⟨17, true, (149503/500000)⟩⟩, ⟨.polynomial 71, [100, 22, 43], ⟨18, true, (19713/50000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (19713/50000)⟩, ⟨17, true, (149503/500000)⟩, ⟨49, true, (85969/200000)⟩, ⟨39, true, (442093/1000000)⟩, ⟨24, true, (165079/500000)⟩, ⟨124, true, (89701/125000)⟩, ⟨89, true, (143227/200000)⟩, ⟨249, true, (113917/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [10, 96, 89], ⟨235, true, (68127/200000)⟩⟩, ⟨.polynomial 55, [98, 97, 18], ⟨245, true, (60351/200000)⟩⟩, ⟨.polynomial 2, [97, 24, 46], ⟨128, true, (21351/50000)⟩⟩, ⟨.polynomial 57, [92, 90, 34], ⟨359, true, (343329/1000000)⟩⟩, ⟨.polynomial 58, [24, 91, 84], ⟨389, true, (301997/1000000)⟩⟩, ⟨.polynomial 73, [30, 18, 33], ⟨468, true, (67709/200000)⟩⟩, ⟨.polynomial 3, [113, 44, 111, 110, 81], ⟨25, true, (12187/50000)⟩⟩, ⟨.polynomial 4, [114, 13, 112, 56, 82], ⟨28, true, (1219/10000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (1219/10000)⟩, ⟨25, true, (12187/50000)⟩, ⟨468, true, (67709/200000)⟩, ⟨389, true, (301997/1000000)⟩, ⟨359, true, (343329/1000000)⟩, ⟨128, true, (21351/50000)⟩, ⟨245, true, (60351/200000)⟩, ⟨235, true, (68127/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 5, [112, 107, 11, 110, 78], ⟨36, true, (156993/1000000)⟩⟩, ⟨.polynomial 60, [46, 43, 107, 14, 73], ⟨234, true, (148993/1000000)⟩⟩, ⟨.polynomial 74, [0, 104, 47, 17, 78], ⟨239, true, (737/3125)⟩⟩, ⟨.polynomial 75, [15, 97, 50, 9, 79], ⟨45, true, (47709/250000)⟩⟩, ⟨.polynomial 8, [51, 109, 115, 17, 91], ⟨147, true, (16819/100000)⟩⟩, ⟨.polynomial 9, [18, 101, 108, 105, 82], ⟨146, true, (36509/200000)⟩⟩, ⟨.polynomial 11, [51, 97, 108, 104, 80], ⟨139, true, (236517/1000000)⟩⟩, ⟨.polynomial 12, [20, 98, 109, 101, 81], ⟨149, true, (125963/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (125963/1000000)⟩, ⟨139, true, (236517/1000000)⟩, ⟨146, true, (36509/200000)⟩, ⟨147, true, (16819/100000)⟩, ⟨45, true, (47709/250000)⟩, ⟨239, true, (737/3125)⟩, ⟨234, true, (148993/1000000)⟩, ⟨36, true, (156993/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 14, [8, 11, 22, 114, 78], ⟨38, true, (2427/20000)⟩⟩, ⟨.polynomial 15, [17, 97, 23, 98, 74], ⟨78, true, (42157/250000)⟩⟩, ⟨.polynomial 16, [116, 53, 15, 13, 80], ⟨138, true, (187491/1000000)⟩⟩, ⟨.polynomial 62, [57, 52, 25, 103, 92], ⟨589, true, (149693/1000000)⟩⟩, ⟨.polynomial 17, [101, 22, 100, 59, 55, 123, 94], ⟨179, true, (18303/125000)⟩⟩, ⟨.polynomial 18, [58, 123, 109, 14, 116, 125, 93], ⟨236, true, (172677/1000000)⟩⟩, ⟨.polynomial 19, [20, 123, 108, 128, 27, 124, 88], ⟨46, true, (130411/1000000)⟩⟩, ⟨.polynomial 20, [21, 24, 109, 39, 59, 126, 91], ⟨57, true, (171911/1000000)⟩⟩]
def state32 : List Endpoint := [⟨57, true, (171911/1000000)⟩, ⟨46, true, (130411/1000000)⟩, ⟨236, true, (172677/1000000)⟩, ⟨179, true, (18303/125000)⟩, ⟨589, true, (149693/1000000)⟩, ⟨138, true, (187491/1000000)⟩, ⟨78, true, (42157/250000)⟩, ⟨38, true, (2427/20000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨57, true, (171911/1000000)⟩, ⟨46, true, (130411/1000000)⟩, ⟨236, true, (172677/1000000)⟩, ⟨179, true, (18303/125000)⟩, ⟨589, true, (149693/1000000)⟩, ⟨138, true, (187491/1000000)⟩, ⟨78, true, (42157/250000)⟩, ⟨38, true, (2427/20000)⟩, ⟨149, true, (125963/1000000)⟩, ⟨139, true, (236517/1000000)⟩, ⟨146, true, (36509/200000)⟩, ⟨147, true, (16819/100000)⟩, ⟨45, true, (47709/250000)⟩, ⟨239, true, (737/3125)⟩, ⟨234, true, (148993/1000000)⟩, ⟨36, true, (156993/1000000)⟩, ⟨28, true, (1219/10000)⟩, ⟨468, true, (67709/200000)⟩, ⟨389, true, (301997/1000000)⟩, ⟨359, true, (343329/1000000)⟩, ⟨128, true, (21351/50000)⟩, ⟨245, true, (60351/200000)⟩, ⟨235, true, (68127/200000)⟩, ⟨18, true, (19713/50000)⟩, ⟨24, true, (165079/500000)⟩, ⟨124, true, (89701/125000)⟩, ⟨89, true, (143227/200000)⟩, ⟨249, true, (113917/250000)⟩, ⟨289, true, (14271/31250)⟩, ⟨259, true, (10557/40000)⟩, ⟨37, true, (3167/15625)⟩, ⟨367, true, (7123/50000)⟩, ⟨478, true, (31127/250000)⟩, ⟨127, true, (348081/1000000)⟩, ⟨457, true, (23151/200000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨246, true, (367501/1000000)⟩, ⟨689, true, (368137/1000000)⟩, ⟨356, true, (392087/1000000)⟩, ⟨123, true, (358409/1000000)⟩, ⟨59, true, (88241/250000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 41, 44, 50, 51, 54, 61, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 76, [75, 84, 73, 40, 38, 85, 60], ⟨156, true, (9329/62500)⟩⟩, ⟨.polynomial 63, [13, 79, 70, 92, 41, 37, 59], ⟨256, true, (193077/1000000)⟩⟩, ⟨.polynomial 21, [89, 11, 86, 77, 42, 75, 63], ⟨569, true, (83611/500000)⟩⟩, ⟨.polynomial 64, [7, 91, 29, 37, 43, 35, 59], ⟨479, true, (32267/200000)⟩⟩, ⟨.polynomial 77, [43, 36, 9, 86, 87, 15, 53], ⟨347, true, (47901/500000)⟩⟩, ⟨.polynomial 23, [12, 72, 23, 91, 31, 78, 65], ⟨168, true, (4023/31250)⟩⟩, ⟨.polynomial 24, [30, 72, 88, 29, 94, 26, 50], ⟨27, true, (28893/200000)⟩⟩, ⟨.polynomial 78, [46, 44, 12, 85, 90, 74, 56], ⟨369, true, (97419/500000)⟩⟩]
def state33 : List Endpoint := [⟨369, true, (97419/500000)⟩, ⟨27, true, (28893/200000)⟩, ⟨168, true, (4023/31250)⟩, ⟨347, true, (47901/500000)⟩, ⟨479, true, (32267/200000)⟩, ⟨569, true, (83611/500000)⟩, ⟨256, true, (193077/1000000)⟩, ⟨156, true, (9329/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [20, 73, 77, 14, 48, 40, 66], ⟨578, true, (95699/1000000)⟩⟩, ⟨.polynomial 26, [23, 75, 34, 44, 48, 41, 55], ⟨278, true, (163133/1000000)⟩⟩, ⟨.polynomial 27, [3, 98, 92], ⟨24, true, (66093/200000)⟩⟩, ⟨.polynomial 28, [26, 97, 84], ⟨13, true, (342993/1000000)⟩⟩, ⟨.polynomial 29, [27, 96, 4], ⟨39, true, (444831/1000000)⟩⟩, ⟨.polynomial 30, [14, 99, 23], ⟨14, true, (101489/250000)⟩⟩, ⟨.polynomial 32, [102, 20, 46], ⟨48, true, (48267/125000)⟩⟩, ⟨.polynomial 33, [102, 101, 14], ⟨15, true, (10477/31250)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (10477/31250)⟩, ⟨48, true, (48267/125000)⟩, ⟨14, true, (101489/250000)⟩, ⟨39, true, (444831/1000000)⟩, ⟨13, true, (342993/1000000)⟩, ⟨24, true, (66093/200000)⟩, ⟨278, true, (163133/1000000)⟩, ⟨578, true, (95699/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [103, 100, 13], ⟨59, true, (176611/500000)⟩⟩, ⟨.polynomial 66, [17, 23, 8], ⟨58, true, (218119/500000)⟩⟩, ⟨.polynomial 36, [20, 98, 91], ⟨123, true, (358677/1000000)⟩⟩, ⟨.polynomial 67, [17, 99, 18], ⟨125, true, (435341/1000000)⟩⟩, ⟨.polynomial 68, [101, 10, 11], ⟨258, true, (43979/125000)⟩⟩, ⟨.polynomial 69, [16, 93, 17], ⟨349, true, (350137/1000000)⟩⟩, ⟨.polynomial 37, [33, 54, 88], ⟨148, true, (192849/500000)⟩⟩, ⟨.polynomial 38, [89, 26, 88], ⟨189, true, (41553/125000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (41553/125000)⟩, ⟨148, true, (192849/500000)⟩, ⟨349, true, (350137/1000000)⟩, ⟨258, true, (43979/125000)⟩, ⟨125, true, (435341/1000000)⟩, ⟨123, true, (358677/1000000)⟩, ⟨58, true, (218119/500000)⟩, ⟨59, true, (176611/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [9, 88], ⟨248, true, (151667/1000000)⟩⟩, ⟨.polynomial 70, [58, 73], ⟨279, true, (37599/200000)⟩⟩, ⟨.polynomial 44, [3, 68], ⟨489, true, (15481/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [91, 109, 115, 20, 13, 52], ⟨147, true, (168213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [92, 110, 116, 21, 12, 8, 99], ⟨157, true, (8293/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [93, 111, 117, 22, 12, 58, 98], ⟨579, true, (39387/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 108, 114, 121, 119, 52, 49], ⟨356, true, (98291/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [94, 109, 115, 122, 43, 52, 100], ⟨456, true, (15411/100000)⟩⟩]
def state36 : List Endpoint := [⟨456, true, (15411/100000)⟩, ⟨356, true, (98291/250000)⟩, ⟨579, true, (39387/250000)⟩, ⟨157, true, (8293/40000)⟩, ⟨147, true, (168213/1000000)⟩, ⟨489, true, (15481/100000)⟩, ⟨279, true, (37599/200000)⟩, ⟨248, true, (151667/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [94, 27, 120, 62, 119, 1, 0], ⟨567, true, (1427/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 106, 119, 48, 39, 68, 99], ⟨678, true, (107149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 107, 120, 49, 60, 52, 10], ⟨689, true, (368779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [92, 34, 121, 122, 24, 56, 60], ⟨246, true, (14721/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [93, 35, 122, 123, 124, 70, 8], ⟨467, true, (53527/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [92, 34, 121, 124, 126, 24], ⟨36, true, (31481/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [93, 35, 122, 125, 20, 64], ⟨68, true, (173361/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [94, 36, 123, 126, 55, 18, 67], ⟨268, true, (206853/1000000)⟩⟩]
def state37 : List Endpoint := [⟨268, true, (206853/1000000)⟩, ⟨68, true, (173361/1000000)⟩, ⟨36, true, (31481/200000)⟩, ⟨467, true, (53527/500000)⟩, ⟨246, true, (14721/40000)⟩, ⟨689, true, (368779/1000000)⟩, ⟨678, true, (107149/1000000)⟩, ⟨567, true, (1427/10000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨268, true, (206853/1000000)⟩, ⟨68, true, (173361/1000000)⟩, ⟨36, true, (31481/200000)⟩, ⟨467, true, (53527/500000)⟩, ⟨246, true, (14721/40000)⟩, ⟨689, true, (368779/1000000)⟩, ⟨678, true, (107149/1000000)⟩, ⟨567, true, (1427/10000)⟩, ⟨356, true, (98291/250000)⟩, ⟨579, true, (39387/250000)⟩, ⟨157, true, (8293/40000)⟩, ⟨489, true, (15481/100000)⟩, ⟨279, true, (37599/200000)⟩, ⟨248, true, (151667/1000000)⟩, ⟨189, true, (41553/125000)⟩, ⟨349, true, (350137/1000000)⟩, ⟨125, true, (435341/1000000)⟩, ⟨123, true, (358677/1000000)⟩, ⟨59, true, (176611/500000)⟩, ⟨14, true, (101489/250000)⟩, ⟨39, true, (444831/1000000)⟩, ⟨13, true, (342993/1000000)⟩, ⟨24, true, (66093/200000)⟩, ⟨278, true, (163133/1000000)⟩, ⟨578, true, (95699/1000000)⟩, ⟨369, true, (97419/500000)⟩, ⟨168, true, (4023/31250)⟩, ⟨347, true, (47901/500000)⟩, ⟨479, true, (32267/200000)⟩, ⟨46, true, (130411/1000000)⟩, ⟨236, true, (172677/1000000)⟩, ⟨179, true, (18303/125000)⟩, ⟨138, true, (187491/1000000)⟩, ⟨38, true, (2427/20000)⟩, ⟨149, true, (125963/1000000)⟩, ⟨146, true, (36509/200000)⟩, ⟨239, true, (737/3125)⟩, ⟨468, true, (67709/200000)⟩, ⟨389, true, (301997/1000000)⟩, ⟨245, true, (60351/200000)⟩, ⟨124, true, (89701/125000)⟩, ⟨89, true, (143227/200000)⟩, ⟨249, true, (113917/250000)⟩, ⟨367, true, (7123/50000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 41, 42, 43, 45, 47, 48, 50, 53, 57, 58, 61, 65, 66, 67, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 76, 83, 30, 42, 15, 34], ⟨469, true, (207253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 29, 13, 86, 87, 80, 39], ⟨378, true, (4641/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [55, 26, 25, 86, 96, 92, 3], ⟨67, true, (25583/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [54, 73, 84, 86, 89, 35, 41], ⟨368, true, (152989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 72, 16, 27, 43, 77, 76], ⟨457, true, (115781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [53, 33, 80, 32, 100, 27, 98], ⟨27, true, (72281/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 34, 81, 33, 23, 46, 88], ⟨127, true, (174159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 35, 82, 34, 83, 42, 77], ⟨167, true, (1297/12500)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (1297/12500)⟩, ⟨127, true, (174159/500000)⟩, ⟨27, true, (72281/500000)⟩, ⟨457, true, (115781/1000000)⟩, ⟨368, true, (152989/1000000)⟩, ⟨67, true, (25583/250000)⟩, ⟨378, true, (4641/40000)⟩, ⟨469, true, (207253/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [52, 15, 51, 85, 87, 81, 45], ⟨478, true, (31201/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 78, 33, 19, 17, 85, 5], ⟨367, true, (35693/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [55, 78, 41, 79, 31, 43, 30], ⟨37, true, (102067/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [56, 79, 42, 80, 28, 97, 47], ⟨237, true, (77519/500000)⟩⟩, ⟨.polynomial 45, [30, 78], ⟨259, true, (132059/500000)⟩⟩, ⟨.polynomial 46, [54, 79], ⟨289, true, (91443/200000)⟩⟩, ⟨.polynomial 48, [54, 65], ⟨249, true, (455983/1000000)⟩⟩, ⟨.polynomial 49, [12, 21], ⟨89, true, (716331/1000000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (716331/1000000)⟩, ⟨249, true, (455983/1000000)⟩, ⟨289, true, (91443/200000)⟩, ⟨259, true, (132059/500000)⟩, ⟨237, true, (77519/500000)⟩, ⟨37, true, (102067/500000)⟩, ⟨367, true, (35693/250000)⟩, ⟨478, true, (31201/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [19, 8], ⟨124, true, (22427/31250)⟩⟩, ⟨.polynomial 51, [11, 108, 102], ⟨24, true, (165281/500000)⟩⟩, ⟨.polynomial 52, [20, 105, 43], ⟨39, true, (445243/1000000)⟩⟩, ⟨.polynomial 0, [48, 106, 18], ⟨49, true, (53833/125000)⟩⟩, ⟨.polynomial 53, [109, 17, 12], ⟨17, true, (74773/250000)⟩⟩, ⟨.polynomial 71, [110, 22, 47], ⟨18, true, (395097/1000000)⟩⟩, ⟨.polynomial 54, [10, 106, 99], ⟨235, true, (170519/500000)⟩⟩, ⟨.polynomial 55, [108, 107, 18], ⟨245, true, (301781/1000000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (301781/1000000)⟩, ⟨235, true, (170519/500000)⟩, ⟨18, true, (395097/1000000)⟩, ⟨17, true, (74773/250000)⟩, ⟨49, true, (53833/125000)⟩, ⟨39, true, (445243/1000000)⟩, ⟨24, true, (165281/500000)⟩, ⟨124, true, (22427/31250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨245, true, (301781/1000000)⟩, ⟨235, true, (170519/500000)⟩, ⟨18, true, (395097/1000000)⟩, ⟨17, true, (74773/250000)⟩, ⟨49, true, (53833/125000)⟩, ⟨39, true, (445243/1000000)⟩, ⟨24, true, (165281/500000)⟩, ⟨124, true, (22427/31250)⟩, ⟨89, true, (716331/1000000)⟩, ⟨249, true, (455983/1000000)⟩, ⟨289, true, (91443/200000)⟩, ⟨259, true, (132059/500000)⟩, ⟨37, true, (102067/500000)⟩, ⟨367, true, (35693/250000)⟩, ⟨478, true, (31201/250000)⟩, ⟨127, true, (174159/500000)⟩, ⟨27, true, (72281/500000)⟩, ⟨457, true, (115781/1000000)⟩, ⟨378, true, (4641/40000)⟩, ⟨268, true, (206853/1000000)⟩, ⟨467, true, (53527/500000)⟩, ⟨246, true, (14721/40000)⟩, ⟨689, true, (368779/1000000)⟩, ⟨678, true, (107149/1000000)⟩, ⟨356, true, (98291/250000)⟩, ⟨579, true, (39387/250000)⟩, ⟨489, true, (15481/100000)⟩, ⟨248, true, (151667/1000000)⟩, ⟨189, true, (41553/125000)⟩, ⟨125, true, (435341/1000000)⟩, ⟨123, true, (358677/1000000)⟩, ⟨59, true, (176611/500000)⟩, ⟨14, true, (101489/250000)⟩, ⟨168, true, (4023/31250)⟩, ⟨38, true, (2427/20000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 24, 27, 28, 29, 30, 32, 33, 35, 37, 38, 40, 41, 42, 43, 50, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [74, 19, 33], ⟨128, true, (428589/1000000)⟩⟩, ⟨.polynomial 57, [69, 67, 26], ⟨359, true, (85887/250000)⟩⟩, ⟨.polynomial 58, [20, 68, 61], ⟨389, true, (12081/40000)⟩⟩, ⟨.polynomial 73, [23, 17, 26], ⟨468, true, (339007/1000000)⟩⟩, ⟨.polynomial 3, [90, 35, 88, 87, 58], ⟨25, true, (243769/1000000)⟩⟩, ⟨.polynomial 4, [91, 13, 89, 39, 59], ⟨28, true, (122059/1000000)⟩⟩, ⟨.polynomial 5, [89, 84, 11, 87, 55], ⟨36, true, (157467/1000000)⟩⟩, ⟨.polynomial 60, [37, 34, 84, 14, 50], ⟨234, true, (149359/1000000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (149359/1000000)⟩, ⟨36, true, (157467/1000000)⟩, ⟨28, true, (122059/1000000)⟩, ⟨25, true, (243769/1000000)⟩, ⟨468, true, (339007/1000000)⟩, ⟨389, true, (12081/40000)⟩, ⟨359, true, (85887/250000)⟩, ⟨128, true, (428589/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [0, 81, 38, 17, 55], ⟨239, true, (59057/250000)⟩⟩, ⟨.polynomial 75, [15, 74, 41, 9, 56], ⟨45, true, (190963/1000000)⟩⟩, ⟨.polynomial 8, [42, 86, 92, 17, 68], ⟨147, true, (84111/500000)⟩⟩, ⟨.polynomial 9, [18, 78, 85, 82, 59], ⟨146, true, (91277/500000)⟩⟩, ⟨.polynomial 11, [42, 74, 85, 81, 57], ⟨139, true, (236547/1000000)⟩⟩, ⟨.polynomial 12, [20, 75, 86, 78, 58], ⟨149, true, (125969/1000000)⟩⟩, ⟨.polynomial 14, [8, 11, 22, 91, 55], ⟨38, true, (121431/1000000)⟩⟩, ⟨.polynomial 15, [17, 74, 23, 75, 51], ⟨78, true, (33757/200000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (33757/200000)⟩, ⟨38, true, (121431/1000000)⟩, ⟨149, true, (125969/1000000)⟩, ⟨139, true, (236547/1000000)⟩, ⟨146, true, (91277/500000)⟩, ⟨147, true, (84111/500000)⟩, ⟨45, true, (190963/1000000)⟩, ⟨239, true, (59057/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [93, 44, 15, 13, 57], ⟨138, true, (47043/250000)⟩⟩, ⟨.polynomial 62, [48, 43, 25, 80, 69], ⟨589, true, (18753/125000)⟩⟩, ⟨.polynomial 17, [78, 22, 77, 50, 46, 100, 71], ⟨179, true, (73337/500000)⟩⟩, ⟨.polynomial 18, [49, 100, 86, 14, 93, 102, 70], ⟨236, true, (2159/12500)⟩⟩, ⟨.polynomial 19, [20, 100, 85, 105, 27, 101, 65], ⟨46, true, (6521/50000)⟩⟩, ⟨.polynomial 20, [21, 24, 86, 37, 50, 103, 68], ⟨57, true, (86171/500000)⟩⟩, ⟨.polynomial 76, [91, 100, 89, 53, 46, 101, 76], ⟨156, true, (29883/200000)⟩⟩, ⟨.polynomial 63, [13, 95, 86, 108, 54, 44, 75], ⟨256, true, (96719/500000)⟩⟩]
def state43 : List Endpoint := [⟨256, true, (96719/500000)⟩, ⟨156, true, (29883/200000)⟩, ⟨57, true, (86171/500000)⟩, ⟨46, true, (6521/50000)⟩, ⟨236, true, (2159/12500)⟩, ⟨179, true, (73337/500000)⟩, ⟨589, true, (18753/125000)⟩, ⟨138, true, (47043/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 21, [105, 11, 102, 93, 55, 91, 79], ⟨569, true, (5227/31250)⟩⟩, ⟨.polynomial 64, [7, 107, 33, 42, 56, 39, 75], ⟨479, true, (80787/500000)⟩⟩, ⟨.polynomial 77, [56, 40, 9, 102, 103, 15, 69], ⟨347, true, (12007/125000)⟩⟩, ⟨.polynomial 23, [12, 88, 24, 107, 35, 94, 81], ⟨168, true, (128771/1000000)⟩⟩, ⟨.polynomial 24, [34, 88, 104, 30, 110, 27, 66], ⟨27, true, (72409/500000)⟩⟩, ⟨.polynomial 78, [59, 51, 12, 101, 106, 90, 72], ⟨369, true, (97661/500000)⟩⟩, ⟨.polynomial 79, [20, 89, 93, 14, 61, 44, 82], ⟨578, true, (95901/1000000)⟩⟩, ⟨.polynomial 26, [23, 91, 38, 49, 61, 45, 71], ⟨278, true, (40841/250000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (40841/250000)⟩, ⟨578, true, (95901/1000000)⟩, ⟨369, true, (97661/500000)⟩, ⟨27, true, (72409/500000)⟩, ⟨168, true, (128771/1000000)⟩, ⟨347, true, (12007/125000)⟩, ⟨479, true, (80787/500000)⟩, ⟨569, true, (5227/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [3, 114, 108], ⟨24, true, (165409/500000)⟩⟩, ⟨.polynomial 28, [26, 113, 100], ⟨13, true, (343467/1000000)⟩⟩, ⟨.polynomial 29, [27, 112, 4], ⟨39, true, (445789/1000000)⟩⟩, ⟨.polynomial 30, [14, 115, 23], ⟨14, true, (202987/500000)⟩⟩, ⟨.polynomial 32, [118, 20, 50], ⟨48, true, (386589/1000000)⟩⟩, ⟨.polynomial 33, [118, 117, 14], ⟨15, true, (67083/200000)⟩⟩, ⟨.polynomial 34, [119, 116, 13], ⟨59, true, (22079/62500)⟩⟩, ⟨.polynomial 66, [17, 23, 8], ⟨58, true, (109257/250000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (109257/250000)⟩, ⟨59, true, (22079/62500)⟩, ⟨15, true, (67083/200000)⟩, ⟨48, true, (386589/1000000)⟩, ⟨14, true, (202987/500000)⟩, ⟨39, true, (445789/1000000)⟩, ⟨13, true, (343467/1000000)⟩, ⟨24, true, (165409/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [20, 114, 107], ⟨123, true, (1121/3125)⟩⟩, ⟨.polynomial 67, [17, 115, 18], ⟨125, true, (435853/1000000)⟩⟩, ⟨.polynomial 68, [117, 10, 11], ⟨258, true, (70453/200000)⟩⟩, ⟨.polynomial 69, [16, 109, 17], ⟨349, true, (35063/100000)⟩⟩, ⟨.polynomial 37, [33, 58, 104], ⟨148, true, (193013/500000)⟩⟩, ⟨.polynomial 38, [105, 26, 104], ⟨189, true, (166337/500000)⟩⟩, ⟨.polynomial 39, [9, 104], ⟨248, true, (30369/200000)⟩⟩, ⟨.polynomial 70, [62, 89], ⟨279, true, (188123/1000000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (188123/1000000)⟩, ⟨248, true, (30369/200000)⟩, ⟨189, true, (166337/500000)⟩, ⟨148, true, (193013/500000)⟩, ⟨349, true, (35063/100000)⟩, ⟨258, true, (70453/200000)⟩, ⟨125, true, (435853/1000000)⟩, ⟨123, true, (1121/3125)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨279, true, (188123/1000000)⟩, ⟨248, true, (30369/200000)⟩, ⟨189, true, (166337/500000)⟩, ⟨148, true, (193013/500000)⟩, ⟨349, true, (35063/100000)⟩, ⟨258, true, (70453/200000)⟩, ⟨125, true, (435853/1000000)⟩, ⟨123, true, (1121/3125)⟩, ⟨58, true, (109257/250000)⟩, ⟨59, true, (22079/62500)⟩, ⟨15, true, (67083/200000)⟩, ⟨14, true, (202987/500000)⟩, ⟨39, true, (445789/1000000)⟩, ⟨13, true, (343467/1000000)⟩, ⟨24, true, (165409/500000)⟩, ⟨278, true, (40841/250000)⟩, ⟨578, true, (95901/1000000)⟩, ⟨369, true, (97661/500000)⟩, ⟨27, true, (72409/500000)⟩, ⟨168, true, (128771/1000000)⟩, ⟨347, true, (12007/125000)⟩, ⟨479, true, (80787/500000)⟩, ⟨569, true, (5227/31250)⟩, ⟨156, true, (29883/200000)⟩, ⟨46, true, (6521/50000)⟩, ⟨236, true, (2159/12500)⟩, ⟨179, true, (73337/500000)⟩, ⟨138, true, (47043/250000)⟩, ⟨78, true, (33757/200000)⟩, ⟨38, true, (121431/1000000)⟩, ⟨149, true, (125969/1000000)⟩, ⟨146, true, (91277/500000)⟩, ⟨45, true, (190963/1000000)⟩, ⟨239, true, (59057/250000)⟩, ⟨36, true, (157467/1000000)⟩, ⟨28, true, (122059/1000000)⟩, ⟨468, true, (339007/1000000)⟩, ⟨389, true, (12081/40000)⟩, ⟨359, true, (85887/250000)⟩, ⟨245, true, (301781/1000000)⟩, ⟨235, true, (170519/500000)⟩, ⟨124, true, (22427/31250)⟩, ⟨89, true, (716331/1000000)⟩, ⟨249, true, (455983/1000000)⟩, ⟨289, true, (91443/200000)⟩, ⟨259, true, (132059/500000)⟩, ⟨37, true, (102067/500000)⟩, ⟨367, true, (35693/250000)⟩, ⟨457, true, (115781/1000000)⟩, ⟨378, true, (4641/40000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨249, false, (10551955369/12500000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 33, 34, 36, 38, 39, 41, 42, 44, 45, 46, 48, 49, 55, 56, 57, 58, 59, 60, 61, 65, 66, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [3, 51], ⟨489, true, (77471/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 92, 98, 19, 12, 42], ⟨147, true, (5257/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [75, 93, 99, 20, 12, 8, 82], ⟨157, true, (3241/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [76, 94, 100, 21, 12, 48, 81], ⟨579, true, (9849/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 91, 97, 104, 102, 44, 42], ⟨356, true, (7869/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [77, 92, 98, 105, 37, 44, 83], ⟨456, true, (154141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [77, 26, 103, 52, 102, 1, 0], ⟨567, true, (142849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 89, 102, 41, 35, 56, 82], ⟨678, true, (4287/40000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (4287/40000)⟩, ⟨567, true, (142849/1000000)⟩, ⟨456, true, (154141/1000000)⟩, ⟨356, true, (7869/20000)⟩, ⟨579, true, (9849/62500)⟩, ⟨157, true, (3241/15625)⟩, ⟨147, true, (5257/31250)⟩, ⟨489, true, (77471/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 90, 103, 42, 50, 45, 10], ⟨689, true, (368907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 32, 104, 105, 23, 48, 50], ⟨246, true, (368137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [76, 33, 105, 106, 107, 58, 8], ⟨467, true, (5353/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [75, 33, 104, 107, 109, 23], ⟨36, true, (157549/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [76, 34, 105, 108, 20, 54], ⟨68, true, (173509/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [77, 35, 106, 109, 48, 18, 57], ⟨268, true, (207111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 96, 103, 39, 57, 18, 44], ⟨469, true, (12961/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 36, 15, 106, 107, 100, 52], ⟨378, true, (29007/250000)⟩⟩]
def state48 : List Endpoint := [⟨378, true, (29007/250000)⟩, ⟨469, true, (12961/62500)⟩, ⟨268, true, (207111/1000000)⟩, ⟨68, true, (173509/1000000)⟩, ⟨36, true, (157549/1000000)⟩, ⟨467, true, (5353/50000)⟩, ⟨246, true, (368137/1000000)⟩, ⟨689, true, (368907/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [75, 32, 31, 106, 116, 112, 3], ⟨67, true, (102349/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 93, 104, 106, 109, 44, 54], ⟨368, true, (153129/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 92, 18, 33, 57, 97, 96], ⟨457, true, (14473/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 40, 100, 39, 101, 50, 95], ⟨167, true, (103761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [70, 13, 67, 103, 105, 99, 56], ⟨478, true, (1951/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 96, 37, 18, 16, 103, 3], ⟨367, true, (2232/15625)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [73, 96, 48, 97, 35, 51, 34], ⟨37, true, (25551/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [74, 97, 49, 98, 30, 115, 56], ⟨237, true, (4847/31250)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (4847/31250)⟩, ⟨37, true, (25551/125000)⟩, ⟨367, true, (2232/15625)⟩, ⟨478, true, (1951/15625)⟩, ⟨167, true, (103761/1000000)⟩, ⟨457, true, (14473/125000)⟩, ⟨368, true, (153129/1000000)⟩, ⟨67, true, (102349/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨237, true, (4847/31250)⟩, ⟨37, true, (25551/125000)⟩, ⟨367, true, (2232/15625)⟩, ⟨478, true, (1951/15625)⟩, ⟨167, true, (103761/1000000)⟩, ⟨457, true, (14473/125000)⟩, ⟨67, true, (102349/1000000)⟩, ⟨378, true, (29007/250000)⟩, ⟨469, true, (12961/62500)⟩, ⟨268, true, (207111/1000000)⟩, ⟨68, true, (173509/1000000)⟩, ⟨36, true, (157549/1000000)⟩, ⟨467, true, (5353/50000)⟩, ⟨246, true, (368137/1000000)⟩, ⟨689, true, (368907/1000000)⟩, ⟨678, true, (4287/40000)⟩, ⟨356, true, (7869/20000)⟩, ⟨579, true, (9849/62500)⟩, ⟨489, true, (77471/500000)⟩, ⟨248, true, (30369/200000)⟩, ⟨189, true, (166337/500000)⟩, ⟨125, true, (435853/1000000)⟩, ⟨123, true, (1121/3125)⟩, ⟨59, true, (22079/62500)⟩, ⟨14, true, (202987/500000)⟩, ⟨24, true, (165409/500000)⟩, ⟨369, true, (97661/500000)⟩, ⟨27, true, (72409/500000)⟩, ⟨168, true, (128771/1000000)⟩, ⟨46, true, (6521/50000)⟩, ⟨38, true, (121431/1000000)⟩, ⟨124, true, (22427/31250)⟩, ⟨89, true, (716331/1000000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨148, false, (741241/1000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨123, false, (316829703357/500000000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨48, false, (741241/1000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (131544100207/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 25, 26, 30, 31, 33, 35, 38, 41, 42, 43, 48, 53, 65, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 45, [23, 54], ⟨259, true, (264149/1000000)⟩⟩, ⟨.polynomial 46, [33, 55], ⟨289, true, (457341/1000000)⟩⟩, ⟨.polynomial 48, [33, 42], ⟨249, true, (228009/500000)⟩⟩, ⟨.polynomial 49, [9, 18], ⟨89, true, (358187/500000)⟩⟩, ⟨.polynomial 50, [16, 8], ⟨124, true, (717671/1000000)⟩⟩, ⟨.polynomial 52, [16, 80, 31], ⟨39, true, (445871/1000000)⟩⟩, ⟨.polynomial 0, [35, 81, 14], ⟨49, true, (107699/250000)⟩⟩, ⟨.polynomial 53, [84, 13, 11], ⟨17, true, (29911/100000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (29911/100000)⟩, ⟨49, true, (107699/250000)⟩, ⟨39, true, (445871/1000000)⟩, ⟨124, true, (717671/1000000)⟩, ⟨89, true, (358187/500000)⟩, ⟨249, true, (228009/500000)⟩, ⟨289, true, (457341/1000000)⟩, ⟨259, true, (264149/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [85, 18, 36], ⟨18, true, (4941/12500)⟩⟩, ⟨.polynomial 54, [9, 81, 74], ⟨235, true, (21319/62500)⟩⟩, ⟨.polynomial 55, [83, 82, 15], ⟨245, true, (37723/125000)⟩⟩, ⟨.polynomial 2, [82, 20, 39], ⟨128, true, (214441/500000)⟩⟩, ⟨.polynomial 57, [77, 75, 29], ⟨359, true, (10737/31250)⟩⟩, ⟨.polynomial 58, [20, 76, 69], ⟨389, true, (75507/250000)⟩⟩, ⟨.polynomial 73, [26, 17, 29], ⟨468, true, (339099/1000000)⟩⟩, ⟨.polynomial 3, [98, 38, 96, 95, 66], ⟨25, true, (121887/500000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (121887/500000)⟩, ⟨468, true, (339099/1000000)⟩, ⟨389, true, (75507/250000)⟩, ⟨359, true, (10737/31250)⟩, ⟨128, true, (214441/500000)⟩, ⟨245, true, (37723/125000)⟩, ⟨235, true, (21319/62500)⟩, ⟨18, true, (4941/12500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 4, [99, 12, 97, 46, 67], ⟨28, true, (122091/1000000)⟩⟩, ⟨.polynomial 5, [97, 92, 11, 95, 63], ⟨36, true, (78781/500000)⟩⟩, ⟨.polynomial 60, [40, 37, 92, 13, 59], ⟨234, true, (149447/1000000)⟩⟩, ⟨.polynomial 74, [0, 89, 41, 16, 63], ⟨239, true, (236293/1000000)⟩⟩, ⟨.polynomial 75, [45, 82, 44, 9, 64], ⟨45, true, (19101/100000)⟩⟩, ⟨.polynomial 8, [45, 94, 100, 16, 76], ⟨147, true, (6729/40000)⟩⟩, ⟨.polynomial 9, [17, 86, 93, 90, 67], ⟨146, true, (36511/200000)⟩⟩, ⟨.polynomial 11, [45, 82, 93, 89, 66], ⟨139, true, (29569/125000)⟩⟩]
def state52 : List Endpoint := [⟨139, true, (29569/125000)⟩, ⟨146, true, (36511/200000)⟩, ⟨147, true, (6729/40000)⟩, ⟨45, true, (19101/100000)⟩, ⟨239, true, (236293/1000000)⟩, ⟨234, true, (149447/1000000)⟩, ⟨36, true, (78781/500000)⟩, ⟨28, true, (122091/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 14, [7, 10, 20, 98, 63], ⟨38, true, (15181/125000)⟩⟩, ⟨.polynomial 15, [16, 81, 21, 82, 59], ⟨78, true, (168819/1000000)⟩⟩, ⟨.polynomial 16, [100, 46, 14, 12, 65], ⟨138, true, (37661/200000)⟩⟩, ⟨.polynomial 62, [50, 45, 23, 87, 76], ⟨589, true, (30019/200000)⟩⟩, ⟨.polynomial 17, [85, 21, 84, 52, 48, 107, 78], ⟨179, true, (36681/250000)⟩⟩, ⟨.polynomial 18, [51, 107, 93, 13, 100, 109, 77], ⟨236, true, (172727/1000000)⟩⟩, ⟨.polynomial 19, [19, 107, 92, 112, 25, 108, 73], ⟨46, true, (130421/1000000)⟩⟩, ⟨.polynomial 20, [20, 23, 93, 58, 52, 110, 75], ⟨57, true, (172443/1000000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (172443/1000000)⟩, ⟨46, true, (130421/1000000)⟩, ⟨236, true, (172727/1000000)⟩, ⟨179, true, (36681/250000)⟩, ⟨589, true, (30019/200000)⟩, ⟨138, true, (37661/200000)⟩, ⟨78, true, (168819/1000000)⟩, ⟨38, true, (15181/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 76, [98, 107, 96, 55, 48, 108, 83], ⟨156, true, (37363/250000)⟩⟩, ⟨.polynomial 63, [12, 102, 93, 115, 56, 46, 82], ⟨256, true, (193511/1000000)⟩⟩, ⟨.polynomial 21, [112, 10, 109, 100, 57, 98, 86], ⟨569, true, (16727/100000)⟩⟩, ⟨.polynomial 64, [7, 114, 31, 40, 58, 38, 82], ⟨479, true, (8081/50000)⟩⟩, ⟨.polynomial 77, [58, 39, 9, 109, 110, 14, 77], ⟨347, true, (19221/200000)⟩⟩, ⟨.polynomial 23, [12, 95, 23, 114, 33, 101, 88], ⟨168, true, (64389/500000)⟩⟩, ⟨.polynomial 24, [63, 95, 111, 29, 117, 26, 74], ⟨27, true, (144909/1000000)⟩⟩, ⟨.polynomial 78, [61, 53, 12, 108, 113, 97, 80], ⟨369, true, (97707/500000)⟩⟩]
def state54 : List Endpoint := [⟨369, true, (97707/500000)⟩, ⟨27, true, (144909/1000000)⟩, ⟨168, true, (64389/500000)⟩, ⟨347, true, (19221/200000)⟩, ⟨479, true, (8081/50000)⟩, ⟨569, true, (16727/100000)⟩, ⟨256, true, (193511/1000000)⟩, ⟨156, true, (37363/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨369, true, (97707/500000)⟩, ⟨27, true, (144909/1000000)⟩, ⟨168, true, (64389/500000)⟩, ⟨347, true, (19221/200000)⟩, ⟨479, true, (8081/50000)⟩, ⟨569, true, (16727/100000)⟩, ⟨256, true, (193511/1000000)⟩, ⟨156, true, (37363/250000)⟩, ⟨57, true, (172443/1000000)⟩, ⟨46, true, (130421/1000000)⟩, ⟨236, true, (172727/1000000)⟩, ⟨179, true, (36681/250000)⟩, ⟨138, true, (37661/200000)⟩, ⟨78, true, (168819/1000000)⟩, ⟨38, true, (15181/125000)⟩, ⟨146, true, (36511/200000)⟩, ⟨147, true, (6729/40000)⟩, ⟨45, true, (19101/100000)⟩, ⟨239, true, (236293/1000000)⟩, ⟨234, true, (149447/1000000)⟩, ⟨36, true, (78781/500000)⟩, ⟨28, true, (122091/1000000)⟩, ⟨468, true, (339099/1000000)⟩, ⟨389, true, (75507/250000)⟩, ⟨359, true, (10737/31250)⟩, ⟨245, true, (37723/125000)⟩, ⟨235, true, (21319/62500)⟩, ⟨124, true, (717671/1000000)⟩, ⟨89, true, (358187/500000)⟩, ⟨289, true, (457341/1000000)⟩, ⟨259, true, (264149/1000000)⟩, ⟨37, true, (25551/125000)⟩, ⟨367, true, (2232/15625)⟩, ⟨478, true, (1951/15625)⟩, ⟨457, true, (14473/125000)⟩, ⟨378, true, (29007/250000)⟩, ⟨467, true, (5353/50000)⟩, ⟨123, true, (1121/3125)⟩, ⟨59, true, (22079/62500)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨158, false, (405370644961/500000000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨129, false, (18819503877/40000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨24, false, (496945937/800000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 35, 36, 38, 39, 41, 42, 43, 45, 47, 52, 62, 63, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 79, [17, 59, 63, 13, 38, 33, 53], ⟨578, true, (95943/1000000)⟩⟩, ⟨.polynomial 26, [20, 61, 28, 36, 38, 34, 44], ⟨278, true, (10213/62500)⟩⟩, ⟨.polynomial 27, [3, 82, 77], ⟨24, true, (330909/1000000)⟩⟩, ⟨.polynomial 28, [23, 81, 70], ⟨13, true, (171781/500000)⟩⟩, ⟨.polynomial 29, [24, 81, 4], ⟨39, true, (55747/125000)⟩⟩, ⟨.polynomial 30, [14, 83, 20], ⟨14, true, (50747/125000)⟩⟩, ⟨.polynomial 32, [86, 19, 39], ⟨48, true, (386683/1000000)⟩⟩, ⟨.polynomial 33, [86, 85, 14], ⟨15, true, (83863/250000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (83863/250000)⟩, ⟨48, true, (386683/1000000)⟩, ⟨14, true, (50747/125000)⟩, ⟨39, true, (55747/125000)⟩, ⟨13, true, (171781/500000)⟩, ⟨24, true, (330909/1000000)⟩, ⟨278, true, (10213/62500)⟩, ⟨578, true, (95943/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 34, [87, 85, 13], ⟨59, true, (35327/100000)⟩⟩, ⟨.polynomial 66, [17, 22, 8], ⟨58, true, (87441/200000)⟩⟩, ⟨.polynomial 36, [20, 83, 77], ⟨123, true, (358727/1000000)⟩⟩, ⟨.polynomial 67, [17, 84, 18], ⟨125, true, (435963/1000000)⟩⟩, ⟨.polynomial 68, [86, 10, 11], ⟨258, true, (352351/1000000)⟩⟩, ⟨.polynomial 37, [29, 46, 73], ⟨148, true, (386089/1000000)⟩⟩, ⟨.polynomial 38, [74, 25, 73], ⟨189, true, (83181/250000)⟩⟩, ⟨.polynomial 39, [8, 73], ⟨248, true, (75941/500000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (75941/500000)⟩, ⟨189, true, (83181/250000)⟩, ⟨148, true, (386089/1000000)⟩, ⟨258, true, (352351/1000000)⟩, ⟨125, true, (435963/1000000)⟩, ⟨123, true, (358727/1000000)⟩, ⟨58, true, (87441/200000)⟩, ⟨59, true, (35327/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 44, [2, 56], ⟨489, true, (154967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [75, 92, 97, 18, 11, 44], ⟨147, true, (84113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [76, 93, 98, 19, 10, 6, 83], ⟨157, true, (103723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [77, 94, 99, 20, 10, 49, 82], ⟨579, true, (157589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 91, 97, 103, 101, 46, 44], ⟨356, true, (393497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [78, 92, 98, 104, 38, 46, 84], ⟨456, true, (154151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [78, 25, 102, 53, 101, 1, 0], ⟨567, true, (71439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [78, 90, 101, 43, 36, 58, 83], ⟨678, true, (5359/50000)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (5359/50000)⟩, ⟨567, true, (71439/500000)⟩, ⟨456, true, (154151/1000000)⟩, ⟨356, true, (393497/1000000)⟩, ⟨579, true, (157589/1000000)⟩, ⟨157, true, (103723/500000)⟩, ⟨147, true, (84113/500000)⟩, ⟨489, true, (154967/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 29, 101, 103, 105, 19], ⟨36, true, (157577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [75, 30, 102, 104, 15, 53], ⟨68, true, (86771/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [76, 31, 103, 105, 47, 13, 55], ⟨268, true, (41433/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [74, 26, 25, 101, 110, 106, 1], ⟨67, true, (102353/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [73, 89, 99, 101, 104, 40, 51], ⟨368, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 33, 95, 32, 96, 44, 90], ⟨167, true, (51881/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [69, 7, 62, 98, 100, 94, 52], ⟨478, true, (31219/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 91, 30, 12, 10, 98, 2], ⟨367, true, (71431/500000)⟩⟩]
def state58 : List Endpoint := [⟨367, true, (71431/500000)⟩, ⟨478, true, (31219/250000)⟩, ⟨167, true, (51881/500000)⟩, ⟨368, true, (38289/250000)⟩, ⟨67, true, (102353/1000000)⟩, ⟨268, true, (41433/200000)⟩, ⟨68, true, (86771/500000)⟩, ⟨36, true, (157577/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨367, true, (71431/500000)⟩, ⟨478, true, (31219/250000)⟩, ⟨167, true, (51881/500000)⟩, ⟨67, true, (102353/1000000)⟩, ⟨268, true, (41433/200000)⟩, ⟨68, true, (86771/500000)⟩, ⟨36, true, (157577/1000000)⟩, ⟨678, true, (5359/50000)⟩, ⟨579, true, (157589/1000000)⟩, ⟨147, true, (84113/500000)⟩, ⟨489, true, (154967/1000000)⟩, ⟨248, true, (75941/500000)⟩, ⟨189, true, (83181/250000)⟩, ⟨125, true, (435963/1000000)⟩, ⟨123, true, (358727/1000000)⟩, ⟨59, true, (35327/100000)⟩, ⟨14, true, (50747/125000)⟩, ⟨39, true, (55747/125000)⟩, ⟨13, true, (171781/500000)⟩, ⟨24, true, (330909/1000000)⟩, ⟨369, true, (97707/500000)⟩, ⟨27, true, (144909/1000000)⟩, ⟨168, true, (64389/500000)⟩, ⟨179, true, (36681/250000)⟩, ⟨38, true, (15181/125000)⟩, ⟨239, true, (236293/1000000)⟩, ⟨389, true, (75507/250000)⟩, ⟨245, true, (37723/125000)⟩, ⟨457, true, (14473/125000)⟩, ⟨378, true, (29007/250000)⟩, ⟨467, true, (5353/50000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨289, false, (85219467077/100000000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨125, false, (410270753787/500000000000)⟩, ⟨124, false, (868743/1000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨15, false, (648247127863/1000000000000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (576129641117/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 4, 5, 6, 7, 8, 12, 14, 15, 16, 17, 20, 21, 23, 26, 27, 28, 29, 32, 33, 34, 43, 46, 50, 55, 57, 66, 67, 68, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [32, 48, 23, 49, 18, 24, 17], ⟨37, true, (204463/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [33, 49, 24, 50, 15, 66, 26], ⟨237, true, (31023/200000)⟩⟩, ⟨.polynomial 49, [5, 9], ⟨89, true, (716383/1000000)⟩⟩, ⟨.polynomial 50, [33, 5], ⟨124, true, (89709/125000)⟩⟩, ⟨.polynomial 52, [10, 70, 24], ⟨39, true, (445991/1000000)⟩⟩, ⟨.polynomial 53, [72, 8, 7], ⟨17, true, (59823/200000)⟩⟩, ⟨.polynomial 71, [73, 11, 28], ⟨18, true, (9883/25000)⟩⟩, ⟨.polynomial 54, [5, 70, 64], ⟨235, true, (68223/200000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (68223/200000)⟩, ⟨18, true, (9883/25000)⟩, ⟨17, true, (59823/200000)⟩, ⟨39, true, (445991/1000000)⟩, ⟨124, true, (89709/125000)⟩, ⟨89, true, (716383/1000000)⟩, ⟨237, true, (31023/200000)⟩, ⟨37, true, (204463/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 2, [70, 12, 30], ⟨128, true, (428943/1000000)⟩⟩, ⟨.polynomial 57, [66, 64, 17], ⟨359, true, (343589/1000000)⟩⟩, ⟨.polynomial 73, [40, 11, 17], ⟨468, true, (84779/250000)⟩⟩, ⟨.polynomial 3, [84, 26, 82, 81, 55], ⟨25, true, (9751/40000)⟩⟩, ⟨.polynomial 4, [85, 9, 83, 36, 56], ⟨28, true, (61049/500000)⟩⟩, ⟨.polynomial 5, [83, 79, 8, 81, 53], ⟨36, true, (7879/50000)⟩⟩, ⟨.polynomial 60, [28, 25, 79, 10, 50], ⟨234, true, (29893/200000)⟩⟩, ⟨.polynomial 75, [34, 69, 31, 42, 54], ⟨45, true, (11939/62500)⟩⟩]
def state60 : List Endpoint := [⟨45, true, (11939/62500)⟩, ⟨234, true, (29893/200000)⟩, ⟨36, true, (7879/50000)⟩, ⟨28, true, (61049/500000)⟩, ⟨25, true, (9751/40000)⟩, ⟨468, true, (84779/250000)⟩, ⟨359, true, (343589/1000000)⟩, ⟨128, true, (428943/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 11, [30, 67, 77, 74, 54], ⟨139, true, (236553/1000000)⟩⟩, ⟨.polynomial 14, [4, 43, 14, 82, 52], ⟨38, true, (121451/1000000)⟩⟩, ⟨.polynomial 15, [11, 66, 15, 67, 50], ⟨78, true, (168827/1000000)⟩⟩, ⟨.polynomial 16, [84, 31, 10, 45, 54], ⟨138, true, (47083/250000)⟩⟩, ⟨.polynomial 62, [35, 30, 17, 72, 63], ⟨589, true, (37527/250000)⟩⟩, ⟨.polynomial 18, [35, 89, 77, 9, 83, 91, 63], ⟨236, true, (21591/125000)⟩⟩, ⟨.polynomial 20, [49, 16, 76, 43, 35, 91, 61], ⟨57, true, (172471/1000000)⟩⟩, ⟨.polynomial 21, [91, 6, 89, 81, 38, 79, 68], ⟨569, true, (20909/125000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (20909/125000)⟩, ⟨57, true, (172471/1000000)⟩, ⟨236, true, (21591/125000)⟩, ⟨589, true, (37527/250000)⟩, ⟨138, true, (47083/250000)⟩, ⟨78, true, (168827/1000000)⟩, ⟨38, true, (121451/1000000)⟩, ⟨139, true, (236553/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨569, true, (20909/125000)⟩, ⟨57, true, (172471/1000000)⟩, ⟨236, true, (21591/125000)⟩, ⟨589, true, (37527/250000)⟩, ⟨138, true, (47083/250000)⟩, ⟨78, true, (168827/1000000)⟩, ⟨38, true, (121451/1000000)⟩, ⟨45, true, (11939/62500)⟩, ⟨234, true, (29893/200000)⟩, ⟨36, true, (7879/50000)⟩, ⟨468, true, (84779/250000)⟩, ⟨359, true, (343589/1000000)⟩, ⟨235, true, (68223/200000)⟩, ⟨124, true, (89709/125000)⟩, ⟨89, true, (716383/1000000)⟩, ⟨37, true, (204463/1000000)⟩, ⟨367, true, (71431/500000)⟩, ⟨478, true, (31219/250000)⟩, ⟨147, true, (84113/500000)⟩, ⟨123, true, (358727/1000000)⟩, ⟨59, true, (35327/100000)⟩, ⟨389, true, (75507/250000)⟩, ⟨245, true, (37723/125000)⟩, ⟨457, true, (14473/125000)⟩, ⟨378, true, (29007/250000)⟩, ⟨467, true, (5353/50000)⟩, ⟨356, false, (179501/250000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨349, false, (193472379953/250000000000)⟩, ⟨134, false, (868743/1000000)⟩, ⟨128, false, (20276907773/25000000000)⟩, ⟨258, false, (50051483279/62500000000)⟩, ⟨59, false, (309096812717/500000000000)⟩, ⟨58, false, (436249/500000)⟩, ⟨49, false, (323417059/400000000)⟩, ⟨39, false, (411583480807/500000000000)⟩, ⟨13, false, (648247127863/1000000000000)⟩, ⟨34, false, (405446510451/500000000000)⟩, ⟨29, false, (18663186231/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (601482149951/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 16, 20, 21, 23, 24, 25, 33, 38, 39, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [3, 58, 14, 23, 20, 17, 33], ⟨479, true, (40407/250000)⟩⟩, ⟨.polynomial 77, [20, 18, 5, 54, 55, 19, 31], ⟨347, true, (48057/500000)⟩⟩, ⟨.polynomial 23, [8, 43, 23, 58, 16, 48, 37], ⟨168, true, (128779/1000000)⟩⟩, ⟨.polynomial 79, [10, 42, 46, 8, 23, 20, 37], ⟨578, true, (95951/1000000)⟩⟩, ⟨.polynomial 26, [12, 44, 17, 28, 23, 21, 33], ⟨278, true, (20427/125000)⟩⟩, ⟨.polynomial 34, [62, 60, 5], ⟨59, true, (44159/125000)⟩⟩, ⟨.polynomial 66, [7, 11, 2], ⟨58, true, (437249/1000000)⟩⟩, ⟨.polynomial 36, [9, 58, 53], ⟨123, true, (44841/125000)⟩⟩]
def state62 : List Endpoint := [⟨123, true, (44841/125000)⟩, ⟨58, true, (437249/1000000)⟩, ⟨59, true, (44159/125000)⟩, ⟨278, true, (20427/125000)⟩, ⟨578, true, (95951/1000000)⟩, ⟨168, true, (128779/1000000)⟩, ⟨347, true, (48057/500000)⟩, ⟨479, true, (40407/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 57, 63, 69, 67, 20, 19], ⟨356, true, (78701/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [47, 58, 64, 70, 16, 31, 52], ⟨456, true, (154153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [47, 8, 68, 25, 67, 1, 0], ⟨567, true, (142883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [47, 57, 67, 20, 16, 35, 51], ⟨678, true, (53591/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [44, 12, 67, 69, 5, 26], ⟨68, true, (3471/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [44, 9, 8, 65, 74, 70, 0], ⟨67, true, (51177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [42, 13, 59, 12, 6, 27, 64], ⟨127, true, (348367/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [41, 4, 31, 62, 63, 59, 25], ⟨478, true, (62439/500000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (62439/500000)⟩, ⟨127, true, (348367/1000000)⟩, ⟨67, true, (51177/500000)⟩, ⟨68, true, (3471/20000)⟩, ⟨678, true, (53591/500000)⟩, ⟨567, true, (142883/1000000)⟩, ⟨456, true, (154153/1000000)⟩, ⟨356, true, (78701/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨478, true, (62439/500000)⟩, ⟨127, true, (348367/1000000)⟩, ⟨67, true, (51177/500000)⟩, ⟨68, true, (3471/20000)⟩, ⟨678, true, (53591/500000)⟩, ⟨123, true, (44841/125000)⟩, ⟨59, true, (44159/125000)⟩, ⟨168, true, (128779/1000000)⟩, ⟨467, true, (5353/50000)⟩, ⟨189, false, (765488733/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 8, 10, 13, 41, 43, 55, 56, 58, 62, 63, 64, 65, 66, 67, 70, 72, 73, 74, 76] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [2, 4], ⟨89, true, (358193/500000)⟩⟩, ⟨.polynomial 71, [21, 4, 8], ⟨18, true, (395329/1000000)⟩⟩, ⟨.polynomial 73, [10, 2, 6], ⟨468, true, (4239/12500)⟩⟩, ⟨.polynomial 15, [1, 13, 2, 14, 12], ⟨78, true, (168829/1000000)⟩⟩, ⟨.polynomial 32, [26, 0, 4], ⟨48, true, (386707/1000000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (386707/1000000)⟩, ⟨78, true, (168829/1000000)⟩, ⟨468, true, (4239/12500)⟩, ⟨18, true, (395329/1000000)⟩, ⟨89, true, (358193/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-386707/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-358193/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-44159/125000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-44841/125000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-4239/12500),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-53591/500000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-348367/1000000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (386707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((386707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (358193/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((358193/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (44159/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((44159/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (44841/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((44841/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨468, true, (4239/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((4239/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨678, true, (53591/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((53591/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (348367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((348367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((128311/1000000),(402977/1000000)), ((74781/500000),(461357/1000000)), ((156017/250000),(874361/1000000)), ((4119/8000),(868501/1000000)), ((143073/250000),(874361/1000000)), ((123977/200000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((303399/1000000),(673769/1000000)), ((821701/1000000),1), ((25661/200000),(234581/500000)), ((167167/1000000),(234593/500000)), ((422277/500000),1)]

def box0 : Box := [((63751/500000),(407629/1000000)), ((29293/200000),(28851/62500)), ((311947/500000),(874543/1000000)), ((514209/1000000),(868743/1000000)), ((570907/1000000),(874543/1000000)), ((154939/250000),(868743/1000000)), ((149497/1000000),(75067/200000)), ((381873/1000000),(122937/200000)), ((432511/1000000),(781587/1000000)), ((301323/1000000),(135019/200000)), ((410537/500000),1), ((127733/1000000),(471439/1000000)), ((16601/100000),(234823/500000)), ((52743/62500),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(29293/200000)⟩, ⟨1,3,true,(514209/1000000)⟩, ⟨2,10,true,(410537/500000)⟩, ⟨2,13,true,(52743/62500)⟩, ⟨3,4,true,(570907/1000000)⟩, ⟨3,12,false,(234823/500000)⟩, ⟨4,11,true,(127733/1000000)⟩, ⟨5,1,false,(28851/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63751/500000),(101457/250000)), ((29293/200000),(28851/62500)), ((311947/500000),(13664/15625)), ((514209/1000000),(868743/1000000)), ((570907/1000000),(874543/1000000)), ((154939/250000),(108571/125000)), ((149497/1000000),(75067/200000)), ((38299/100000),(306869/500000)), ((432511/1000000),(781587/1000000)), ((302273/1000000),(135019/200000)), ((410537/500000),1), ((127733/1000000),(94003/200000)), ((83479/500000),(234823/500000)), ((52743/62500),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(83479/500000)⟩, ⟨7,2,false,(13664/15625)⟩, ⟨8,5,false,(108571/125000)⟩, ⟨9,11,false,(94003/200000)⟩, ⟨10,7,false,(306869/500000)⟩, ⟨11,9,true,(302273/1000000)⟩, ⟨12,0,false,(101457/250000)⟩, ⟨12,7,true,(38299/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127741/1000000),(101457/250000)), ((29293/200000),(28851/62500)), ((311947/500000),(13664/15625)), ((514209/1000000),(108571/125000)), ((570907/1000000),(13664/15625)), ((154939/250000),(108571/125000)), ((37511/250000),(74709/200000)), ((38299/100000),(306869/500000)), ((54223/125000),(97691/125000)), ((302273/1000000),(674637/1000000)), ((410537/500000),1), ((127733/1000000),(94003/200000)), ((83479/500000),(234823/500000)), ((52743/62500),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(674637/1000000)⟩, ⟨14,6,true,(37511/250000)⟩, ⟨15,6,false,(74709/200000)⟩, ⟨16,8,false,(97691/125000)⟩, ⟨17,8,true,(54223/125000)⟩, ⟨18,3,false,(108571/125000)⟩, ⟨19,4,false,(13664/15625)⟩, ⟨20,0,true,(127741/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127741/1000000),(101457/250000)), ((74393/500000),(28851/62500)), ((624031/1000000),(437233/500000)), ((12861/25000),(868553/1000000)), ((570907/1000000),(437233/500000)), ((619811/1000000),(868553/1000000)), ((37511/250000),(74709/200000)), ((38299/100000),(306869/500000)), ((54223/125000),(97691/125000)), ((302273/1000000),(674637/1000000)), ((410537/500000),1), ((127733/1000000),(94003/200000)), ((83479/500000),(234823/500000)), ((52743/62500),1)]
def cutGroup3 : List Cut := [⟨21,2,false,(437233/500000)⟩, ⟨22,4,false,(437233/500000)⟩, ⟨23,3,false,(868553/1000000)⟩, ⟨24,5,false,(868553/1000000)⟩, ⟨25,2,true,(624031/1000000)⟩, ⟨25,5,true,(619811/1000000)⟩, ⟨0,1,true,(74393/500000)⟩, ⟨1,3,true,(12861/25000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127741/1000000),(101457/250000)), ((74393/500000),(461449/1000000)), ((624031/1000000),(109299/125000)), ((12861/25000),(868553/1000000)), ((285983/500000),(437233/500000)), ((619811/1000000),(868553/1000000)), ((37511/250000),(74709/200000)), ((38299/100000),(306869/500000)), ((54223/125000),(97691/125000)), ((302273/1000000),(674637/1000000)), ((164259/200000),1), ((25631/200000),(94003/200000)), ((83543/500000),(234729/500000)), ((844123/1000000),1)]
def cutGroup4 : List Cut := [⟨2,10,true,(164259/200000)⟩, ⟨2,13,true,(844123/1000000)⟩, ⟨3,4,true,(285983/500000)⟩, ⟨3,12,false,(234729/500000)⟩, ⟨4,11,true,(25631/200000)⟩, ⟨5,1,false,(461449/1000000)⟩, ⟨6,12,true,(83543/500000)⟩, ⟨7,2,false,(109299/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((127741/1000000),(3237/8000)), ((74393/500000),(461449/1000000)), ((624031/1000000),(109299/125000)), ((12861/25000),(868553/1000000)), ((285983/500000),(437233/500000)), ((619811/1000000),(868529/1000000)), ((150829/1000000),(74709/200000)), ((95939/250000),(153283/250000)), ((54223/125000),(97691/125000)), ((302927/1000000),(337099/500000)), ((164259/200000),1), ((25631/200000),(7337/15625)), ((83543/500000),(234729/500000)), ((844123/1000000),1)]
def cutGroup5 : List Cut := [⟨8,5,false,(868529/1000000)⟩, ⟨9,11,false,(7337/15625)⟩, ⟨10,7,false,(153283/250000)⟩, ⟨11,9,true,(302927/1000000)⟩, ⟨12,0,false,(3237/8000)⟩, ⟨12,7,true,(95939/250000)⟩, ⟨13,9,false,(337099/500000)⟩, ⟨14,6,true,(150829/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16021/125000),(3237/8000)), ((74393/500000),(461449/1000000)), ((624031/1000000),(109299/125000)), ((12861/25000),(217129/250000)), ((285983/500000),(109299/125000)), ((619811/1000000),(868529/1000000)), ((150829/1000000),(4667/12500)), ((95939/250000),(153283/250000)), ((43439/100000),(390721/500000)), ((302927/1000000),(337099/500000)), ((164259/200000),1), ((16021/125000),(7337/15625)), ((83543/500000),(234729/500000)), ((844123/1000000),1)]
def cutGroup6 : List Cut := [⟨15,6,false,(4667/12500)⟩, ⟨16,8,false,(390721/500000)⟩, ⟨17,8,true,(43439/100000)⟩, ⟨18,3,false,(868529/1000000)⟩, ⟨19,4,false,(109299/125000)⟩, ⟨20,0,true,(16021/125000)⟩, ⟨26,11,true,(16021/125000)⟩, ⟨23,3,false,(217129/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16021/125000),(3237/8000)), ((74781/500000),(461449/1000000)), ((624057/1000000),(109299/125000)), ((4119/8000),(217129/250000)), ((143073/250000),(109299/125000)), ((619863/1000000),(217129/250000)), ((150829/1000000),(4667/12500)), ((95939/250000),(153283/250000)), ((43439/100000),(390721/500000)), ((302927/1000000),(337099/500000)), ((821701/1000000),1), ((16021/125000),(7337/15625)), ((83543/500000),(234729/500000)), ((422277/500000),1)]
def cutGroup7 : List Cut := [⟨24,5,false,(217129/250000)⟩, ⟨25,2,true,(624057/1000000)⟩, ⟨25,5,true,(619863/1000000)⟩, ⟨0,1,true,(74781/500000)⟩, ⟨1,3,true,(4119/8000)⟩, ⟨2,10,true,(821701/1000000)⟩, ⟨2,13,true,(422277/500000)⟩, ⟨3,4,true,(143073/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16021/125000),(3237/8000)), ((74781/500000),(461357/1000000)), ((624057/1000000),(874361/1000000)), ((4119/8000),(217129/250000)), ((143073/250000),(109299/125000)), ((619863/1000000),(868501/1000000)), ((150829/1000000),(4667/12500)), ((95939/250000),(3827/6250)), ((43439/100000),(390721/500000)), ((302927/1000000),(337099/500000)), ((821701/1000000),1), ((25661/200000),(234581/500000)), ((167167/1000000),(234593/500000)), ((422277/500000),1)]
def cutGroup8 : List Cut := [⟨3,12,false,(234593/500000)⟩, ⟨4,11,true,(25661/200000)⟩, ⟨5,1,false,(461357/1000000)⟩, ⟨6,12,true,(167167/1000000)⟩, ⟨7,2,false,(874361/1000000)⟩, ⟨8,5,false,(868501/1000000)⟩, ⟨9,11,false,(234581/500000)⟩, ⟨10,7,false,(3827/6250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16021/125000),(402977/1000000)), ((74781/500000),(461357/1000000)), ((624057/1000000),(874361/1000000)), ((4119/8000),(217129/250000)), ((143073/250000),(109299/125000)), ((619863/1000000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((303399/1000000),(673769/1000000)), ((821701/1000000),1), ((25661/200000),(234581/500000)), ((167167/1000000),(234593/500000)), ((422277/500000),1)]
def cutGroup9 : List Cut := [⟨11,9,true,(303399/1000000)⟩, ⟨12,0,false,(402977/1000000)⟩, ⟨12,7,true,(76983/200000)⟩, ⟨13,9,false,(673769/1000000)⟩, ⟨14,6,true,(151197/1000000)⟩, ⟨15,6,false,(373151/1000000)⟩, ⟨16,8,false,(390691/500000)⟩, ⟨17,8,true,(434647/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,3,false,(868501/1000000)⟩, ⟨19,4,false,(874361/1000000)⟩, ⟨20,0,true,(128311/1000000)⟩, ⟨25,2,true,(156017/250000)⟩, ⟨25,5,true,(123977/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck10
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmppmp
