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

/-! The scalar contradiction of the HA/RE route Rpmppmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmm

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

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨138, false, (7893852189/12500000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨14, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨25, false, (318084723021/500000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19873658687/62500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨289, true, (2503669561/10000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (126544366097/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨249, true, (395111381373/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (369387662027/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨39, true, (30595143677/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (646909829047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((646909829047/1000000000000))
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
    cap_seed hs (4,8,9) false (649626043017/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((649626043017/1000000000000))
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
    cap_seed hs (3,5,1) true (874883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874883/1000000))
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
    cap_seed hs (3,4,8) false (1399011027/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((1399011027/5000000000))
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
    cap_seed hs (2,3,5) true (184633/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((184633/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (20060560083/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((20060560083/31250000000))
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
    cap_seed hs (0,4,1) true (148657/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((148657/200000))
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
    cap_seed hs (0,2,5) true (318084723021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((318084723021/500000000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19873658687/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19873658687/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (125117/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125117/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (2503669561/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-2503669561/10000000000))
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
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (369387662027/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-369387662027/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,8) true (772285759/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmppm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-772285759/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,7⟩
def clause : Clause := [[(-1,[45, 17]), (1,[14, 57]), (-1,[47, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 5 7 8 9
def clause : Clause := [[(-1,[578, 139]), (-1,[789, 135]), (1,[589, 137]), (-1,[579, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (-1,[47, 289]), (1,[27, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (4,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 66, 61], ⟨147, false, (62151/125000)⟩⟩, ⟨.polynomial 1, [63, 60, 34], ⟨128, true, (9767/31250)⟩⟩, ⟨.polynomial 2, [97, 81, 92, 91, 25], ⟨25, true, (58563/250000)⟩⟩, ⟨.polynomial 3, [92, 78, 90, 84, 20], ⟨36, true, (67717/500000)⟩⟩, ⟨.polynomial 4, [90, 81, 88, 86, 26], ⟨57, true, (105309/1000000)⟩⟩, ⟨.polynomial 5, [76, 58, 75, 60, 8], ⟨234, true, (56961/500000)⟩⟩, ⟨.polynomial 5, [77, 59, 76, 61, 22], ⟨138, true, (112071/1000000)⟩⟩, ⟨.polynomial 6, [92, 73, 91, 75, 36], ⟨147, true, (72143/500000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (72143/500000)⟩, ⟨138, true, (112071/1000000)⟩, ⟨234, true, (56961/500000)⟩, ⟨57, true, (105309/1000000)⟩, ⟨36, true, (67717/500000)⟩, ⟨25, true, (58563/250000)⟩, ⟨128, true, (9767/31250)⟩, ⟨147, false, (62151/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [76, 56, 70, 63, 22], ⟨146, true, (86097/500000)⟩⟩, ⟨.polynomial 8, [73, 57, 71, 61, 23], ⟨156, true, (141147/1000000)⟩⟩, ⟨.polynomial 9, [81, 47, 70, 62, 21], ⟨139, true, (9041/40000)⟩⟩, ⟨.polynomial 10, [79, 48, 71, 56, 22], ⟨149, true, (122991/1000000)⟩⟩, ⟨.polynomial 11, [10, 49, 72, 50, 23], ⟨189, true, (143381/1000000)⟩⟩, ⟨.polynomial 12, [97, 74, 90, 79, 12], ⟨27, true, (10437/100000)⟩⟩, ⟨.polynomial 13, [50, 97, 44, 100, 49, 98, 35], ⟨579, true, (23321/250000)⟩⟩, ⟨.polynomial 14, [86, 96, 63, 12, 77, 104, 34], ⟨236, true, (9943/62500)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (9943/62500)⟩, ⟨579, true, (23321/250000)⟩, ⟨27, true, (10437/100000)⟩, ⟨189, true, (143381/1000000)⟩, ⟨149, true, (122991/1000000)⟩, ⟨139, true, (9041/40000)⟩, ⟨156, true, (141147/1000000)⟩, ⟨146, true, (86097/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [78, 96, 49, 13, 14, 97, 35], ⟨268, true, (65513/500000)⟩⟩, ⟨.polynomial 16, [65, 96, 49, 106, 6, 98, 36], ⟨369, true, (157911/1000000)⟩⟩, ⟨.polynomial 17, [65, 97, 48, 107, 64, 13, 36], ⟨379, true, (104637/1000000)⟩⟩, ⟨.polynomial 18, [88, 97, 64, 111, 87, 100, 30], ⟨46, true, (62481/500000)⟩⟩, ⟨.polynomial 19, [89, 97, 65, 6, 84, 104, 33], ⟨57, true, (148247/1000000)⟩⟩, ⟨.polynomial 20, [110, 81, 70, 114, 100, 92, 32], ⟨39, true, (329837/1000000)⟩⟩, ⟨.polynomial 21, [52, 74, 9, 73, 53, 72, 26], ⟨178, true, (52897/500000)⟩⟩, ⟨.polynomial 22, [104, 12, 98, 75, 102, 71, 47], ⟨569, true, (154099/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (154099/1000000)⟩, ⟨178, true, (52897/500000)⟩, ⟨39, true, (329837/1000000)⟩, ⟨57, true, (148247/1000000)⟩, ⟨46, true, (62481/500000)⟩, ⟨379, true, (104637/1000000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨268, true, (65513/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [60, 13, 54, 76, 9, 17, 24], ⟨137, true, (26191/200000)⟩⟩, ⟨.polynomial 24, [13, 8, 85, 65, 90, 58, 38], ⟨689, true, (4699/31250)⟩⟩, ⟨.polynomial 25, [95, 58, 71, 84, 94, 2, 37], ⟨469, true, (176581/1000000)⟩⟩, ⟨.polynomial 26, [116, 57, 106, 74, 5, 63, 31], ⟨78, true, (31599/200000)⟩⟩, ⟨.polynomial 27, [22, 5, 96, 75, 99, 67, 36], ⟨278, true, (11797/100000)⟩⟩, ⟨.polynomial 28, [97, 59, 17, 0, 89, 68, 41], ⟨178, true, (123447/1000000)⟩⟩, ⟨.polynomial 29, [124, 60, 96, 103, 114, 87, 32], ⟨27, true, (4629/40000)⟩⟩, ⟨.polynomial 30, [120, 61, 82, 104, 10, 77, 31], ⟨37, true, (73777/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (73777/500000)⟩, ⟨27, true, (4629/40000)⟩, ⟨178, true, (123447/1000000)⟩, ⟨278, true, (11797/100000)⟩, ⟨78, true, (31599/200000)⟩, ⟨469, true, (176581/1000000)⟩, ⟨689, true, (4699/31250)⟩, ⟨137, true, (26191/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [99, 62, 73, 89, 98, 6, 34], ⟨267, true, (9731/100000)⟩⟩, ⟨.polynomial 32, [2, 117, 99], ⟨24, true, (12069/40000)⟩⟩, ⟨.polynomial 33, [30, 109, 16], ⟨39, true, (77269/200000)⟩⟩, ⟨.polynomial 34, [15, 113, 26], ⟨14, true, (97539/250000)⟩⟩, ⟨.polynomial 35, [16, 111, 9], ⟨49, true, (394543/1000000)⟩⟩, ⟨.polynomial 36, [121, 9, 76], ⟨48, true, (68799/200000)⟩⟩, ⟨.polynomial 37, [119, 116, 28], ⟨15, true, (327147/1000000)⟩⟩, ⟨.polynomial 38, [120, 114, 15], ⟨59, true, (340099/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (340099/1000000)⟩, ⟨15, true, (327147/1000000)⟩, ⟨48, true, (68799/200000)⟩, ⟨49, true, (394543/1000000)⟩, ⟨14, true, (97539/250000)⟩, ⟨39, true, (77269/200000)⟩, ⟨24, true, (12069/40000)⟩, ⟨267, true, (9731/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (340099/1000000)⟩, ⟨15, true, (327147/1000000)⟩, ⟨48, true, (68799/200000)⟩, ⟨49, true, (394543/1000000)⟩, ⟨14, true, (97539/250000)⟩, ⟨39, true, (77269/200000)⟩, ⟨24, true, (12069/40000)⟩, ⟨267, true, (9731/100000)⟩, ⟨37, true, (73777/500000)⟩, ⟨27, true, (4629/40000)⟩, ⟨178, true, (123447/1000000)⟩, ⟨278, true, (11797/100000)⟩, ⟨78, true, (31599/200000)⟩, ⟨137, true, (26191/200000)⟩, ⟨57, true, (148247/1000000)⟩, ⟨379, true, (104637/1000000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨268, true, (65513/500000)⟩, ⟨236, true, (9943/62500)⟩, ⟨579, true, (23321/250000)⟩, ⟨149, true, (122991/1000000)⟩, ⟨139, true, (9041/40000)⟩, ⟨156, true, (141147/1000000)⟩, ⟨146, true, (86097/500000)⟩, ⟨147, true, (72143/500000)⟩, ⟨138, true, (112071/1000000)⟩, ⟨36, true, (67717/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨25, false, (318084723021/500000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨249, true, (395111381373/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 36, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79, 82, 83, 84, 85, 86, 88, 91, 92, 93, 94, 95, 96, 98, 100, 102, 103, 104, 105, 106, 108, 109, 110, 112, 114, 115, 116, 118, 121, 124, 126, 128, 129, 130, 131, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [18, 76, 67], ⟨123, true, (5392/15625)⟩⟩, ⟨.polynomial 40, [40, 81, 25], ⟨127, false, (315961/500000)⟩⟩, ⟨.polynomial 41, [79, 13, 61], ⟨258, true, (30397/100000)⟩⟩, ⟨.polynomial 42, [79, 10, 61], ⟨127, true, (28331/100000)⟩⟩, ⟨.polynomial 43, [80, 21, 61], ⟨128, true, (158513/500000)⟩⟩, ⟨.polynomial 44, [73, 20, 24], ⟨359, true, (290921/1000000)⟩⟩, ⟨.polynomial 45, [30, 67, 16], ⟨148, true, (360733/1000000)⟩⟩, ⟨.polynomial 46, [66, 26, 62], ⟨589, true, (69821/250000)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (69821/250000)⟩, ⟨148, true, (360733/1000000)⟩, ⟨359, true, (290921/1000000)⟩, ⟨128, true, (158513/500000)⟩, ⟨127, true, (28331/100000)⟩, ⟨258, true, (30397/100000)⟩, ⟨127, false, (315961/500000)⟩, ⟨123, true, (5392/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [10, 62], ⟨248, true, (133109/1000000)⟩⟩, ⟨.polynomial 48, [8, 7], ⟨237, true, (65961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 90, 100, 19, 14, 91], ⟨147, true, (160769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [65, 91, 101, 20, 14, 90], ⟨479, true, (58549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [66, 92, 102, 21, 99, 87, 32], ⟨179, true, (31529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 87, 99, 109, 106, 97, 7], ⟨356, true, (172391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [66, 88, 100, 110, 26, 25, 69], ⟨678, true, (110821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [66, 86, 105, 23, 16, 84, 80], ⟨157, true, (203829/1000000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (203829/1000000)⟩, ⟨678, true, (110821/1000000)⟩, ⟨356, true, (172391/500000)⟩, ⟨179, true, (31529/250000)⟩, ⟨479, true, (58549/500000)⟩, ⟨147, true, (160769/1000000)⟩, ⟨237, true, (65961/500000)⟩, ⟨248, true, (133109/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [66, 84, 30, 24, 18, 86, 79], ⟨478, true, (374/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [66, 84, 105, 43, 17, 11, 77], ⟨569, true, (156643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 85, 106, 44, 103, 33, 5], ⟨679, true, (67023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [66, 2, 31, 109, 19, 81, 11], ⟨579, true, (78047/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 42, 108, 109, 26, 102, 101], ⟨246, true, (343283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [66, 43, 109, 110, 116, 18, 16], ⟨268, true, (39847/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 44, 110, 111, 112, 86, 11], ⟨467, true, (102691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 5, 109, 112, 116, 28], ⟨36, true, (18433/125000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (18433/125000)⟩, ⟨467, true, (102691/1000000)⟩, ⟨268, true, (39847/250000)⟩, ⟨246, true, (343283/1000000)⟩, ⟨579, true, (78047/500000)⟩, ⟨679, true, (67023/500000)⟩, ⟨569, true, (156643/1000000)⟩, ⟨478, true, (374/3125)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [65, 92, 101, 14, 120, 0, 113], ⟨67, true, (49929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 93, 102, 15, 100, 46, 85], ⟨179, true, (133173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 49, 102, 5, 109, 96, 51], ⟨368, true, (100531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 16, 23, 107, 110, 97, 52], ⟨378, true, (297/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 12, 41, 96, 98, 91, 21], ⟨478, true, (121459/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [58, 84, 17, 0, 35, 124, 123], ⟨27, true, (161577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 85, 18, 1, 111, 25, 105], ⟨127, true, (69053/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 86, 19, 2, 54, 88, 87], ⟨167, true, (104337/1000000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (104337/1000000)⟩, ⟨127, true, (69053/200000)⟩, ⟨27, true, (161577/1000000)⟩, ⟨478, true, (121459/1000000)⟩, ⟨378, true, (297/3125)⟩, ⟨368, true, (100531/1000000)⟩, ⟨179, true, (133173/1000000)⟩, ⟨67, true, (49929/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (104337/1000000)⟩, ⟨127, true, (69053/200000)⟩, ⟨27, true, (161577/1000000)⟩, ⟨478, true, (121459/1000000)⟩, ⟨378, true, (297/3125)⟩, ⟨368, true, (100531/1000000)⟩, ⟨179, true, (133173/1000000)⟩, ⟨67, true, (49929/500000)⟩, ⟨36, true, (18433/125000)⟩, ⟨467, true, (102691/1000000)⟩, ⟨268, true, (39847/250000)⟩, ⟨579, true, (78047/500000)⟩, ⟨679, true, (67023/500000)⟩, ⟨569, true, (156643/1000000)⟩, ⟨157, true, (203829/1000000)⟩, ⟨678, true, (110821/1000000)⟩, ⟨356, true, (172391/500000)⟩, ⟨248, true, (133109/1000000)⟩, ⟨123, true, (5392/15625)⟩, ⟨59, true, (340099/1000000)⟩, ⟨14, true, (97539/250000)⟩, ⟨39, true, (77269/200000)⟩, ⟨178, true, (123447/1000000)⟩, ⟨78, true, (31599/200000)⟩, ⟨57, true, (148247/1000000)⟩, ⟨379, true, (104637/1000000)⟩, ⟨369, true, (157911/1000000)⟩, ⟨139, true, (9041/40000)⟩, ⟨138, true, (112071/1000000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨25, false, (318084723021/500000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (80357307671/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 23, 31, 32, 36, 37, 42, 44, 46, 47, 48, 53, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 22, 60, 14, 83, 18, 82], ⟨237, true, (75063/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [30, 58, 12, 61, 91, 90, 22], ⟨37, true, (41587/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 59, 13, 62, 71, 30, 29], ⟨137, true, (194643/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 60, 14, 63, 19, 8, 29], ⟨367, true, (143893/1000000)⟩⟩, ⟨.polynomial 49, [23, 58], ⟨259, true, (10151/40000)⟩⟩, ⟨.polynomial 50, [85, 42], ⟨249, true, (43977/100000)⟩⟩, ⟨.polynomial 51, [15, 6], ⟨124, true, (356939/500000)⟩⟩, ⟨.polynomial 52, [9, 94, 86], ⟨24, true, (347577/1000000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (347577/1000000)⟩, ⟨124, true, (356939/500000)⟩, ⟨249, true, (43977/100000)⟩, ⟨259, true, (10151/40000)⟩, ⟨367, true, (143893/1000000)⟩, ⟨137, true, (194643/1000000)⟩, ⟨37, true, (41587/200000)⟩, ⟨237, true, (75063/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [16, 92, 34], ⟨39, true, (3187/8000)⟩⟩, ⟨.polynomial 54, [96, 32, 12], ⟨48, true, (186227/500000)⟩⟩, ⟨.polynomial 55, [96, 94, 23], ⟨59, true, (342643/1000000)⟩⟩, ⟨.polynomial 56, [96, 18, 11], ⟨17, true, (59439/200000)⟩⟩, ⟨.polynomial 57, [19, 96, 24], ⟨79, true, (40863/125000)⟩⟩, ⟨.polynomial 58, [12, 90, 81], ⟨235, true, (168063/500000)⟩⟩, ⟨.polynomial 1, [90, 24, 73], ⟨128, true, (86347/250000)⟩⟩, ⟨.polynomial 59, [86, 11, 24], ⟨346, true, (5306/15625)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (5306/15625)⟩, ⟨128, true, (86347/250000)⟩, ⟨235, true, (168063/500000)⟩, ⟨79, true, (40863/125000)⟩, ⟨17, true, (59439/200000)⟩, ⟨59, true, (342643/1000000)⟩, ⟨48, true, (186227/500000)⟩, ⟨39, true, (3187/8000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [84, 41, 27], ⟨359, true, (353731/1000000)⟩⟩, ⟨.polynomial 61, [26, 20, 32], ⟨468, true, (334971/1000000)⟩⟩, ⟨.polynomial 62, [78, 29, 75], ⟨589, true, (171047/500000)⟩⟩, ⟨.polynomial 2, [114, 8, 110, 109, 69], ⟨25, true, (30179/125000)⟩⟩, ⟨.polynomial 3, [110, 104, 11, 106, 65], ⟨36, true, (9329/62500)⟩⟩, ⟨.polynomial 63, [39, 38, 103, 14, 59], ⟨234, true, (27489/200000)⟩⟩, ⟨.polynomial 5, [40, 92, 104, 94, 66], ⟨138, true, (60823/500000)⟩⟩, ⟨.polynomial 6, [43, 102, 110, 16, 79], ⟨147, true, (163717/1000000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (163717/1000000)⟩, ⟨138, true, (60823/500000)⟩, ⟨234, true, (27489/200000)⟩, ⟨36, true, (9329/62500)⟩, ⟨25, true, (30179/125000)⟩, ⟨589, true, (171047/500000)⟩, ⟨468, true, (334971/1000000)⟩, ⟨359, true, (353731/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [17, 91, 100, 96, 66], ⟨146, true, (87537/500000)⟩⟩, ⟨.polynomial 9, [43, 86, 100, 94, 64], ⟨139, true, (233507/1000000)⟩⟩, ⟨.polynomial 10, [19, 87, 101, 91, 65], ⟨149, true, (125241/1000000)⟩⟩, ⟨.polynomial 14, [45, 113, 94, 7, 103, 117, 74], ⟨236, true, (84783/500000)⟩⟩, ⟨.polynomial 17, [32, 17, 85, 118, 94, 52, 74], ⟨379, true, (116777/1000000)⟩⟩, ⟨.polynomial 18, [110, 114, 94, 122, 22, 115, 68], ⟨46, true, (127213/1000000)⟩⟩, ⟨.polynomial 19, [111, 18, 95, 32, 108, 117, 71], ⟨57, true, (32539/200000)⟩⟩, ⟨.polynomial 64, [1, 16, 13, 125, 21, 107, 72], ⟨68, true, (126239/1000000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (126239/1000000)⟩, ⟨57, true, (32539/200000)⟩, ⟨46, true, (127213/1000000)⟩, ⟨379, true, (116777/1000000)⟩, ⟨236, true, (84783/500000)⟩, ⟨149, true, (125241/1000000)⟩, ⟨139, true, (233507/1000000)⟩, ⟨146, true, (87537/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [122, 106, 15, 125, 21, 4, 82], ⟨256, true, (177977/1000000)⟩⟩, ⟨.polynomial 22, [119, 7, 117, 102, 22, 100, 84], ⟨569, true, (164271/1000000)⟩⟩, ⟨.polynomial 66, [7, 6, 109, 18, 28, 101, 75], ⟨369, true, (36097/200000)⟩⟩, ⟨.polynomial 67, [30, 122, 24, 114, 126, 99, 90], ⟨479, true, (5119/40000)⟩⟩, ⟨.polynomial 68, [126, 94, 19, 121, 25, 103, 86], ⟨156, true, (146153/1000000)⟩⟩, ⟨.polynomial 24, [10, 47, 112, 19, 31, 96, 78], ⟨689, true, (177537/1000000)⟩⟩, ⟨.polynomial 26, [128, 95, 27, 42, 29, 98, 70], ⟨78, true, (176267/1000000)⟩⟩, ⟨.polynomial 27, [17, 61, 32, 43, 57, 42, 75], ⟨278, true, (145797/1000000)⟩⟩]
def state13 : List Endpoint := [⟨278, true, (145797/1000000)⟩, ⟨78, true, (176267/1000000)⟩, ⟨689, true, (177537/1000000)⟩, ⟨156, true, (146153/1000000)⟩, ⟨479, true, (5119/40000)⟩, ⟨369, true, (36097/200000)⟩, ⟨569, true, (164271/1000000)⟩, ⟨256, true, (177977/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨278, true, (145797/1000000)⟩, ⟨78, true, (176267/1000000)⟩, ⟨689, true, (177537/1000000)⟩, ⟨156, true, (146153/1000000)⟩, ⟨479, true, (5119/40000)⟩, ⟨369, true, (36097/200000)⟩, ⟨569, true, (164271/1000000)⟩, ⟨256, true, (177977/1000000)⟩, ⟨68, true, (126239/1000000)⟩, ⟨57, true, (32539/200000)⟩, ⟨46, true, (127213/1000000)⟩, ⟨379, true, (116777/1000000)⟩, ⟨236, true, (84783/500000)⟩, ⟨149, true, (125241/1000000)⟩, ⟨139, true, (233507/1000000)⟩, ⟨146, true, (87537/500000)⟩, ⟨147, true, (163717/1000000)⟩, ⟨138, true, (60823/500000)⟩, ⟨36, true, (9329/62500)⟩, ⟨589, true, (171047/500000)⟩, ⟨128, true, (86347/250000)⟩, ⟨235, true, (168063/500000)⟩, ⟨79, true, (40863/125000)⟩, ⟨24, true, (347577/1000000)⟩, ⟨124, true, (356939/500000)⟩, ⟨249, true, (43977/100000)⟩, ⟨137, true, (194643/1000000)⟩, ⟨37, true, (41587/200000)⟩, ⟨237, true, (75063/500000)⟩, ⟨127, true, (69053/200000)⟩, ⟨27, true, (161577/1000000)⟩, ⟨478, true, (121459/1000000)⟩, ⟨179, true, (133173/1000000)⟩, ⟨579, true, (78047/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨34, false, (81244366827/100000000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 26, 27, 32, 33, 34, 37, 38, 39, 41, 42, 43, 46, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [24, 61, 13, 0, 78, 31, 45], ⟨178, true, (69683/500000)⟩⟩, ⟨.polynomial 33, [19, 85, 6], ⟨39, true, (422749/1000000)⟩⟩, ⟨.polynomial 34, [12, 87, 17], ⟨14, true, (395287/1000000)⟩⟩, ⟨.polynomial 36, [90, 4, 34], ⟨48, true, (195363/500000)⟩⟩, ⟨.polynomial 37, [90, 89, 7], ⟨15, true, (332153/1000000)⟩⟩, ⟨.polynomial 38, [91, 89, 11], ⟨59, true, (350271/1000000)⟩⟩, ⟨.polynomial 69, [14, 90, 8], ⟨89, true, (49597/125000)⟩⟩, ⟨.polynomial 39, [19, 86, 77], ⟨123, true, (177783/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (177783/500000)⟩, ⟨89, true, (49597/125000)⟩, ⟨59, true, (350271/1000000)⟩, ⟨15, true, (332153/1000000)⟩, ⟨48, true, (195363/500000)⟩, ⟨14, true, (395287/1000000)⟩, ⟨39, true, (422749/1000000)⟩, ⟨178, true, (69683/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [15, 87, 11], ⟨125, true, (41713/100000)⟩⟩, ⟨.polynomial 41, [89, 9, 73], ⟨258, true, (331797/1000000)⟩⟩, ⟨.polynomial 71, [84, 21, 14], ⟨349, true, (42219/125000)⟩⟩, ⟨.polynomial 44, [82, 22, 44], ⟨359, true, (365871/1000000)⟩⟩, ⟨.polynomial 45, [28, 43, 11], ⟨148, true, (212271/500000)⟩⟩, ⟨.polynomial 47, [9, 73], ⟨248, true, (18899/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 95, 101, 44, 11, 38], ⟨147, true, (82239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 92, 99, 108, 105, 36, 3], ⟨356, true, (197061/500000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (197061/500000)⟩, ⟨147, true, (82239/500000)⟩, ⟨248, true, (18899/125000)⟩, ⟨148, true, (212271/500000)⟩, ⟨359, true, (365871/1000000)⟩, ⟨349, true, (42219/125000)⟩, ⟨258, true, (331797/1000000)⟩, ⟨125, true, (41713/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 93, 100, 109, 17, 16, 77], ⟨678, true, (119953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [75, 91, 104, 44, 12, 89, 86], ⟨157, true, (102201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 89, 27, 45, 14, 91, 85], ⟨478, true, (15581/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 89, 104, 37, 13, 7, 84], ⟨569, true, (168817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 90, 105, 38, 42, 31, 52], ⟨679, true, (150591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [75, 2, 22, 108, 15, 87, 40], ⟨579, true, (16731/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [74, 25, 107, 108, 45, 104, 46], ⟨246, true, (178303/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [75, 26, 108, 109, 115, 13, 43], ⟨268, true, (2616/15625)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (2616/15625)⟩, ⟨246, true, (178303/500000)⟩, ⟨579, true, (16731/100000)⟩, ⟨679, true, (150591/1000000)⟩, ⟨569, true, (168817/1000000)⟩, ⟨478, true, (15581/125000)⟩, ⟨157, true, (102201/500000)⟩, ⟨678, true, (119953/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [76, 27, 109, 110, 111, 92, 9], ⟨467, true, (51611/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [75, 5, 109, 111, 115, 23], ⟨36, true, (152911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [74, 97, 106, 54, 119, 0, 112], ⟨67, true, (1571/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [75, 98, 107, 55, 105, 41, 92], ⟨179, true, (26823/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 98, 107, 40, 53, 17, 41], ⟨469, true, (40319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 44, 108, 6, 112, 102, 46], ⟨368, true, (6547/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 15, 59, 111, 113, 103, 47], ⟨378, true, (1501/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 35, 42, 105, 23, 55, 109], ⟨127, true, (178533/500000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (178533/500000)⟩, ⟨378, true, (1501/15625)⟩, ⟨368, true, (6547/62500)⟩, ⟨469, true, (40319/200000)⟩, ⟨179, true, (26823/200000)⟩, ⟨67, true, (1571/15625)⟩, ⟨36, true, (152911/1000000)⟩, ⟨467, true, (51611/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 36, 43, 106, 102, 47, 94], ⟨167, true, (2107/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 15, 59, 104, 106, 100, 20], ⟨478, true, (64121/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [70, 95, 38, 0, 57, 126, 125], ⟨27, true, (85011/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [70, 34, 99, 17, 56, 27, 118], ⟨237, true, (41193/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 97, 14, 100, 108, 53, 50], ⟨137, true, (202541/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 98, 15, 101, 21, 7, 42], ⟨367, true, (157239/1000000)⟩⟩, ⟨.polynomial 50, [62, 80], ⟨249, true, (226183/500000)⟩⟩, ⟨.polynomial 51, [14, 6], ⟨124, true, (357711/500000)⟩⟩]
def state18 : List Endpoint := [⟨124, true, (357711/500000)⟩, ⟨249, true, (226183/500000)⟩, ⟨367, true, (157239/1000000)⟩, ⟨137, true, (202541/1000000)⟩, ⟨237, true, (41193/250000)⟩, ⟨27, true, (85011/500000)⟩, ⟨478, true, (64121/500000)⟩, ⟨167, true, (2107/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨124, true, (357711/500000)⟩, ⟨249, true, (226183/500000)⟩, ⟨367, true, (157239/1000000)⟩, ⟨137, true, (202541/1000000)⟩, ⟨237, true, (41193/250000)⟩, ⟨27, true, (85011/500000)⟩, ⟨478, true, (64121/500000)⟩, ⟨167, true, (2107/20000)⟩, ⟨127, true, (178533/500000)⟩, ⟨378, true, (1501/15625)⟩, ⟨469, true, (40319/200000)⟩, ⟨179, true, (26823/200000)⟩, ⟨67, true, (1571/15625)⟩, ⟨36, true, (152911/1000000)⟩, ⟨467, true, (51611/500000)⟩, ⟨268, true, (2616/15625)⟩, ⟨246, true, (178303/500000)⟩, ⟨579, true, (16731/100000)⟩, ⟨679, true, (150591/1000000)⟩, ⟨569, true, (168817/1000000)⟩, ⟨678, true, (119953/1000000)⟩, ⟨248, true, (18899/125000)⟩, ⟨125, true, (41713/100000)⟩, ⟨123, true, (177783/500000)⟩, ⟨89, true, (49597/125000)⟩, ⟨14, true, (395287/1000000)⟩, ⟨178, true, (69683/500000)⟩, ⟨78, true, (176267/1000000)⟩, ⟨479, true, (5119/40000)⟩, ⟨369, true, (36097/200000)⟩, ⟨57, true, (32539/200000)⟩, ⟨46, true, (127213/1000000)⟩, ⟨379, true, (116777/1000000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 31, 32, 33, 37, 39, 41, 44, 45, 49, 50, 51, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [5, 85, 79], ⟨24, true, (178011/500000)⟩⟩, ⟨.polynomial 53, [14, 83, 30], ⟨39, true, (106599/250000)⟩⟩, ⟨.polynomial 54, [87, 29, 8], ⟨48, true, (397509/1000000)⟩⟩, ⟨.polynomial 72, [34, 85, 13], ⟨49, true, (26363/62500)⟩⟩, ⟨.polynomial 55, [88, 86, 23], ⟨59, true, (354817/1000000)⟩⟩, ⟨.polynomial 56, [88, 17, 12], ⟨17, true, (149447/500000)⟩⟩, ⟨.polynomial 57, [18, 88, 24], ⟨79, true, (68827/200000)⟩⟩, ⟨.polynomial 58, [11, 85, 76], ⟨235, true, (87693/250000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (87693/250000)⟩, ⟨79, true, (68827/200000)⟩, ⟨17, true, (149447/500000)⟩, ⟨59, true, (354817/1000000)⟩, ⟨49, true, (26363/62500)⟩, ⟨48, true, (397509/1000000)⟩, ⟨39, true, (106599/250000)⟩, ⟨24, true, (178011/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [85, 23, 69], ⟨128, true, (22089/62500)⟩⟩, ⟨.polynomial 59, [81, 11, 23], ⟨346, true, (353461/1000000)⟩⟩, ⟨.polynomial 60, [79, 42, 27], ⟨359, true, (377087/1000000)⟩⟩, ⟨.polynomial 61, [25, 17, 31], ⟨468, true, (351417/1000000)⟩⟩, ⟨.polynomial 73, [18, 40, 71], ⟨489, true, (349217/1000000)⟩⟩, ⟨.polynomial 62, [75, 30, 72], ⟨589, true, (35331/100000)⟩⟩, ⟨.polynomial 2, [107, 9, 103, 102, 68], ⟨25, true, (48561/200000)⟩⟩, ⟨.polynomial 3, [103, 97, 13, 99, 64], ⟨36, true, (153457/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (153457/1000000)⟩, ⟨25, true, (48561/200000)⟩, ⟨589, true, (35331/100000)⟩, ⟨489, true, (349217/1000000)⟩, ⟨468, true, (351417/1000000)⟩, ⟨359, true, (377087/1000000)⟩, ⟨346, true, (353461/1000000)⟩, ⟨128, true, (22089/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [39, 37, 97, 16, 58], ⟨234, true, (29439/200000)⟩⟩, ⟨.polynomial 5, [40, 88, 98, 90, 65], ⟨138, true, (30791/250000)⟩⟩, ⟨.polynomial 6, [43, 97, 103, 18, 76], ⟨147, true, (164707/1000000)⟩⟩, ⟨.polynomial 7, [19, 87, 96, 92, 65], ⟨146, true, (87649/500000)⟩⟩, ⟨.polynomial 9, [43, 83, 96, 90, 63], ⟨139, true, (117347/500000)⟩⟩, ⟨.polynomial 10, [21, 84, 97, 88, 64], ⟨149, true, (15677/125000)⟩⟩, ⟨.polynomial 74, [109, 9, 46, 93, 75], ⟨389, true, (46669/500000)⟩⟩, ⟨.polynomial 14, [46, 107, 91, 8, 100, 111, 74], ⟨236, true, (171261/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (171261/1000000)⟩, ⟨389, true, (46669/500000)⟩, ⟨149, true, (15677/125000)⟩, ⟨139, true, (117347/500000)⟩, ⟨146, true, (87649/500000)⟩, ⟨147, true, (164707/1000000)⟩, ⟨138, true, (30791/250000)⟩, ⟨234, true, (29439/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [33, 19, 83, 112, 1, 54, 74], ⟨379, true, (30029/250000)⟩⟩, ⟨.polynomial 18, [105, 108, 92, 116, 25, 109, 68], ⟨46, true, (31847/250000)⟩⟩, ⟨.polynomial 19, [106, 20, 93, 31, 48, 111, 71], ⟨57, true, (166153/1000000)⟩⟩, ⟨.polynomial 64, [1, 18, 15, 119, 24, 104, 72], ⟨68, true, (131927/1000000)⟩⟩, ⟨.polynomial 75, [114, 103, 92, 119, 23, 44, 80], ⟨256, true, (186897/1000000)⟩⟩, ⟨.polynomial 76, [114, 18, 22, 103, 25, 98, 85], ⟨479, true, (134137/1000000)⟩⟩, ⟨.polynomial 66, [8, 6, 106, 20, 31, 98, 75], ⟨369, true, (37313/200000)⟩⟩, ⟨.polynomial 68, [119, 91, 20, 114, 26, 99, 85], ⟨156, true, (150161/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (150161/1000000)⟩, ⟨369, true, (37313/200000)⟩, ⟨479, true, (134137/1000000)⟩, ⟨256, true, (186897/1000000)⟩, ⟨68, true, (131927/1000000)⟩, ⟨57, true, (166153/1000000)⟩, ⟨46, true, (31847/250000)⟩, ⟨379, true, (30029/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [10, 47, 108, 20, 33, 93, 77], ⟨689, true, (46339/250000)⟩⟩, ⟨.polynomial 26, [121, 92, 28, 42, 31, 95, 69], ⟨78, true, (18207/100000)⟩⟩, ⟨.polynomial 27, [17, 60, 34, 43, 57, 40, 74], ⟨278, true, (19391/125000)⟩⟩, ⟨.polynomial 28, [35, 94, 13, 0, 111, 41, 79], ⟨178, true, (28633/200000)⟩⟩, ⟨.polynomial 33, [20, 118, 5], ⟨39, true, (216511/500000)⟩⟩, ⟨.polynomial 34, [11, 120, 17], ⟨14, true, (197843/500000)⟩⟩, ⟨.polynomial 36, [123, 4, 44], ⟨48, true, (25207/62500)⟩⟩, ⟨.polynomial 37, [123, 122, 7], ⟨15, true, (336161/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (336161/1000000)⟩, ⟨48, true, (25207/62500)⟩, ⟨14, true, (197843/500000)⟩, ⟨39, true, (216511/500000)⟩, ⟨178, true, (28633/200000)⟩, ⟨278, true, (19391/125000)⟩, ⟨78, true, (18207/100000)⟩, ⟨689, true, (46339/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨15, true, (336161/1000000)⟩, ⟨48, true, (25207/62500)⟩, ⟨14, true, (197843/500000)⟩, ⟨39, true, (216511/500000)⟩, ⟨178, true, (28633/200000)⟩, ⟨278, true, (19391/125000)⟩, ⟨78, true, (18207/100000)⟩, ⟨689, true, (46339/250000)⟩, ⟨156, true, (150161/1000000)⟩, ⟨369, true, (37313/200000)⟩, ⟨479, true, (134137/1000000)⟩, ⟨256, true, (186897/1000000)⟩, ⟨68, true, (131927/1000000)⟩, ⟨57, true, (166153/1000000)⟩, ⟨46, true, (31847/250000)⟩, ⟨379, true, (30029/250000)⟩, ⟨236, true, (171261/1000000)⟩, ⟨149, true, (15677/125000)⟩, ⟨139, true, (117347/500000)⟩, ⟨146, true, (87649/500000)⟩, ⟨147, true, (164707/1000000)⟩, ⟨138, true, (30791/250000)⟩, ⟨36, true, (153457/1000000)⟩, ⟨589, true, (35331/100000)⟩, ⟨128, true, (22089/62500)⟩, ⟨235, true, (87693/250000)⟩, ⟨79, true, (68827/200000)⟩, ⟨59, true, (354817/1000000)⟩, ⟨24, true, (178011/500000)⟩, ⟨124, true, (357711/500000)⟩, ⟨249, true, (226183/500000)⟩, ⟨137, true, (202541/1000000)⟩, ⟨237, true, (41193/250000)⟩, ⟨27, true, (85011/500000)⟩, ⟨478, true, (64121/500000)⟩, ⟨127, true, (178533/500000)⟩, ⟨179, true, (26823/200000)⟩, ⟨579, true, (16731/100000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 31, 32, 33, 35, 39, 40, 41, 43, 44, 45, 46, 48, 51, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [12, 87, 7], ⟨89, true, (410283/1000000)⟩⟩, ⟨.polynomial 39, [17, 83, 74], ⟨123, true, (357261/1000000)⟩⟩, ⟨.polynomial 70, [13, 84, 10], ⟨125, true, (215029/500000)⟩⟩, ⟨.polynomial 41, [86, 8, 70], ⟨258, true, (42641/125000)⟩⟩, ⟨.polynomial 71, [81, 19, 14], ⟨349, true, (347253/1000000)⟩⟩, ⟨.polynomial 44, [79, 20, 42], ⟨359, true, (190213/500000)⟩⟩, ⟨.polynomial 45, [26, 40, 10], ⟨148, true, (218057/500000)⟩⟩, ⟨.polynomial 47, [8, 70], ⟨248, true, (78031/500000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (78031/500000)⟩, ⟨148, true, (218057/500000)⟩, ⟨359, true, (190213/500000)⟩, ⟨349, true, (347253/1000000)⟩, ⟨258, true, (42641/125000)⟩, ⟨125, true, (215029/500000)⟩, ⟨123, true, (357261/1000000)⟩, ⟨89, true, (410283/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [42, 52], ⟨347, true, (46583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [72, 93, 99, 42, 11, 38], ⟨147, true, (82383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [73, 94, 100, 43, 10, 7, 82], ⟨157, true, (25703/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 91, 98, 107, 104, 36, 5], ⟨356, true, (405849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [74, 92, 99, 108, 18, 17, 76], ⟨678, true, (15369/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [73, 86, 101, 35, 40, 7, 81], ⟨569, true, (171549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 87, 102, 36, 40, 29, 50], ⟨679, true, (155457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [73, 49, 21, 105, 42, 84, 38], ⟨579, true, (85371/500000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (85371/500000)⟩, ⟨679, true, (155457/1000000)⟩, ⟨569, true, (171549/1000000)⟩, ⟨678, true, (15369/125000)⟩, ⟨356, true, (405849/1000000)⟩, ⟨157, true, (25703/125000)⟩, ⟨147, true, (82383/500000)⟩, ⟨347, true, (46583/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 24, 104, 105, 44, 101, 45], ⟨246, true, (359199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [73, 25, 105, 106, 112, 13, 41], ⟨268, true, (42477/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [74, 26, 106, 107, 108, 89, 8], ⟨467, true, (103263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [73, 5, 106, 108, 112, 22], ⟨36, true, (154449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [72, 94, 103, 52, 116, 0, 109], ⟨67, true, (100737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 95, 104, 53, 102, 39, 89], ⟨179, true, (26853/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 95, 104, 38, 52, 17, 39], ⟨469, true, (5123/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 42, 105, 6, 109, 99, 44], ⟨368, true, (21093/200000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (21093/200000)⟩, ⟨469, true, (5123/25000)⟩, ⟨179, true, (26853/200000)⟩, ⟨67, true, (100737/1000000)⟩, ⟨36, true, (154449/1000000)⟩, ⟨467, true, (103263/1000000)⟩, ⟨268, true, (42477/250000)⟩, ⟨246, true, (359199/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 14, 59, 108, 110, 100, 45], ⟨378, true, (96227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 35, 40, 16, 23, 54, 106], ⟨127, true, (360077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 36, 41, 17, 99, 45, 91], ⟨167, true, (52869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 16, 58, 101, 103, 97, 20], ⟨478, true, (2023/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [68, 92, 38, 0, 56, 123, 122], ⟨27, true, (42893/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [68, 33, 96, 18, 54, 27, 115], ⟨237, true, (42171/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 94, 14, 97, 105, 51, 48], ⟨137, true, (203793/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 95, 15, 98, 19, 7, 40], ⟨367, true, (160307/1000000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (160307/1000000)⟩, ⟨137, true, (203793/1000000)⟩, ⟨237, true, (42171/250000)⟩, ⟨27, true, (42893/250000)⟩, ⟨478, true, (2023/15625)⟩, ⟨167, true, (52869/500000)⟩, ⟨127, true, (360077/1000000)⟩, ⟨378, true, (96227/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨367, true, (160307/1000000)⟩, ⟨137, true, (203793/1000000)⟩, ⟨237, true, (42171/250000)⟩, ⟨27, true, (42893/250000)⟩, ⟨478, true, (2023/15625)⟩, ⟨167, true, (52869/500000)⟩, ⟨127, true, (360077/1000000)⟩, ⟨378, true, (96227/1000000)⟩, ⟨469, true, (5123/25000)⟩, ⟨179, true, (26853/200000)⟩, ⟨67, true, (100737/1000000)⟩, ⟨36, true, (154449/1000000)⟩, ⟨467, true, (103263/1000000)⟩, ⟨268, true, (42477/250000)⟩, ⟨246, true, (359199/1000000)⟩, ⟨579, true, (85371/500000)⟩, ⟨679, true, (155457/1000000)⟩, ⟨569, true, (171549/1000000)⟩, ⟨678, true, (15369/125000)⟩, ⟨347, true, (46583/500000)⟩, ⟨248, true, (78031/500000)⟩, ⟨125, true, (215029/500000)⟩, ⟨123, true, (357261/1000000)⟩, ⟨89, true, (410283/1000000)⟩, ⟨14, true, (197843/500000)⟩, ⟨178, true, (28633/200000)⟩, ⟨78, true, (18207/100000)⟩, ⟨369, true, (37313/200000)⟩, ⟨479, true, (134137/1000000)⟩, ⟨57, true, (166153/1000000)⟩, ⟨46, true, (31847/250000)⟩, ⟨379, true, (30029/250000)⟩, ⟨124, true, (357711/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 29, 30, 31, 34, 36, 38, 41, 42, 45, 46, 47, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [32, 41], ⟨249, true, (14167/31250)⟩⟩, ⟨.polynomial 51, [13, 6], ⟨124, true, (715851/1000000)⟩⟩, ⟨.polynomial 52, [5, 86, 80], ⟨24, true, (89393/250000)⟩⟩, ⟨.polynomial 53, [14, 84, 30], ⟨39, true, (217007/500000)⟩⟩, ⟨.polynomial 54, [88, 30, 8], ⟨48, true, (202271/500000)⟩⟩, ⟨.polynomial 72, [35, 86, 13], ⟨49, true, (106327/250000)⟩⟩, ⟨.polynomial 55, [89, 87, 23], ⟨59, true, (357549/1000000)⟩⟩, ⟨.polynomial 56, [89, 17, 12], ⟨17, true, (11979/40000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (11979/40000)⟩, ⟨59, true, (357549/1000000)⟩, ⟨49, true, (106327/250000)⟩, ⟨48, true, (202271/500000)⟩, ⟨39, true, (217007/500000)⟩, ⟨24, true, (89393/250000)⟩, ⟨124, true, (715851/1000000)⟩, ⟨249, true, (14167/31250)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [18, 89, 24], ⟨79, true, (174597/500000)⟩⟩, ⟨.polynomial 58, [11, 86, 78], ⟨235, true, (88671/250000)⟩⟩, ⟨.polynomial 1, [86, 23, 71], ⟨128, true, (88977/250000)⟩⟩, ⟨.polynomial 59, [30, 11, 23], ⟨346, true, (5574/15625)⟩⟩, ⟨.polynomial 60, [81, 43, 27], ⟨359, true, (191929/500000)⟩⟩, ⟨.polynomial 61, [25, 17, 31], ⟨468, true, (355687/1000000)⟩⟩, ⟨.polynomial 73, [18, 42, 73], ⟨489, true, (356609/1000000)⟩⟩, ⟨.polynomial 62, [77, 30, 74], ⟨589, true, (178371/500000)⟩⟩]
def state29 : List Endpoint := [⟨589, true, (178371/500000)⟩, ⟨489, true, (356609/1000000)⟩, ⟨468, true, (355687/1000000)⟩, ⟨359, true, (191929/500000)⟩, ⟨346, true, (5574/15625)⟩, ⟨128, true, (88977/250000)⟩, ⟨235, true, (88671/250000)⟩, ⟨79, true, (174597/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 2, [108, 9, 104, 103, 70], ⟨25, true, (121557/500000)⟩⟩, ⟨.polynomial 3, [104, 98, 13, 100, 66], ⟨36, true, (154597/1000000)⟩⟩, ⟨.polynomial 63, [40, 38, 98, 16, 60], ⟨234, true, (149687/1000000)⟩⟩, ⟨.polynomial 5, [41, 90, 99, 91, 67], ⟨138, true, (123409/1000000)⟩⟩, ⟨.polynomial 6, [44, 98, 104, 18, 78], ⟨147, true, (16483/100000)⟩⟩, ⟨.polynomial 7, [19, 89, 97, 93, 67], ⟨146, true, (548/3125)⟩⟩, ⟨.polynomial 9, [44, 85, 97, 92, 65], ⟨139, true, (46977/200000)⟩⟩, ⟨.polynomial 10, [21, 86, 98, 90, 66], ⟨149, true, (15683/125000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (15683/125000)⟩, ⟨139, true, (46977/200000)⟩, ⟨146, true, (548/3125)⟩, ⟨147, true, (16483/100000)⟩, ⟨138, true, (123409/1000000)⟩, ⟨234, true, (149687/1000000)⟩, ⟨36, true, (154597/1000000)⟩, ⟨25, true, (121557/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 74, [110, 9, 47, 95, 77], ⟨389, true, (95953/1000000)⟩⟩, ⟨.polynomial 14, [47, 108, 93, 8, 101, 112, 76], ⟨236, true, (42887/250000)⟩⟩, ⟨.polynomial 17, [33, 19, 85, 113, 1, 55, 76], ⟨379, true, (2427/20000)⟩⟩, ⟨.polynomial 18, [106, 109, 94, 117, 25, 110, 70], ⟨46, true, (31859/250000)⟩⟩, ⟨.polynomial 19, [107, 20, 95, 31, 49, 112, 73], ⟨57, true, (41989/250000)⟩⟩, ⟨.polynomial 64, [1, 18, 15, 120, 24, 105, 74], ⟨68, true, (1669/12500)⟩⟩, ⟨.polynomial 75, [115, 104, 94, 120, 23, 44, 82], ⟨256, true, (94613/500000)⟩⟩, ⟨.polynomial 76, [115, 18, 22, 104, 25, 100, 87], ⟨479, true, (8497/62500)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (8497/62500)⟩, ⟨256, true, (94613/500000)⟩, ⟨68, true, (1669/12500)⟩, ⟨57, true, (41989/250000)⟩, ⟨46, true, (31859/250000)⟩, ⟨379, true, (2427/20000)⟩, ⟨236, true, (42887/250000)⟩, ⟨389, true, (95953/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [8, 6, 107, 20, 31, 100, 77], ⟨369, true, (46943/250000)⟩⟩, ⟨.polynomial 68, [120, 93, 20, 115, 26, 101, 87], ⟨156, true, (151233/1000000)⟩⟩, ⟨.polynomial 24, [10, 47, 109, 20, 33, 95, 79], ⟨689, true, (187199/1000000)⟩⟩, ⟨.polynomial 26, [122, 94, 28, 42, 31, 97, 71], ⟨78, true, (183517/1000000)⟩⟩, ⟨.polynomial 27, [17, 61, 34, 43, 58, 40, 76], ⟨278, true, (157119/1000000)⟩⟩, ⟨.polynomial 28, [35, 96, 13, 0, 112, 41, 81], ⟨178, true, (71959/500000)⟩⟩, ⟨.polynomial 33, [20, 119, 5], ⟨39, true, (435369/1000000)⟩⟩, ⟨.polynomial 34, [11, 121, 17], ⟨14, true, (98949/250000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (98949/250000)⟩, ⟨39, true, (435369/1000000)⟩, ⟨178, true, (71959/500000)⟩, ⟨278, true, (157119/1000000)⟩, ⟨78, true, (183517/1000000)⟩, ⟨689, true, (187199/1000000)⟩, ⟨156, true, (151233/1000000)⟩, ⟨369, true, (46943/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨14, true, (98949/250000)⟩, ⟨39, true, (435369/1000000)⟩, ⟨178, true, (71959/500000)⟩, ⟨278, true, (157119/1000000)⟩, ⟨78, true, (183517/1000000)⟩, ⟨689, true, (187199/1000000)⟩, ⟨156, true, (151233/1000000)⟩, ⟨369, true, (46943/250000)⟩, ⟨479, true, (8497/62500)⟩, ⟨256, true, (94613/500000)⟩, ⟨68, true, (1669/12500)⟩, ⟨57, true, (41989/250000)⟩, ⟨46, true, (31859/250000)⟩, ⟨379, true, (2427/20000)⟩, ⟨236, true, (42887/250000)⟩, ⟨149, true, (15683/125000)⟩, ⟨139, true, (46977/200000)⟩, ⟨146, true, (548/3125)⟩, ⟨147, true, (16483/100000)⟩, ⟨138, true, (123409/1000000)⟩, ⟨36, true, (154597/1000000)⟩, ⟨589, true, (178371/500000)⟩, ⟨128, true, (88977/250000)⟩, ⟨235, true, (88671/250000)⟩, ⟨79, true, (174597/500000)⟩, ⟨59, true, (357549/1000000)⟩, ⟨24, true, (89393/250000)⟩, ⟨124, true, (715851/1000000)⟩, ⟨249, true, (14167/31250)⟩, ⟨137, true, (203793/1000000)⟩, ⟨237, true, (42171/250000)⟩, ⟨27, true, (42893/250000)⟩, ⟨478, true, (2023/15625)⟩, ⟨127, true, (360077/1000000)⟩, ⟨179, true, (26853/200000)⟩, ⟨579, true, (85371/500000)⟩, ⟨347, true, (46583/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 29, 30, 31, 33, 37, 38, 39, 41, 42, 43, 44, 46, 49, 55, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [88, 4, 32], ⟨48, true, (405989/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 7], ⟨15, true, (337233/1000000)⟩⟩, ⟨.polynomial 69, [12, 87, 7], ⟨89, true, (413719/1000000)⟩⟩, ⟨.polynomial 39, [17, 83, 75], ⟨123, true, (89387/250000)⟩⟩, ⟨.polynomial 70, [13, 84, 10], ⟨125, true, (433459/1000000)⟩⟩, ⟨.polynomial 41, [86, 8, 71], ⟨258, true, (343119/1000000)⟩⟩, ⟨.polynomial 71, [42, 19, 14], ⟨349, true, (87617/250000)⟩⟩, ⟨.polynomial 44, [80, 20, 42], ⟨359, true, (96273/250000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (96273/250000)⟩, ⟨349, true, (87617/250000)⟩, ⟨258, true, (343119/1000000)⟩, ⟨125, true, (433459/1000000)⟩, ⟨123, true, (89387/250000)⟩, ⟨89, true, (413719/1000000)⟩, ⟨15, true, (337233/1000000)⟩, ⟨48, true, (405989/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [26, 40, 10], ⟨148, true, (21911/50000)⟩⟩, ⟨.polynomial 47, [8, 71], ⟨248, true, (78549/500000)⟩⟩, ⟨.polynomial 77, [42, 53], ⟨347, true, (94059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 93, 99, 42, 11, 38], ⟨147, true, (82423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 94, 100, 43, 10, 7, 83], ⟨157, true, (206287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 91, 98, 107, 104, 36, 5], ⟨356, true, (81827/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 92, 99, 108, 18, 17, 77], ⟨678, true, (123633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 87, 101, 35, 40, 7, 82], ⟨569, true, (172607/1000000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (172607/1000000)⟩, ⟨678, true, (123633/1000000)⟩, ⟨356, true, (81827/200000)⟩, ⟨157, true, (206287/1000000)⟩, ⟨147, true, (82423/500000)⟩, ⟨347, true, (94059/1000000)⟩, ⟨248, true, (78549/500000)⟩, ⟨148, true, (21911/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 88, 102, 36, 40, 29, 50], ⟨679, true, (31401/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [74, 49, 21, 105, 42, 85, 38], ⟨579, true, (2151/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 24, 104, 105, 44, 101, 45], ⟨246, true, (89937/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [74, 25, 105, 106, 112, 13, 41], ⟨268, true, (42637/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 26, 106, 107, 108, 90, 8], ⟨467, true, (51637/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 5, 106, 108, 112, 22], ⟨36, true, (387/2500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 95, 103, 52, 116, 0, 109], ⟨67, true, (50391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [74, 96, 104, 53, 102, 39, 90], ⟨179, true, (134289/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (134289/1000000)⟩, ⟨67, true, (50391/500000)⟩, ⟨36, true, (387/2500)⟩, ⟨467, true, (51637/500000)⟩, ⟨268, true, (42637/250000)⟩, ⟨246, true, (89937/250000)⟩, ⟨579, true, (2151/12500)⟩, ⟨679, true, (31401/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 96, 104, 38, 52, 17, 39], ⟨469, true, (102781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 13, 58, 107, 109, 100, 44], ⟨378, true, (96253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 34, 39, 15, 22, 53, 105], ⟨127, true, (361071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 35, 40, 16, 99, 44, 91], ⟨167, true, (52939/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 15, 57, 101, 103, 97, 19], ⟨478, true, (4053/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [68, 92, 37, 0, 55, 122, 121], ⟨27, true, (10741/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [68, 32, 96, 17, 53, 26, 114], ⟨237, true, (169649/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 94, 13, 97, 105, 50, 47], ⟨137, true, (40799/200000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (40799/200000)⟩, ⟨237, true, (169649/1000000)⟩, ⟨27, true, (10741/62500)⟩, ⟨478, true, (4053/31250)⟩, ⟨167, true, (52939/500000)⟩, ⟨127, true, (361071/1000000)⟩, ⟨378, true, (96253/1000000)⟩, ⟨469, true, (102781/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨137, true, (40799/200000)⟩, ⟨237, true, (169649/1000000)⟩, ⟨27, true, (10741/62500)⟩, ⟨478, true, (4053/31250)⟩, ⟨167, true, (52939/500000)⟩, ⟨127, true, (361071/1000000)⟩, ⟨378, true, (96253/1000000)⟩, ⟨469, true, (102781/500000)⟩, ⟨179, true, (134289/1000000)⟩, ⟨67, true, (50391/500000)⟩, ⟨36, true, (387/2500)⟩, ⟨467, true, (51637/500000)⟩, ⟨268, true, (42637/250000)⟩, ⟨246, true, (89937/250000)⟩, ⟨579, true, (2151/12500)⟩, ⟨679, true, (31401/200000)⟩, ⟨569, true, (172607/1000000)⟩, ⟨678, true, (123633/1000000)⟩, ⟨356, true, (81827/200000)⟩, ⟨347, true, (94059/1000000)⟩, ⟨248, true, (78549/500000)⟩, ⟨125, true, (433459/1000000)⟩, ⟨123, true, (89387/250000)⟩, ⟨89, true, (413719/1000000)⟩, ⟨14, true, (98949/250000)⟩, ⟨178, true, (71959/500000)⟩, ⟨78, true, (183517/1000000)⟩, ⟨369, true, (46943/250000)⟩, ⟨479, true, (8497/62500)⟩, ⟨57, true, (41989/250000)⟩, ⟨46, true, (31859/250000)⟩, ⟨379, true, (2427/20000)⟩, ⟨59, true, (357549/1000000)⟩, ⟨124, true, (715851/1000000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 27, 28, 29, 32, 34, 36, 39, 40, 43, 44, 45, 57, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [32, 58], ⟨259, true, (66699/250000)⟩⟩, ⟨.polynomial 50, [34, 43], ⟨249, true, (28351/62500)⟩⟩, ⟨.polynomial 51, [13, 6], ⟨124, true, (358001/500000)⟩⟩, ⟨.polynomial 52, [5, 88, 82], ⟨24, true, (11183/31250)⟩⟩, ⟨.polynomial 53, [14, 86, 31], ⟨39, true, (108893/250000)⟩⟩, ⟨.polynomial 54, [90, 31, 8], ⟨48, true, (406213/1000000)⟩⟩, ⟨.polynomial 72, [36, 88, 13], ⟨49, true, (212999/500000)⟩⟩, ⟨.polynomial 55, [91, 89, 23], ⟨59, true, (358607/1000000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (358607/1000000)⟩, ⟨49, true, (212999/500000)⟩, ⟨48, true, (406213/1000000)⟩, ⟨39, true, (108893/250000)⟩, ⟨24, true, (11183/31250)⟩, ⟨124, true, (358001/500000)⟩, ⟨249, true, (28351/62500)⟩, ⟨259, true, (66699/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [91, 17, 12], ⟨17, true, (14983/50000)⟩⟩, ⟨.polynomial 57, [18, 91, 24], ⟨79, true, (350787/1000000)⟩⟩, ⟨.polynomial 58, [11, 88, 80], ⟨235, true, (355649/1000000)⟩⟩, ⟨.polynomial 1, [88, 23, 73], ⟨128, true, (89137/250000)⟩⟩, ⟨.polynomial 60, [82, 43, 26], ⟨359, true, (38643/100000)⟩⟩, ⟨.polynomial 61, [24, 16, 30], ⟨468, true, (356603/1000000)⟩⟩, ⟨.polynomial 73, [17, 42, 74], ⟨489, true, (44831/125000)⟩⟩, ⟨.polynomial 62, [78, 29, 75], ⟨589, true, (1119/3125)⟩⟩]
def state38 : List Endpoint := [⟨589, true, (1119/3125)⟩, ⟨489, true, (44831/125000)⟩, ⟨468, true, (356603/1000000)⟩, ⟨359, true, (38643/100000)⟩, ⟨128, true, (89137/250000)⟩, ⟨235, true, (355649/1000000)⟩, ⟨79, true, (350787/1000000)⟩, ⟨17, true, (14983/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [109, 8, 105, 104, 71], ⟨25, true, (243233/1000000)⟩⟩, ⟨.polynomial 3, [105, 99, 12, 101, 67], ⟨36, true, (15483/100000)⟩⟩, ⟨.polynomial 63, [40, 38, 99, 15, 61], ⟨234, true, (37553/250000)⟩⟩, ⟨.polynomial 5, [41, 91, 100, 92, 68], ⟨138, true, (123451/1000000)⟩⟩, ⟨.polynomial 6, [44, 99, 105, 17, 79], ⟨147, true, (41217/250000)⟩⟩, ⟨.polynomial 7, [18, 90, 98, 94, 68], ⟨146, true, (87691/500000)⟩⟩, ⟨.polynomial 9, [44, 86, 98, 93, 66], ⟨139, true, (117459/500000)⟩⟩, ⟨.polynomial 10, [20, 87, 99, 91, 67], ⟨149, true, (62741/500000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (62741/500000)⟩, ⟨139, true, (117459/500000)⟩, ⟨146, true, (87691/500000)⟩, ⟨147, true, (41217/250000)⟩, ⟨138, true, (123451/1000000)⟩, ⟨234, true, (37553/250000)⟩, ⟨36, true, (15483/100000)⟩, ⟨25, true, (243233/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 74, [111, 9, 47, 96, 78], ⟨389, true, (48319/500000)⟩⟩, ⟨.polynomial 14, [47, 109, 94, 8, 102, 113, 77], ⟨236, true, (85803/500000)⟩⟩, ⟨.polynomial 17, [32, 18, 86, 114, 1, 55, 77], ⟨379, true, (60903/500000)⟩⟩, ⟨.polynomial 18, [107, 110, 95, 118, 24, 111, 71], ⟨46, true, (127453/1000000)⟩⟩, ⟨.polynomial 19, [108, 19, 96, 30, 49, 113, 74], ⟨57, true, (84211/500000)⟩⟩, ⟨.polynomial 64, [1, 17, 15, 121, 23, 106, 75], ⟨68, true, (133897/1000000)⟩⟩, ⟨.polynomial 75, [116, 105, 95, 121, 22, 43, 83], ⟨256, true, (47483/250000)⟩⟩, ⟨.polynomial 76, [116, 18, 21, 105, 24, 101, 88], ⟨479, true, (136527/1000000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (136527/1000000)⟩, ⟨256, true, (47483/250000)⟩, ⟨68, true, (133897/1000000)⟩, ⟨57, true, (84211/500000)⟩, ⟨46, true, (127453/1000000)⟩, ⟨379, true, (60903/500000)⟩, ⟨236, true, (85803/500000)⟩, ⟨389, true, (48319/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [96, 6, 108, 50, 31, 101, 76], ⟨369, true, (188589/1000000)⟩⟩, ⟨.polynomial 68, [121, 94, 20, 116, 25, 102, 88], ⟨156, true, (151643/1000000)⟩⟩, ⟨.polynomial 24, [10, 46, 110, 20, 32, 96, 80], ⟨689, true, (93809/500000)⟩⟩, ⟨.polynomial 26, [123, 95, 27, 41, 30, 98, 72], ⟨78, true, (183877/1000000)⟩⟩, ⟨.polynomial 27, [17, 61, 33, 42, 58, 39, 77], ⟨278, true, (157509/1000000)⟩⟩, ⟨.polynomial 28, [34, 97, 13, 0, 113, 40, 82], ⟨178, true, (144069/1000000)⟩⟩, ⟨.polynomial 33, [20, 120, 5], ⟨39, true, (436419/1000000)⟩⟩, ⟨.polynomial 34, [11, 122, 17], ⟨14, true, (79167/200000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (79167/200000)⟩, ⟨39, true, (436419/1000000)⟩, ⟨178, true, (144069/1000000)⟩, ⟨278, true, (157509/1000000)⟩, ⟨78, true, (183877/1000000)⟩, ⟨689, true, (93809/500000)⟩, ⟨156, true, (151643/1000000)⟩, ⟨369, true, (188589/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨14, true, (79167/200000)⟩, ⟨39, true, (436419/1000000)⟩, ⟨178, true, (144069/1000000)⟩, ⟨278, true, (157509/1000000)⟩, ⟨78, true, (183877/1000000)⟩, ⟨689, true, (93809/500000)⟩, ⟨156, true, (151643/1000000)⟩, ⟨369, true, (188589/1000000)⟩, ⟨479, true, (136527/1000000)⟩, ⟨256, true, (47483/250000)⟩, ⟨68, true, (133897/1000000)⟩, ⟨57, true, (84211/500000)⟩, ⟨46, true, (127453/1000000)⟩, ⟨379, true, (60903/500000)⟩, ⟨236, true, (85803/500000)⟩, ⟨149, true, (62741/500000)⟩, ⟨139, true, (117459/500000)⟩, ⟨146, true, (87691/500000)⟩, ⟨147, true, (41217/250000)⟩, ⟨138, true, (123451/1000000)⟩, ⟨36, true, (15483/100000)⟩, ⟨589, true, (1119/3125)⟩, ⟨128, true, (89137/250000)⟩, ⟨235, true, (355649/1000000)⟩, ⟨79, true, (350787/1000000)⟩, ⟨59, true, (358607/1000000)⟩, ⟨24, true, (11183/31250)⟩, ⟨124, true, (358001/500000)⟩, ⟨249, true, (28351/62500)⟩, ⟨137, true, (40799/200000)⟩, ⟨237, true, (169649/1000000)⟩, ⟨27, true, (10741/62500)⟩, ⟨478, true, (4053/31250)⟩, ⟨127, true, (361071/1000000)⟩, ⟨179, true, (134289/1000000)⟩, ⟨579, true, (2151/12500)⟩, ⟨347, true, (94059/1000000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 28, 29, 30, 32, 36, 37, 38, 40, 41, 42, 43, 45, 48, 54, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [88, 4, 32], ⟨48, true, (406573/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 7], ⟨15, true, (337643/1000000)⟩⟩, ⟨.polynomial 69, [12, 87, 7], ⟨89, true, (82903/200000)⟩⟩, ⟨.polynomial 39, [17, 83, 75], ⟨123, true, (178803/500000)⟩⟩, ⟨.polynomial 70, [13, 84, 10], ⟨125, true, (17383/40000)⟩⟩, ⟨.polynomial 41, [86, 8, 71], ⟨258, true, (343509/1000000)⟩⟩, ⟨.polynomial 71, [42, 19, 14], ⟨349, true, (44049/125000)⟩⟩, ⟨.polynomial 44, [80, 20, 42], ⟨359, true, (193443/500000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (193443/500000)⟩, ⟨349, true, (44049/125000)⟩, ⟨258, true, (343509/1000000)⟩, ⟨125, true, (17383/40000)⟩, ⟨123, true, (178803/500000)⟩, ⟨89, true, (82903/200000)⟩, ⟨15, true, (337643/1000000)⟩, ⟨48, true, (406573/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [26, 40, 10], ⟨148, true, (438633/1000000)⟩⟩, ⟨.polynomial 47, [8, 71], ⟨248, true, (39331/250000)⟩⟩, ⟨.polynomial 77, [42, 53], ⟨347, true, (47111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 93, 99, 42, 11, 38], ⟨147, true, (82437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 94, 100, 43, 10, 7, 83], ⟨157, true, (103257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 91, 98, 107, 104, 36, 5], ⟨356, true, (410073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 92, 99, 108, 18, 17, 77], ⟨678, true, (123781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 87, 101, 35, 40, 7, 82], ⟨569, true, (34603/200000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (34603/200000)⟩, ⟨678, true, (123781/1000000)⟩, ⟨356, true, (410073/1000000)⟩, ⟨157, true, (103257/500000)⟩, ⟨147, true, (82437/500000)⟩, ⟨347, true, (47111/500000)⟩, ⟨248, true, (39331/250000)⟩, ⟨148, true, (438633/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 88, 102, 36, 40, 29, 50], ⟨679, true, (6301/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [74, 49, 21, 105, 42, 85, 38], ⟨579, true, (5391/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 24, 104, 105, 44, 101, 45], ⟨246, true, (71977/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [74, 25, 105, 106, 112, 13, 41], ⟨268, true, (34139/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 26, 106, 107, 108, 90, 8], ⟨467, true, (51639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 5, 106, 108, 112, 22], ⟨36, true, (154957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 95, 103, 52, 116, 0, 109], ⟨67, true, (100801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [74, 96, 104, 53, 102, 39, 90], ⟨179, true, (134293/1000000)⟩⟩]
def state44 : List Endpoint := [⟨179, true, (134293/1000000)⟩, ⟨67, true, (100801/1000000)⟩, ⟨36, true, (154957/1000000)⟩, ⟨467, true, (51639/500000)⟩, ⟨268, true, (34139/200000)⟩, ⟨246, true, (71977/200000)⟩, ⟨579, true, (5391/31250)⟩, ⟨679, true, (6301/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 96, 104, 38, 52, 17, 39], ⟨469, true, (205893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 13, 58, 107, 109, 100, 44], ⟨378, true, (48129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 34, 39, 15, 98, 43, 90], ⟨167, true, (10593/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 14, 56, 100, 102, 96, 18], ⟨478, true, (6487/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [67, 91, 36, 0, 54, 121, 120], ⟨27, true, (171909/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [67, 31, 95, 16, 52, 25, 113], ⟨237, true, (42469/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 93, 12, 96, 104, 49, 46], ⟨137, true, (204029/1000000)⟩⟩, ⟨.polynomial 49, [56, 92], ⟨259, true, (53517/200000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (53517/200000)⟩, ⟨137, true, (204029/1000000)⟩, ⟨237, true, (42469/250000)⟩, ⟨27, true, (171909/1000000)⟩, ⟨478, true, (6487/50000)⟩, ⟨167, true, (10593/100000)⟩, ⟨378, true, (48129/500000)⟩, ⟨469, true, (205893/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨259, true, (53517/200000)⟩, ⟨137, true, (204029/1000000)⟩, ⟨237, true, (42469/250000)⟩, ⟨27, true, (171909/1000000)⟩, ⟨478, true, (6487/50000)⟩, ⟨167, true, (10593/100000)⟩, ⟨378, true, (48129/500000)⟩, ⟨469, true, (205893/1000000)⟩, ⟨179, true, (134293/1000000)⟩, ⟨67, true, (100801/1000000)⟩, ⟨36, true, (154957/1000000)⟩, ⟨467, true, (51639/500000)⟩, ⟨268, true, (34139/200000)⟩, ⟨246, true, (71977/200000)⟩, ⟨579, true, (5391/31250)⟩, ⟨679, true, (6301/40000)⟩, ⟨569, true, (34603/200000)⟩, ⟨678, true, (123781/1000000)⟩, ⟨356, true, (410073/1000000)⟩, ⟨347, true, (47111/500000)⟩, ⟨248, true, (39331/250000)⟩, ⟨125, true, (17383/40000)⟩, ⟨123, true, (178803/500000)⟩, ⟨89, true, (82903/200000)⟩, ⟨14, true, (79167/200000)⟩, ⟨178, true, (144069/1000000)⟩, ⟨78, true, (183877/1000000)⟩, ⟨369, true, (188589/1000000)⟩, ⟨479, true, (136527/1000000)⟩, ⟨57, true, (84211/500000)⟩, ⟨46, true, (127453/1000000)⟩, ⟨379, true, (60903/500000)⟩, ⟨124, true, (358001/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 27, 28, 29, 32, 34, 36, 39, 40, 43, 44, 45, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [32, 41], ⟨249, true, (28357/62500)⟩⟩, ⟨.polynomial 51, [12, 6], ⟨124, true, (358029/500000)⟩⟩, ⟨.polynomial 52, [5, 86, 80], ⟨24, true, (357909/1000000)⟩⟩, ⟨.polynomial 53, [13, 84, 30], ⟨39, true, (218273/500000)⟩⟩, ⟨.polynomial 54, [88, 30, 8], ⟨48, true, (406617/1000000)⟩⟩, ⟨.polynomial 72, [35, 86, 12], ⟨49, true, (213173/500000)⟩⟩, ⟨.polynomial 55, [89, 87, 22], ⟨59, true, (71803/200000)⟩⟩, ⟨.polynomial 56, [89, 16, 12], ⟨17, true, (299731/1000000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (299731/1000000)⟩, ⟨59, true, (71803/200000)⟩, ⟨49, true, (213173/500000)⟩, ⟨48, true, (406617/1000000)⟩, ⟨39, true, (218273/500000)⟩, ⟨24, true, (357909/1000000)⟩, ⟨124, true, (358029/500000)⟩, ⟨249, true, (28357/62500)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [17, 89, 23], ⟨79, true, (175663/500000)⟩⟩, ⟨.polynomial 58, [11, 86, 78], ⟨235, true, (88969/250000)⟩⟩, ⟨.polynomial 1, [86, 22, 71], ⟨128, true, (71339/200000)⟩⟩, ⟨.polynomial 60, [80, 42, 25], ⟨359, true, (193659/500000)⟩⟩, ⟨.polynomial 61, [23, 16, 29], ⟨468, true, (356799/1000000)⟩⟩, ⟨.polynomial 73, [17, 41, 72], ⟨489, true, (359267/1000000)⟩⟩, ⟨.polynomial 62, [76, 28, 73], ⟨589, true, (22407/62500)⟩⟩, ⟨.polynomial 2, [107, 8, 103, 102, 69], ⟨25, true, (243279/1000000)⟩⟩]
def state47 : List Endpoint := [⟨25, true, (243279/1000000)⟩, ⟨589, true, (22407/62500)⟩, ⟨489, true, (359267/1000000)⟩, ⟨468, true, (356799/1000000)⟩, ⟨359, true, (193659/500000)⟩, ⟨128, true, (71339/200000)⟩, ⟨235, true, (88969/250000)⟩, ⟨79, true, (175663/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [103, 97, 12, 99, 65], ⟨36, true, (4843/31250)⟩⟩, ⟨.polynomial 63, [39, 37, 97, 15, 59], ⟨234, true, (18791/125000)⟩⟩, ⟨.polynomial 5, [40, 89, 98, 90, 66], ⟨138, true, (123459/1000000)⟩⟩, ⟨.polynomial 6, [43, 97, 103, 17, 77], ⟨147, true, (82441/500000)⟩⟩, ⟨.polynomial 7, [18, 88, 96, 92, 66], ⟨146, true, (17539/100000)⟩⟩, ⟨.polynomial 9, [43, 84, 96, 91, 64], ⟨139, true, (9397/40000)⟩⟩, ⟨.polynomial 10, [20, 85, 97, 89, 65], ⟨149, true, (7843/62500)⟩⟩, ⟨.polynomial 74, [109, 9, 46, 94, 76], ⟨389, true, (19363/200000)⟩⟩]
def state48 : List Endpoint := [⟨389, true, (19363/200000)⟩, ⟨149, true, (7843/62500)⟩, ⟨139, true, (9397/40000)⟩, ⟨146, true, (17539/100000)⟩, ⟨147, true, (82441/500000)⟩, ⟨138, true, (123459/1000000)⟩, ⟨234, true, (18791/125000)⟩, ⟨36, true, (4843/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [46, 107, 92, 8, 100, 111, 75], ⟨236, true, (171621/1000000)⟩⟩, ⟨.polynomial 17, [31, 18, 84, 112, 1, 54, 75], ⟨379, true, (121939/1000000)⟩⟩, ⟨.polynomial 18, [105, 108, 93, 116, 24, 109, 69], ⟨46, true, (6373/50000)⟩⟩, ⟨.polynomial 19, [106, 19, 94, 30, 48, 111, 72], ⟨57, true, (42143/250000)⟩⟩, ⟨.polynomial 64, [1, 17, 15, 119, 23, 104, 73], ⟨68, true, (66993/500000)⟩⟩, ⟨.polynomial 75, [114, 103, 93, 119, 22, 42, 81], ⟨256, true, (47543/250000)⟩⟩, ⟨.polynomial 76, [114, 18, 21, 103, 24, 99, 86], ⟨479, true, (27347/200000)⟩⟩, ⟨.polynomial 78, [94, 6, 106, 49, 31, 99, 74], ⟨369, true, (188999/1000000)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (188999/1000000)⟩, ⟨479, true, (27347/200000)⟩, ⟨256, true, (47543/250000)⟩, ⟨68, true, (66993/500000)⟩, ⟨57, true, (42143/250000)⟩, ⟨46, true, (6373/50000)⟩, ⟨379, true, (121939/1000000)⟩, ⟨236, true, (171621/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [119, 92, 20, 114, 25, 100, 86], ⟨156, true, (151789/1000000)⟩⟩, ⟨.polynomial 24, [10, 45, 108, 20, 32, 94, 78], ⟨689, true, (187713/1000000)⟩⟩, ⟨.polynomial 26, [121, 93, 27, 40, 30, 96, 70], ⟨78, true, (92031/500000)⟩⟩, ⟨.polynomial 27, [17, 60, 33, 41, 57, 39, 75], ⟨278, true, (157591/1000000)⟩⟩, ⟨.polynomial 28, [34, 95, 13, 0, 111, 40, 80], ⟨178, true, (144103/1000000)⟩⟩, ⟨.polynomial 33, [20, 118, 5], ⟨39, true, (17479/40000)⟩⟩, ⟨.polynomial 34, [11, 120, 17], ⟨14, true, (7917/20000)⟩⟩, ⟨.polynomial 36, [123, 4, 43], ⟨48, true, (203401/500000)⟩⟩]
def state50 : List Endpoint := [⟨48, true, (203401/500000)⟩, ⟨14, true, (7917/20000)⟩, ⟨39, true, (17479/40000)⟩, ⟨178, true, (144103/1000000)⟩, ⟨278, true, (157591/1000000)⟩, ⟨78, true, (92031/500000)⟩, ⟨689, true, (187713/1000000)⟩, ⟨156, true, (151789/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨48, true, (203401/500000)⟩, ⟨14, true, (7917/20000)⟩, ⟨39, true, (17479/40000)⟩, ⟨178, true, (144103/1000000)⟩, ⟨278, true, (157591/1000000)⟩, ⟨78, true, (92031/500000)⟩, ⟨689, true, (187713/1000000)⟩, ⟨156, true, (151789/1000000)⟩, ⟨369, true, (188999/1000000)⟩, ⟨479, true, (27347/200000)⟩, ⟨256, true, (47543/250000)⟩, ⟨68, true, (66993/500000)⟩, ⟨57, true, (42143/250000)⟩, ⟨46, true, (6373/50000)⟩, ⟨379, true, (121939/1000000)⟩, ⟨236, true, (171621/1000000)⟩, ⟨149, true, (7843/62500)⟩, ⟨139, true, (9397/40000)⟩, ⟨146, true, (17539/100000)⟩, ⟨147, true, (82441/500000)⟩, ⟨138, true, (123459/1000000)⟩, ⟨36, true, (4843/31250)⟩, ⟨589, true, (22407/62500)⟩, ⟨128, true, (71339/200000)⟩, ⟨235, true, (88969/250000)⟩, ⟨79, true, (175663/500000)⟩, ⟨59, true, (71803/200000)⟩, ⟨24, true, (357909/1000000)⟩, ⟨124, true, (358029/500000)⟩, ⟨249, true, (28357/62500)⟩, ⟨137, true, (204029/1000000)⟩, ⟨237, true, (42469/250000)⟩, ⟨27, true, (171909/1000000)⟩, ⟨478, true, (6487/50000)⟩, ⟨378, true, (48129/500000)⟩, ⟨179, true, (134293/1000000)⟩, ⟨579, true, (5391/31250)⟩, ⟨347, true, (47111/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 29, 30, 31, 33, 37, 38, 39, 41, 42, 43, 44, 46, 48, 54, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [88, 87, 7], ⟨15, true, (337789/1000000)⟩⟩, ⟨.polynomial 69, [12, 87, 7], ⟨89, true, (414699/1000000)⟩⟩, ⟨.polynomial 39, [17, 83, 75], ⟨123, true, (357621/1000000)⟩⟩, ⟨.polynomial 70, [13, 84, 10], ⟨125, true, (434961/1000000)⟩⟩, ⟨.polynomial 41, [86, 8, 71], ⟨258, true, (343591/1000000)⟩⟩, ⟨.polynomial 71, [42, 19, 14], ⟨349, true, (5514/15625)⟩⟩, ⟨.polynomial 44, [80, 20, 42], ⟨359, true, (387451/1000000)⟩⟩, ⟨.polynomial 45, [26, 40, 10], ⟨148, true, (17549/40000)⟩⟩]
def state51 : List Endpoint := [⟨148, true, (17549/40000)⟩, ⟨359, true, (387451/1000000)⟩, ⟨349, true, (5514/15625)⟩, ⟨258, true, (343591/1000000)⟩, ⟨125, true, (434961/1000000)⟩, ⟨123, true, (357621/1000000)⟩, ⟨89, true, (414699/1000000)⟩, ⟨15, true, (337789/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [8, 71], ⟨248, true, (39353/250000)⟩⟩, ⟨.polynomial 77, [42, 53], ⟨347, true, (47127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 93, 99, 42, 11, 38], ⟨147, true, (32977/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 94, 100, 43, 10, 7, 83], ⟨157, true, (3228/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 91, 98, 107, 104, 36, 5], ⟨356, true, (205161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 92, 99, 108, 18, 17, 77], ⟨678, true, (61917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 87, 101, 35, 40, 7, 82], ⟨569, true, (86577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 88, 102, 36, 40, 29, 50], ⟨679, true, (19711/125000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (19711/125000)⟩, ⟨569, true, (86577/500000)⟩, ⟨678, true, (61917/500000)⟩, ⟨356, true, (205161/500000)⟩, ⟨157, true, (3228/15625)⟩, ⟨147, true, (32977/200000)⟩, ⟨347, true, (47127/500000)⟩, ⟨248, true, (39353/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [74, 49, 21, 105, 42, 85, 38], ⟨579, true, (172653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 24, 104, 105, 44, 101, 45], ⟨246, true, (89981/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [74, 25, 105, 106, 112, 13, 41], ⟨268, true, (21341/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 26, 106, 107, 108, 90, 8], ⟨467, true, (1291/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 5, 106, 108, 112, 22], ⟨36, true, (969/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 95, 103, 52, 116, 0, 109], ⟨67, true, (25203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [74, 96, 104, 53, 102, 39, 90], ⟨179, true, (67147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 96, 104, 38, 52, 17, 39], ⟨469, true, (6437/31250)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (6437/31250)⟩, ⟨179, true, (67147/500000)⟩, ⟨67, true, (25203/250000)⟩, ⟨36, true, (969/6250)⟩, ⟨467, true, (1291/12500)⟩, ⟨268, true, (21341/125000)⟩, ⟨246, true, (89981/250000)⟩, ⟨579, true, (172653/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 33, 38, 14, 21, 52, 104], ⟨127, true, (361527/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 34, 39, 15, 98, 43, 90], ⟨167, true, (21189/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 14, 56, 100, 102, 96, 18], ⟨478, true, (519/4000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [67, 91, 36, 0, 54, 121, 120], ⟨27, true, (171919/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [67, 31, 95, 16, 52, 25, 113], ⟨237, true, (21241/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 93, 12, 96, 104, 49, 46], ⟨137, true, (51009/250000)⟩⟩, ⟨.polynomial 49, [56, 92], ⟨259, true, (267889/1000000)⟩⟩, ⟨.polynomial 50, [59, 77], ⟨249, true, (453747/1000000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (453747/1000000)⟩, ⟨259, true, (267889/1000000)⟩, ⟨137, true, (51009/250000)⟩, ⟨237, true, (21241/125000)⟩, ⟨27, true, (171919/1000000)⟩, ⟨478, true, (519/4000)⟩, ⟨167, true, (21189/200000)⟩, ⟨127, true, (361527/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨249, true, (453747/1000000)⟩, ⟨259, true, (267889/1000000)⟩, ⟨137, true, (51009/250000)⟩, ⟨237, true, (21241/125000)⟩, ⟨27, true, (171919/1000000)⟩, ⟨478, true, (519/4000)⟩, ⟨167, true, (21189/200000)⟩, ⟨127, true, (361527/1000000)⟩, ⟨469, true, (6437/31250)⟩, ⟨179, true, (67147/500000)⟩, ⟨67, true, (25203/250000)⟩, ⟨36, true, (969/6250)⟩, ⟨467, true, (1291/12500)⟩, ⟨268, true, (21341/125000)⟩, ⟨246, true, (89981/250000)⟩, ⟨579, true, (172653/1000000)⟩, ⟨679, true, (19711/125000)⟩, ⟨569, true, (86577/500000)⟩, ⟨678, true, (61917/500000)⟩, ⟨356, true, (205161/500000)⟩, ⟨347, true, (47127/500000)⟩, ⟨248, true, (39353/250000)⟩, ⟨125, true, (434961/1000000)⟩, ⟨123, true, (357621/1000000)⟩, ⟨89, true, (414699/1000000)⟩, ⟨14, true, (7917/20000)⟩, ⟨178, true, (144103/1000000)⟩, ⟨78, true, (92031/500000)⟩, ⟨369, true, (188999/1000000)⟩, ⟨479, true, (27347/200000)⟩, ⟨57, true, (42143/250000)⟩, ⟨46, true, (6373/50000)⟩, ⟨379, true, (121939/1000000)⟩, ⟨378, true, (48129/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨234, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 28, 29, 30, 33, 35, 37, 40, 41, 44, 45, 46, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [12, 6], ⟨124, true, (28643/40000)⟩⟩, ⟨.polynomial 52, [5, 86, 80], ⟨24, true, (357919/1000000)⟩⟩, ⟨.polynomial 53, [13, 84, 30], ⟨39, true, (437039/1000000)⟩⟩, ⟨.polynomial 54, [88, 30, 8], ⟨48, true, (101703/250000)⟩⟩, ⟨.polynomial 72, [35, 86, 12], ⟨49, true, (106611/250000)⟩⟩, ⟨.polynomial 55, [89, 87, 22], ⟨59, true, (179577/500000)⟩⟩, ⟨.polynomial 56, [89, 16, 12], ⟨17, true, (299757/1000000)⟩⟩, ⟨.polynomial 57, [17, 89, 23], ⟨79, true, (703/2000)⟩⟩]
def state55 : List Endpoint := [⟨79, true, (703/2000)⟩, ⟨17, true, (299757/1000000)⟩, ⟨59, true, (179577/500000)⟩, ⟨49, true, (106611/250000)⟩, ⟨48, true, (101703/250000)⟩, ⟨39, true, (437039/1000000)⟩, ⟨24, true, (357919/1000000)⟩, ⟨124, true, (28643/40000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [11, 86, 78], ⟨235, true, (44491/125000)⟩⟩, ⟨.polynomial 1, [86, 22, 71], ⟨128, true, (44591/125000)⟩⟩, ⟨.polynomial 60, [80, 42, 25], ⟨359, true, (48449/125000)⟩⟩, ⟨.polynomial 61, [23, 16, 29], ⟨468, true, (5576/15625)⟩⟩, ⟨.polynomial 73, [17, 41, 72], ⟨489, true, (71897/200000)⟩⟩, ⟨.polynomial 62, [76, 28, 73], ⟨589, true, (358653/1000000)⟩⟩, ⟨.polynomial 2, [107, 8, 103, 102, 69], ⟨25, true, (48659/200000)⟩⟩, ⟨.polynomial 3, [103, 97, 12, 99, 65], ⟨36, true, (3101/20000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (3101/20000)⟩, ⟨25, true, (48659/200000)⟩, ⟨589, true, (358653/1000000)⟩, ⟨489, true, (71897/200000)⟩, ⟨468, true, (5576/15625)⟩, ⟨359, true, (48449/125000)⟩, ⟨128, true, (44591/125000)⟩, ⟨235, true, (44491/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [39, 37, 97, 15, 59], ⟨234, true, (37593/250000)⟩⟩, ⟨.polynomial 5, [40, 89, 98, 90, 66], ⟨138, true, (61731/500000)⟩⟩, ⟨.polynomial 6, [43, 97, 103, 17, 77], ⟨147, true, (164887/1000000)⟩⟩, ⟨.polynomial 7, [18, 88, 96, 92, 66], ⟨146, true, (5481/31250)⟩⟩, ⟨.polynomial 9, [43, 84, 96, 91, 64], ⟨139, true, (117463/500000)⟩⟩, ⟨.polynomial 10, [20, 85, 97, 89, 65], ⟨149, true, (12549/100000)⟩⟩, ⟨.polynomial 74, [109, 9, 46, 94, 76], ⟨389, true, (48433/500000)⟩⟩, ⟨.polynomial 14, [46, 107, 92, 8, 100, 111, 75], ⟨236, true, (1373/8000)⟩⟩]
def state57 : List Endpoint := [⟨236, true, (1373/8000)⟩, ⟨389, true, (48433/500000)⟩, ⟨149, true, (12549/100000)⟩, ⟨139, true, (117463/500000)⟩, ⟨146, true, (5481/31250)⟩, ⟨147, true, (164887/1000000)⟩, ⟨138, true, (61731/500000)⟩, ⟨234, true, (37593/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 17, [57, 18, 84, 112, 1, 54, 75], ⟨379, true, (121981/1000000)⟩⟩, ⟨.polynomial 18, [105, 108, 93, 116, 24, 109, 69], ⟨46, true, (63731/500000)⟩⟩, ⟨.polynomial 19, [106, 19, 94, 30, 48, 111, 72], ⟨57, true, (168623/1000000)⟩⟩, ⟨.polynomial 64, [1, 17, 15, 119, 23, 104, 73], ⟨68, true, (134019/1000000)⟩⟩, ⟨.polynomial 75, [114, 103, 93, 119, 22, 42, 81], ⟨256, true, (190251/1000000)⟩⟩, ⟨.polynomial 76, [114, 18, 21, 103, 24, 99, 86], ⟨479, true, (136799/1000000)⟩⟩, ⟨.polynomial 78, [94, 6, 106, 49, 31, 99, 74], ⟨369, true, (94559/500000)⟩⟩, ⟨.polynomial 68, [119, 92, 20, 114, 25, 100, 86], ⟨156, true, (37959/250000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (37959/250000)⟩, ⟨369, true, (94559/500000)⟩, ⟨479, true, (136799/1000000)⟩, ⟨256, true, (190251/1000000)⟩, ⟨68, true, (134019/1000000)⟩, ⟨57, true, (168623/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨379, true, (121981/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 24, [10, 45, 108, 20, 32, 94, 78], ⟨689, true, (187743/1000000)⟩⟩, ⟨.polynomial 26, [121, 93, 27, 66, 30, 96, 70], ⟨78, true, (92073/500000)⟩⟩, ⟨.polynomial 27, [17, 60, 33, 67, 57, 39, 75], ⟨278, true, (39403/250000)⟩⟩, ⟨.polynomial 28, [34, 95, 13, 0, 111, 40, 80], ⟨178, true, (144111/1000000)⟩⟩, ⟨.polynomial 33, [20, 118, 5], ⟨39, true, (27323/62500)⟩⟩, ⟨.polynomial 34, [11, 120, 17], ⟨14, true, (197927/500000)⟩⟩, ⟨.polynomial 36, [123, 4, 43], ⟨48, true, (25431/62500)⟩⟩, ⟨.polynomial 37, [123, 122, 7], ⟨15, true, (84459/250000)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (84459/250000)⟩, ⟨48, true, (25431/62500)⟩, ⟨14, true, (197927/500000)⟩, ⟨39, true, (27323/62500)⟩, ⟨178, true, (144111/1000000)⟩, ⟨278, true, (39403/250000)⟩, ⟨78, true, (92073/500000)⟩, ⟨689, true, (187743/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨15, true, (84459/250000)⟩, ⟨48, true, (25431/62500)⟩, ⟨14, true, (197927/500000)⟩, ⟨39, true, (27323/62500)⟩, ⟨178, true, (144111/1000000)⟩, ⟨278, true, (39403/250000)⟩, ⟨78, true, (92073/500000)⟩, ⟨689, true, (187743/1000000)⟩, ⟨156, true, (37959/250000)⟩, ⟨369, true, (94559/500000)⟩, ⟨479, true, (136799/1000000)⟩, ⟨256, true, (190251/1000000)⟩, ⟨68, true, (134019/1000000)⟩, ⟨57, true, (168623/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨379, true, (121981/1000000)⟩, ⟨236, true, (1373/8000)⟩, ⟨149, true, (12549/100000)⟩, ⟨139, true, (117463/500000)⟩, ⟨146, true, (5481/31250)⟩, ⟨147, true, (164887/1000000)⟩, ⟨138, true, (61731/500000)⟩, ⟨36, true, (3101/20000)⟩, ⟨589, true, (358653/1000000)⟩, ⟨128, true, (44591/125000)⟩, ⟨235, true, (44491/125000)⟩, ⟨79, true, (703/2000)⟩, ⟨59, true, (179577/500000)⟩, ⟨24, true, (357919/1000000)⟩, ⟨124, true, (28643/40000)⟩, ⟨249, true, (453747/1000000)⟩, ⟨137, true, (51009/250000)⟩, ⟨237, true, (21241/125000)⟩, ⟨27, true, (171919/1000000)⟩, ⟨478, true, (519/4000)⟩, ⟨127, true, (361527/1000000)⟩, ⟨179, true, (67147/500000)⟩, ⟨467, true, (1291/12500)⟩, ⟨579, true, (172653/1000000)⟩, ⟨347, true, (47127/500000)⟩, ⟨589, false, (646909829047/1000000000000)⟩, ⟨158, false, (101540031217/125000000000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1118149007/1953125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 30, 31, 32, 34, 38, 39, 40, 42, 43, 44, 45, 47, 49, 52, 55, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [12, 87, 7], ⟨89, true, (207381/500000)⟩⟩, ⟨.polynomial 39, [17, 83, 75], ⟨123, true, (2861/8000)⟩⟩, ⟨.polynomial 70, [13, 84, 10], ⟨125, true, (435087/1000000)⟩⟩, ⟨.polynomial 41, [86, 8, 71], ⟨258, true, (85903/250000)⟩⟩, ⟨.polynomial 71, [43, 19, 14], ⟨349, true, (176517/500000)⟩⟩, ⟨.polynomial 44, [80, 20, 43], ⟨359, true, (193817/500000)⟩⟩, ⟨.polynomial 45, [26, 40, 10], ⟨148, true, (109687/250000)⟩⟩, ⟨.polynomial 47, [8, 71], ⟨248, true, (157449/1000000)⟩⟩]
def state60 : List Endpoint := [⟨248, true, (157449/1000000)⟩, ⟨148, true, (109687/250000)⟩, ⟨359, true, (193817/500000)⟩, ⟨349, true, (176517/500000)⟩, ⟨258, true, (85903/250000)⟩, ⟨125, true, (435087/1000000)⟩, ⟨123, true, (2861/8000)⟩, ⟨89, true, (207381/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [42, 54], ⟨347, true, (94261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 93, 99, 42, 11, 38], ⟨147, true, (20611/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 94, 100, 43, 10, 7, 83], ⟨157, true, (103309/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 91, 98, 107, 104, 36, 5], ⟨356, true, (41039/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [75, 92, 99, 108, 18, 17, 77], ⟨678, true, (24771/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 87, 101, 35, 40, 7, 82], ⟨569, true, (433/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 88, 102, 36, 40, 29, 50], ⟨679, true, (157741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [74, 49, 21, 105, 42, 85, 38], ⟨579, true, (172699/1000000)⟩⟩]
def state61 : List Endpoint := [⟨579, true, (172699/1000000)⟩, ⟨679, true, (157741/1000000)⟩, ⟨569, true, (433/2500)⟩, ⟨678, true, (24771/200000)⟩, ⟨356, true, (41039/100000)⟩, ⟨157, true, (103309/500000)⟩, ⟨147, true, (20611/125000)⟩, ⟨347, true, (94261/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 24, 104, 105, 44, 101, 45], ⟨246, true, (179967/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [74, 25, 105, 106, 112, 13, 41], ⟨268, true, (10671/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [73, 4, 105, 107, 111, 21], ⟨36, true, (155069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 94, 102, 51, 115, 0, 108], ⟨67, true, (6301/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 94, 102, 36, 50, 15, 37], ⟨469, true, (206011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 11, 56, 105, 107, 98, 42], ⟨378, true, (96259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 32, 37, 13, 96, 41, 88], ⟨167, true, (2119/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [67, 12, 54, 98, 100, 94, 16], ⟨478, true, (16219/125000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (16219/125000)⟩, ⟨167, true, (2119/20000)⟩, ⟨378, true, (96259/1000000)⟩, ⟨469, true, (206011/1000000)⟩, ⟨67, true, (6301/62500)⟩, ⟨36, true, (155069/1000000)⟩, ⟨268, true, (10671/62500)⟩, ⟨246, true, (179967/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [66, 89, 34, 0, 52, 119, 118], ⟨27, true, (171921/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [66, 29, 93, 14, 50, 23, 111], ⟨237, true, (169941/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 91, 10, 94, 102, 47, 44], ⟨137, true, (102019/500000)⟩⟩, ⟨.polynomial 49, [54, 90], ⟨259, true, (267993/1000000)⟩⟩, ⟨.polynomial 50, [57, 76], ⟨249, true, (226879/500000)⟩⟩, ⟨.polynomial 51, [66, 6], ⟨124, true, (8951/12500)⟩⟩, ⟨.polynomial 52, [5, 120, 114], ⟨24, true, (357921/1000000)⟩⟩, ⟨.polynomial 53, [12, 118, 40], ⟨39, true, (437187/1000000)⟩⟩]
def state63 : List Endpoint := [⟨39, true, (437187/1000000)⟩, ⟨24, true, (357921/1000000)⟩, ⟨124, true, (8951/12500)⟩, ⟨249, true, (226879/500000)⟩, ⟨259, true, (267993/1000000)⟩, ⟨137, true, (102019/500000)⟩, ⟨237, true, (169941/1000000)⟩, ⟨27, true, (171921/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨39, true, (437187/1000000)⟩, ⟨24, true, (357921/1000000)⟩, ⟨124, true, (8951/12500)⟩, ⟨249, true, (226879/500000)⟩, ⟨259, true, (267993/1000000)⟩, ⟨137, true, (102019/500000)⟩, ⟨237, true, (169941/1000000)⟩, ⟨27, true, (171921/1000000)⟩, ⟨478, true, (16219/125000)⟩, ⟨167, true, (2119/20000)⟩, ⟨378, true, (96259/1000000)⟩, ⟨469, true, (206011/1000000)⟩, ⟨67, true, (6301/62500)⟩, ⟨268, true, (10671/62500)⟩, ⟨246, true, (179967/500000)⟩, ⟨579, true, (172699/1000000)⟩, ⟨679, true, (157741/1000000)⟩, ⟨569, true, (433/2500)⟩, ⟨678, true, (24771/200000)⟩, ⟨356, true, (41039/100000)⟩, ⟨347, true, (94261/1000000)⟩, ⟨248, true, (157449/1000000)⟩, ⟨125, true, (435087/1000000)⟩, ⟨123, true, (2861/8000)⟩, ⟨89, true, (207381/500000)⟩, ⟨14, true, (197927/500000)⟩, ⟨178, true, (144111/1000000)⟩, ⟨78, true, (92073/500000)⟩, ⟨479, true, (136799/1000000)⟩, ⟨57, true, (168623/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨379, true, (121981/1000000)⟩, ⟨149, true, (12549/100000)⟩, ⟨179, true, (67147/500000)⟩, ⟨467, true, (1291/12500)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨49, false, (81660466501/100000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (247291728683/500000000000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (18755633173/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 29, 30, 31, 34, 36, 38, 42, 45, 46, 47, 49, 68, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 54, [82, 27, 8], ⟨48, true, (203449/500000)⟩⟩, ⟨.polynomial 72, [31, 80, 12], ⟨49, true, (426473/1000000)⟩⟩, ⟨.polynomial 55, [83, 81, 19], ⟨59, true, (449/1250)⟩⟩, ⟨.polynomial 56, [83, 15, 12], ⟨17, true, (149883/500000)⟩⟩, ⟨.polynomial 57, [16, 83, 20], ⟨79, true, (351557/1000000)⟩⟩, ⟨.polynomial 58, [11, 80, 73], ⟨235, true, (355941/1000000)⟩⟩, ⟨.polynomial 1, [80, 19, 66], ⟨128, true, (5574/15625)⟩⟩, ⟨.polynomial 60, [75, 38, 22], ⟨359, true, (2423/6250)⟩⟩]
def state64 : List Endpoint := [⟨359, true, (2423/6250)⟩, ⟨128, true, (5574/15625)⟩, ⟨235, true, (355941/1000000)⟩, ⟨79, true, (351557/1000000)⟩, ⟨17, true, (149883/500000)⟩, ⟨59, true, (449/1250)⟩, ⟨49, true, (426473/1000000)⟩, ⟨48, true, (203449/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 61, [42, 16, 26], ⟨468, true, (356887/1000000)⟩⟩, ⟨.polynomial 73, [17, 37, 67], ⟨489, true, (359551/1000000)⟩⟩, ⟨.polynomial 62, [71, 25, 68], ⟨589, true, (358699/1000000)⟩⟩, ⟨.polynomial 2, [101, 8, 97, 96, 64], ⟨25, true, (2433/10000)⟩⟩, ⟨.polynomial 3, [97, 91, 12, 93, 60], ⟨36, true, (2423/15625)⟩⟩, ⟨.polynomial 63, [36, 34, 91, 15, 55], ⟨234, true, (150389/1000000)⟩⟩, ⟨.polynomial 6, [39, 90, 96, 16, 71], ⟨147, true, (164889/1000000)⟩⟩, ⟨.polynomial 7, [17, 82, 89, 85, 61], ⟨146, true, (175393/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (175393/1000000)⟩, ⟨147, true, (164889/1000000)⟩, ⟨234, true, (150389/1000000)⟩, ⟨36, true, (2423/15625)⟩, ⟨25, true, (2433/10000)⟩, ⟨589, true, (358699/1000000)⟩, ⟨489, true, (359551/1000000)⟩, ⟨468, true, (356887/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [100, 6, 40, 85, 68], ⟨389, true, (48441/500000)⟩⟩, ⟨.polynomial 14, [40, 98, 84, 5, 91, 102, 67], ⟨236, true, (85813/500000)⟩⟩, ⟨.polynomial 17, [28, 15, 76, 103, 1, 47, 67], ⟨379, true, (24399/200000)⟩⟩, ⟨.polynomial 19, [96, 15, 85, 26, 41, 101, 64], ⟨57, true, (527/3125)⟩⟩, ⟨.polynomial 64, [50, 13, 11, 109, 19, 94, 65], ⟨68, true, (8377/62500)⟩⟩, ⟨.polynomial 75, [104, 93, 84, 109, 18, 35, 72], ⟨256, true, (7611/40000)⟩⟩, ⟨.polynomial 76, [104, 14, 17, 93, 20, 90, 77], ⟨479, true, (6841/50000)⟩⟩, ⟨.polynomial 78, [85, 5, 96, 42, 27, 90, 66], ⟨369, true, (189153/1000000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (189153/1000000)⟩, ⟨479, true, (6841/50000)⟩, ⟨256, true, (7611/40000)⟩, ⟨68, true, (8377/62500)⟩, ⟨57, true, (527/3125)⟩, ⟨379, true, (24399/200000)⟩, ⟨236, true, (85813/500000)⟩, ⟨389, true, (48441/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [109, 83, 16, 104, 21, 91, 77], ⟨156, true, (151851/1000000)⟩⟩, ⟨.polynomial 24, [57, 38, 98, 16, 28, 85, 70], ⟨689, true, (187753/1000000)⟩⟩, ⟨.polynomial 26, [111, 84, 23, 36, 26, 87, 62], ⟨78, true, (46043/250000)⟩⟩, ⟨.polynomial 27, [13, 53, 29, 37, 50, 35, 67], ⟨278, true, (157619/1000000)⟩⟩, ⟨.polynomial 28, [30, 86, 60, 0, 101, 36, 72], ⟨178, true, (72057/500000)⟩⟩, ⟨.polynomial 33, [16, 108, 5], ⟨39, true, (17489/40000)⟩⟩, ⟨.polynomial 36, [112, 3, 38], ⟨48, true, (101731/250000)⟩⟩, ⟨.polynomial 37, [112, 111, 6], ⟨15, true, (337851/1000000)⟩⟩]
def state67 : List Endpoint := [⟨15, true, (337851/1000000)⟩, ⟨48, true, (101731/250000)⟩, ⟨39, true, (17489/40000)⟩, ⟨178, true, (72057/500000)⟩, ⟨278, true, (157619/1000000)⟩, ⟨78, true, (46043/250000)⟩, ⟨689, true, (187753/1000000)⟩, ⟨156, true, (151851/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨15, true, (337851/1000000)⟩, ⟨48, true, (101731/250000)⟩, ⟨39, true, (17489/40000)⟩, ⟨178, true, (72057/500000)⟩, ⟨278, true, (157619/1000000)⟩, ⟨78, true, (46043/250000)⟩, ⟨689, true, (187753/1000000)⟩, ⟨156, true, (151851/1000000)⟩, ⟨369, true, (189153/1000000)⟩, ⟨479, true, (6841/50000)⟩, ⟨256, true, (7611/40000)⟩, ⟨68, true, (8377/62500)⟩, ⟨57, true, (527/3125)⟩, ⟨379, true, (24399/200000)⟩, ⟨236, true, (85813/500000)⟩, ⟨146, true, (175393/1000000)⟩, ⟨147, true, (164889/1000000)⟩, ⟨36, true, (2423/15625)⟩, ⟨589, true, (358699/1000000)⟩, ⟨128, true, (5574/15625)⟩, ⟨235, true, (355941/1000000)⟩, ⟨79, true, (351557/1000000)⟩, ⟨59, true, (449/1250)⟩, ⟨24, true, (357921/1000000)⟩, ⟨124, true, (8951/12500)⟩, ⟨249, true, (226879/500000)⟩, ⟨137, true, (102019/500000)⟩, ⟨237, true, (169941/1000000)⟩, ⟨27, true, (171921/1000000)⟩, ⟨478, true, (16219/125000)⟩, ⟨378, true, (96259/1000000)⟩, ⟨579, true, (172699/1000000)⟩, ⟨347, true, (94261/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨149, true, (12549/100000)⟩, ⟨179, true, (67147/500000)⟩, ⟨489, false, (649626043017/1000000000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨135, false, (874883/1000000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨235, false, (184633/250000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨24, false, (1959837663/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (772285759/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 40, 42, 47, 52, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 69, [11, 78, 6], ⟨89, true, (82957/200000)⟩⟩, ⟨.polynomial 39, [15, 74, 68], ⟨123, true, (178813/500000)⟩⟩, ⟨.polynomial 70, [12, 75, 9], ⟨125, true, (217563/500000)⟩⟩, ⟨.polynomial 41, [77, 7, 64], ⟨258, true, (343619/1000000)⟩⟩, ⟨.polynomial 71, [36, 17, 13], ⟨349, true, (88269/250000)⟩⟩, ⟨.polynomial 44, [73, 18, 36], ⟨359, true, (193847/500000)⟩⟩, ⟨.polynomial 45, [22, 35, 9], ⟨148, true, (87751/200000)⟩⟩, ⟨.polynomial 47, [8, 64], ⟨248, true, (7873/50000)⟩⟩]
def state68 : List Endpoint := [⟨248, true, (7873/50000)⟩, ⟨148, true, (87751/200000)⟩, ⟨359, true, (193847/500000)⟩, ⟨349, true, (88269/250000)⟩, ⟨258, true, (343619/1000000)⟩, ⟨125, true, (217563/500000)⟩, ⟨123, true, (178813/500000)⟩, ⟨89, true, (82957/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 77, [37, 48], ⟨347, true, (94263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [66, 84, 90, 37, 9, 6, 75], ⟨157, true, (103313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 81, 88, 96, 93, 30, 4], ⟨356, true, (410409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [67, 82, 89, 97, 16, 15, 69], ⟨678, true, (123861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [66, 79, 91, 29, 34, 6, 74], ⟨569, true, (34643/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 80, 92, 30, 34, 26, 48], ⟨679, true, (78879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [66, 43, 19, 95, 36, 77, 32], ⟨579, true, (172713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [66, 22, 94, 95, 100, 11, 34], ⟨268, true, (85369/500000)⟩⟩]
def state69 : List Endpoint := [⟨268, true, (85369/500000)⟩, ⟨579, true, (172713/1000000)⟩, ⟨679, true, (78879/500000)⟩, ⟨569, true, (34643/200000)⟩, ⟨678, true, (123861/1000000)⟩, ⟨356, true, (410409/1000000)⟩, ⟨157, true, (103313/500000)⟩, ⟨347, true, (94263/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 23, 95, 96, 97, 81, 32], ⟨467, true, (103281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 4, 95, 97, 100, 19], ⟨36, true, (77539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 86, 92, 45, 104, 0, 98], ⟨67, true, (100817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 86, 92, 33, 44, 14, 53], ⟨469, true, (103009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 29, 33, 11, 87, 35, 79], ⟨167, true, (3311/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 11, 47, 89, 90, 85, 14], ⟨478, true, (129753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [58, 80, 31, 0, 45, 107, 106], ⟨27, true, (85961/500000)⟩⟩, ⟨.polynomial 49, [45, 79], ⟨259, true, (268027/1000000)⟩⟩]
def state70 : List Endpoint := [⟨259, true, (268027/1000000)⟩, ⟨27, true, (85961/500000)⟩, ⟨478, true, (129753/1000000)⟩, ⟨167, true, (3311/31250)⟩, ⟨469, true, (103009/500000)⟩, ⟨67, true, (100817/1000000)⟩, ⟨36, true, (77539/500000)⟩, ⟨467, true, (103281/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨259, true, (268027/1000000)⟩, ⟨27, true, (85961/500000)⟩, ⟨478, true, (129753/1000000)⟩, ⟨167, true, (3311/31250)⟩, ⟨469, true, (103009/500000)⟩, ⟨67, true, (100817/1000000)⟩, ⟨36, true, (77539/500000)⟩, ⟨467, true, (103281/1000000)⟩, ⟨268, true, (85369/500000)⟩, ⟨579, true, (172713/1000000)⟩, ⟨679, true, (78879/500000)⟩, ⟨569, true, (34643/200000)⟩, ⟨678, true, (123861/1000000)⟩, ⟨356, true, (410409/1000000)⟩, ⟨347, true, (94263/1000000)⟩, ⟨248, true, (7873/50000)⟩, ⟨125, true, (217563/500000)⟩, ⟨123, true, (178813/500000)⟩, ⟨89, true, (82957/200000)⟩, ⟨178, true, (72057/500000)⟩, ⟨78, true, (46043/250000)⟩, ⟨369, true, (189153/1000000)⟩, ⟨479, true, (6841/50000)⟩, ⟨57, true, (527/3125)⟩, ⟨379, true, (24399/200000)⟩, ⟨147, true, (164889/1000000)⟩, ⟨124, true, (8951/12500)⟩, ⟨378, true, (96259/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨179, true, (67147/500000)⟩, ⟨359, false, (88881/125000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨129, false, (29546338761/62500000000)⟩, ⟨128, false, (408615635751/500000000000)⟩, ⟨125, false, (102683132769/125000000000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨124, false, (108651/125000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨15, false, (130057482131/200000000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨39, false, (824363070169/1000000000000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (16349/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 22, 23, 27, 29, 32, 33, 36, 37, 40, 48, 54, 57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [26, 34], ⟨249, true, (453761/1000000)⟩⟩, ⟨.polynomial 51, [8, 4], ⟨124, true, (716083/1000000)⟩⟩, ⟨.polynomial 53, [8, 65, 23], ⟨39, true, (437231/1000000)⟩⟩, ⟨.polynomial 54, [69, 23, 5], ⟨48, true, (16277/40000)⟩⟩, ⟨.polynomial 72, [32, 67, 8], ⟨49, true, (5331/12500)⟩⟩, ⟨.polynomial 55, [70, 68, 16], ⟨59, true, (71843/200000)⟩⟩, ⟨.polynomial 56, [70, 11, 9], ⟨17, true, (299769/1000000)⟩⟩, ⟨.polynomial 57, [12, 70, 17], ⟨79, true, (14063/40000)⟩⟩]
def state71 : List Endpoint := [⟨79, true, (14063/40000)⟩, ⟨17, true, (299769/1000000)⟩, ⟨59, true, (71843/200000)⟩, ⟨49, true, (5331/12500)⟩, ⟨48, true, (16277/40000)⟩, ⟨39, true, (437231/1000000)⟩, ⟨124, true, (716083/1000000)⟩, ⟨249, true, (453761/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 1, [68, 16, 57], ⟨128, true, (178369/500000)⟩⟩, ⟨.polynomial 60, [64, 33, 18], ⟨359, true, (96927/250000)⟩⟩, ⟨.polynomial 61, [17, 12, 22], ⟨468, true, (71379/200000)⟩⟩, ⟨.polynomial 73, [13, 33, 59], ⟨489, true, (359573/1000000)⟩⟩, ⟨.polynomial 62, [62, 21, 60], ⟨589, true, (358713/1000000)⟩⟩, ⟨.polynomial 2, [85, 7, 82, 81, 57], ⟨25, true, (243301/1000000)⟩⟩, ⟨.polynomial 63, [31, 29, 76, 12, 49], ⟨234, true, (30079/200000)⟩⟩, ⟨.polynomial 10, [13, 66, 74, 68, 51], ⟨149, true, (125491/1000000)⟩⟩]
def state72 : List Endpoint := [⟨149, true, (125491/1000000)⟩, ⟨234, true, (30079/200000)⟩, ⟨25, true, (243301/1000000)⟩, ⟨589, true, (358713/1000000)⟩, ⟨489, true, (359573/1000000)⟩, ⟨468, true, (71379/200000)⟩, ⟨359, true, (96927/250000)⟩, ⟨128, true, (178369/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 74, [83, 4, 34, 72, 59], ⟨389, true, (96887/1000000)⟩⟩, ⟨.polynomial 14, [34, 82, 71, 3, 77, 85, 59], ⟨236, true, (171627/1000000)⟩⟩, ⟨.polynomial 17, [45, 12, 66, 86, 1, 41, 59], ⟨379, true, (61/500)⟩⟩, ⟨.polynomial 19, [80, 12, 72, 20, 35, 85, 57], ⟨57, true, (33729/200000)⟩⟩, ⟨.polynomial 64, [48, 11, 9, 91, 16, 80, 58], ⟨68, true, (33509/250000)⟩⟩, ⟨.polynomial 76, [87, 11, 13, 78, 16, 76, 67], ⟨479, true, (68413/500000)⟩⟩, ⟨.polynomial 78, [73, 4, 81, 35, 22, 76, 58], ⟨369, true, (47291/250000)⟩⟩, ⟨.polynomial 24, [7, 31, 82, 12, 22, 72, 61], ⟨689, true, (46939/250000)⟩⟩]
def state73 : List Endpoint := [⟨689, true, (46939/250000)⟩, ⟨369, true, (47291/250000)⟩, ⟨479, true, (68413/500000)⟩, ⟨68, true, (33509/250000)⟩, ⟨57, true, (33729/200000)⟩, ⟨379, true, (61/500)⟩, ⟨236, true, (171627/1000000)⟩, ⟨389, true, (96887/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨689, true, (46939/250000)⟩, ⟨369, true, (47291/250000)⟩, ⟨479, true, (68413/500000)⟩, ⟨68, true, (33509/250000)⟩, ⟨57, true, (33729/200000)⟩, ⟨379, true, (61/500)⟩, ⟨236, true, (171627/1000000)⟩, ⟨149, true, (125491/1000000)⟩, ⟨234, true, (30079/200000)⟩, ⟨589, true, (358713/1000000)⟩, ⟨79, true, (14063/40000)⟩, ⟨59, true, (71843/200000)⟩, ⟨39, true, (437231/1000000)⟩, ⟨124, true, (716083/1000000)⟩, ⟨249, true, (453761/1000000)⟩, ⟨478, true, (129753/1000000)⟩, ⟨67, true, (100817/1000000)⟩, ⟨36, true, (77539/500000)⟩, ⟨579, true, (172713/1000000)⟩, ⟨347, true, (94263/1000000)⟩, ⟨123, true, (178813/500000)⟩, ⟨178, true, (72057/500000)⟩, ⟨147, true, (164889/1000000)⟩, ⟨378, true, (96259/1000000)⟩, ⟨46, true, (63731/500000)⟩, ⟨179, true, (67147/500000)⟩, ⟨359, false, (88881/125000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨348, false, (1399011027/5000000000)⟩, ⟨134, false, (108651/125000)⟩, ⟨249, false, (212636727493/250000000000)⟩, ⟨123, false, (20060560083/31250000000)⟩, ⟨59, false, (77688837837/125000000000)⟩, ⟨58, false, (874077/1000000)⟩, ⟨48, false, (148657/200000)⟩, ⟨13, false, (130057482131/200000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨29, false, (117366217749/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 16, 18, 21, 22, 23, 26, 29, 30, 33, 38, 41, 43, 49, 51, 52, 53, 54, 55, 56, 57, 61, 63, 64, 65, 67, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 26, [55, 38, 11, 23, 12, 39, 26], ⟨78, true, (9209/50000)⟩⟩, ⟨.polynomial 27, [9, 22, 14, 24, 21, 16, 30], ⟨278, true, (78811/500000)⟩⟩, ⟨.polynomial 28, [15, 40, 9, 0, 49, 17, 32], ⟨178, true, (28823/200000)⟩⟩, ⟨.polynomial 33, [20, 53, 4], ⟨39, true, (218621/500000)⟩⟩, ⟨.polynomial 69, [7, 54, 4], ⟨89, true, (51849/125000)⟩⟩, ⟨.polynomial 39, [11, 53, 47], ⟨123, true, (357627/1000000)⟩⟩, ⟨.polynomial 71, [25, 11, 8], ⟨349, true, (353089/1000000)⟩⟩, ⟨.polynomial 44, [50, 12, 25], ⟨359, true, (387713/1000000)⟩⟩]
def state74 : List Endpoint := [⟨359, true, (387713/1000000)⟩, ⟨349, true, (353089/1000000)⟩, ⟨123, true, (357627/1000000)⟩, ⟨89, true, (51849/125000)⟩, ⟨39, true, (218621/500000)⟩, ⟨178, true, (28823/200000)⟩, ⟨278, true, (78811/500000)⟩, ⟨78, true, (9209/50000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 45, [30, 23, 5], ⟨148, true, (438757/1000000)⟩⟩, ⟨.polynomial 79, [24, 11, 47], ⟨489, true, (359579/1000000)⟩⟩, ⟨.polynomial 77, [25, 38], ⟨347, true, (11783/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [48, 57, 61, 68, 10, 9, 49], ⟨678, true, (15483/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 54, 63, 29, 23, 4, 52], ⟨569, true, (8661/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 55, 64, 30, 23, 18, 38], ⟨679, true, (39441/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [48, 29, 13, 67, 25, 55, 23], ⟨579, true, (86359/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [47, 2, 65, 67, 70, 11], ⟨36, true, (3877/25000)⟩⟩]
def state75 : List Endpoint := [⟨36, true, (3877/25000)⟩, ⟨579, true, (86359/500000)⟩, ⟨679, true, (39441/250000)⟩, ⟨569, true, (8661/50000)⟩, ⟨678, true, (15483/125000)⟩, ⟨347, true, (11783/125000)⟩, ⟨489, true, (359579/1000000)⟩, ⟨148, true, (438757/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [47, 58, 64, 22, 30, 9, 23], ⟨469, true, (206021/1000000)⟩⟩, ⟨.polynomial 53, [1, 67, 18], ⟨39, true, (109311/250000)⟩⟩, ⟨.polynomial 72, [42, 68, 1], ⟨49, true, (426483/1000000)⟩⟩, ⟨.polynomial 55, [71, 69, 6], ⟨59, true, (17961/50000)⟩⟩, ⟨.polynomial 57, [36, 70, 6], ⟨79, true, (351581/1000000)⟩⟩, ⟨.polynomial 60, [64, 26, 6], ⟨359, true, (193859/500000)⟩⟩, ⟨.polynomial 74, [76, 12, 17, 66, 56], ⟨389, true, (96889/1000000)⟩⟩, ⟨.polynomial 17, [46, 3, 61, 78, 0, 27, 56], ⟨379, true, (122001/1000000)⟩⟩]
def state76 : List Endpoint := [⟨379, true, (122001/1000000)⟩, ⟨389, true, (96889/1000000)⟩, ⟨359, true, (193859/500000)⟩, ⟨79, true, (351581/1000000)⟩, ⟨59, true, (17961/50000)⟩, ⟨49, true, (426483/1000000)⟩, ⟨39, true, (109311/250000)⟩, ⟨469, true, (206021/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨379, true, (122001/1000000)⟩, ⟨359, true, (193859/500000)⟩, ⟨79, true, (351581/1000000)⟩, ⟨59, true, (17961/50000)⟩, ⟨49, true, (426483/1000000)⟩, ⟨39, true, (109311/250000)⟩, ⟨678, true, (15483/125000)⟩, ⟨347, true, (11783/125000)⟩, ⟨148, true, (438757/1000000)⟩, ⟨123, true, (357627/1000000)⟩, ⟨124, true, (716083/1000000)⟩, ⟨478, true, (129753/1000000)⟩, ⟨378, true, (96259/1000000)⟩, ⟨359, false, (88881/125000)⟩, ⟨349, false, (3880183239/5000000000)⟩, ⟨35, false, (874883/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2340419869/3906250000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 2, 3, 4, 5, 6, 12, 13, 15, 18, 37, 39, 47, 50, 51, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 80, 82] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 76, [28, 1, 2, 22, 4, 20, 15], ⟨479, true, (136829/1000000)⟩⟩, ⟨.polynomial 26, [30, 17, 4, 13, 6, 18, 14], ⟨78, true, (92091/500000)⟩⟩, ⟨.polynomial 36, [30, 0, 13], ⟨48, true, (81387/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [17, 2, 3, 10, 12, 13, 27], ⟨127, true, (361577/1000000)⟩⟩]
def state77 : List Endpoint := [⟨127, true, (361577/1000000)⟩, ⟨48, true, (81387/200000)⟩, ⟨78, true, (92091/500000)⟩, ⟨479, true, (136829/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-81387/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-17961/50000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-357627/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-438757/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-92091/500000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-15483/125000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-351581/1000000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-361577/1000000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (81387/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((81387/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (17961/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((17961/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (357627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((357627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨148, true, (438757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((438757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (92091/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((92091/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (15483/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((15483/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have he := hb (⟨79, true, (351581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((351581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (361577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((361577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32147/250000),(403869/1000000)), ((15111/100000),(1851/4000)), ((15599/25000),(437169/500000)), ((267569/500000),(868651/1000000)), ((578057/1000000),(437169/500000)), ((309951/500000),(868651/1000000)), ((9473/62500),(369607/1000000)), ((384579/1000000),(76601/125000)), ((56259/125000),(390699/500000)), ((81317/250000),(674203/1000000)), ((196657/250000),1), ((32147/250000),(429963/1000000)), ((166303/1000000),(57797/125000)), ((798499/1000000),1)]

def box0 : Box := [((125923/1000000),(207759/500000)), ((70297/500000),(463443/1000000)), ((15589/25000),(874883/1000000)), ((266429/500000),(108651/125000)), ((114961/200000),(874883/1000000)), ((123903/200000),(108651/125000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(618747/1000000)), ((84913/200000),(195487/250000)), ((284173/1000000),(338721/500000)), ((12266/15625),1), ((126653/1000000),(462273/1000000)), ((165721/1000000),(463913/1000000)), ((796997/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(70297/500000)⟩, ⟨1,3,true,(266429/500000)⟩, ⟨1,11,false,(462273/1000000)⟩, ⟨2,4,true,(114961/200000)⟩, ⟨2,12,false,(463913/1000000)⟩, ⟨3,11,true,(126653/1000000)⟩, ⟨4,1,false,(463443/1000000)⟩, ⟨5,12,true,(165721/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125923/1000000),(207759/500000)), ((70297/500000),(463443/1000000)), ((15589/25000),(874757/1000000)), ((266429/500000),(108651/125000)), ((114961/200000),(874883/1000000)), ((123903/200000),(43443/50000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(19289/31250)), ((84913/200000),(195487/250000)), ((321809/1000000),(338721/500000)), ((157081/200000),1), ((126653/1000000),(430451/1000000)), ((165721/1000000),(463913/1000000)), ((398943/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(874757/1000000)⟩, ⟨6,10,true,(157081/200000)⟩, ⟨7,11,false,(430451/1000000)⟩, ⟨8,5,false,(43443/50000)⟩, ⟨8,13,true,(398943/500000)⟩, ⟨9,7,false,(19289/31250)⟩, ⟨10,9,true,(155207/500000)⟩, ⟨11,9,true,(321809/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125923/1000000),(10319/25000)), ((70297/500000),(463443/1000000)), ((15589/25000),(874757/1000000)), ((266429/500000),(108651/125000)), ((114961/200000),(874883/1000000)), ((123903/200000),(43443/50000)), ((147751/1000000),(185367/500000)), ((378371/1000000),(19289/31250)), ((27953/62500),(781843/1000000)), ((321809/1000000),(676679/1000000)), ((157081/200000),1), ((126653/1000000),(430451/1000000)), ((165721/1000000),(463913/1000000)), ((398943/500000),1)]
def cutGroup2 : List Cut := [⟨12,0,false,(10319/25000)⟩, ⟨12,7,true,(378371/1000000)⟩, ⟨13,9,false,(676679/1000000)⟩, ⟨14,6,true,(147751/1000000)⟩, ⟨15,6,false,(185367/500000)⟩, ⟨16,8,false,(781843/1000000)⟩, ⟨17,8,true,(43937/100000)⟩, ⟨18,8,true,(27953/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63337/500000),(10319/25000)), ((70297/500000),(463443/1000000)), ((15589/25000),(174939/200000)), ((266429/500000),(34753/40000)), ((114961/200000),(174939/200000)), ((123903/200000),(34753/40000)), ((147751/1000000),(185367/500000)), ((378371/1000000),(19289/31250)), ((27953/62500),(781843/1000000)), ((321809/1000000),(676679/1000000)), ((157081/200000),1), ((63337/500000),(430451/1000000)), ((165721/1000000),(463913/1000000)), ((398943/500000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(43443/50000)⟩, ⟨20,4,false,(874757/1000000)⟩, ⟨21,0,true,(63337/500000)⟩, ⟨22,11,true,(63337/500000)⟩, ⟨23,2,false,(174939/200000)⟩, ⟨24,4,false,(174939/200000)⟩, ⟨25,3,false,(34753/40000)⟩, ⟨26,5,false,(34753/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25337/200000),(10319/25000)), ((37257/250000),(463443/1000000)), ((124767/200000),(174939/200000)), ((533609/1000000),(34753/40000)), ((11541/20000),(174939/200000)), ((619649/1000000),(34753/40000)), ((147751/1000000),(185367/500000)), ((378371/1000000),(19289/31250)), ((27953/62500),(781843/1000000)), ((321809/1000000),(676679/1000000)), ((157081/200000),1), ((128157/1000000),(430451/1000000)), ((165721/1000000),(231683/500000)), ((398943/500000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(124767/200000)⟩, ⟨27,5,true,(619649/1000000)⟩, ⟨28,0,true,(25337/200000)⟩, ⟨0,1,true,(37257/250000)⟩, ⟨1,3,true,(533609/1000000)⟩, ⟨2,4,true,(11541/20000)⟩, ⟨2,12,false,(231683/500000)⟩, ⟨3,11,true,(128157/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25337/200000),(10319/25000)), ((37257/250000),(231537/500000)), ((124767/200000),(437219/500000)), ((533609/1000000),(34753/40000)), ((11541/20000),(174939/200000)), ((619649/1000000),(868771/1000000)), ((147751/1000000),(185367/500000)), ((378371/1000000),(76953/125000)), ((27953/62500),(781843/1000000)), ((321809/1000000),(676679/1000000)), ((393181/500000),1), ((128157/1000000),(107517/250000)), ((41503/250000),(231683/500000)), ((9977/12500),1)]
def cutGroup5 : List Cut := [⟨4,1,false,(231537/500000)⟩, ⟨5,12,true,(41503/250000)⟩, ⟨6,2,false,(437219/500000)⟩, ⟨6,10,true,(393181/500000)⟩, ⟨7,11,false,(107517/250000)⟩, ⟨8,5,false,(868771/1000000)⟩, ⟨8,13,true,(9977/12500)⟩, ⟨9,7,false,(76953/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25337/200000),(409567/1000000)), ((37257/250000),(231537/500000)), ((124767/200000),(437219/500000)), ((533609/1000000),(34753/40000)), ((11541/20000),(174939/200000)), ((619649/1000000),(868771/1000000)), ((18809/125000),(185127/500000)), ((15221/40000),(76953/125000)), ((112331/250000),(195403/250000)), ((161943/500000),(135127/200000)), ((393181/500000),1), ((128157/1000000),(107517/250000)), ((41503/250000),(231683/500000)), ((9977/12500),1)]
def cutGroup6 : List Cut := [⟨11,9,true,(161943/500000)⟩, ⟨12,0,false,(409567/1000000)⟩, ⟨12,7,true,(15221/40000)⟩, ⟨13,9,false,(135127/200000)⟩, ⟨14,6,true,(18809/125000)⟩, ⟨15,6,false,(185127/500000)⟩, ⟨16,8,false,(195403/250000)⟩, ⟨18,8,true,(112331/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128203/1000000),(409567/1000000)), ((37257/250000),(231537/500000)), ((124767/200000),(874421/1000000)), ((533609/1000000),(10859/12500)), ((11541/20000),(874421/1000000)), ((619649/1000000),(10859/12500)), ((18809/125000),(185127/500000)), ((15221/40000),(76953/125000)), ((112331/250000),(195403/250000)), ((161943/500000),(135127/200000)), ((393181/500000),1), ((128203/1000000),(107517/250000)), ((41503/250000),(231683/500000)), ((9977/12500),1)]
def cutGroup7 : List Cut := [⟨19,3,false,(868771/1000000)⟩, ⟨20,4,false,(437219/500000)⟩, ⟨21,0,true,(128203/1000000)⟩, ⟨22,11,true,(128203/1000000)⟩, ⟨23,2,false,(874421/1000000)⟩, ⟨24,4,false,(874421/1000000)⟩, ⟨25,3,false,(10859/12500)⟩, ⟨26,5,false,(10859/12500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128203/1000000),(409567/1000000)), ((15111/100000),(1851/4000)), ((623911/1000000),(874421/1000000)), ((267569/500000),(10859/12500)), ((578057/1000000),(874421/1000000)), ((619843/1000000),(10859/12500)), ((18809/125000),(185127/500000)), ((15221/40000),(76953/125000)), ((112331/250000),(195403/250000)), ((161943/500000),(135127/200000)), ((393181/500000),1), ((5143/40000),(107517/250000)), ((41503/250000),(57797/125000)), ((9977/12500),1)]
def cutGroup8 : List Cut := [⟨27,2,true,(623911/1000000)⟩, ⟨27,5,true,(619843/1000000)⟩, ⟨0,1,true,(15111/100000)⟩, ⟨1,3,true,(267569/500000)⟩, ⟨2,4,true,(578057/1000000)⟩, ⟨2,12,false,(57797/125000)⟩, ⟨3,11,true,(5143/40000)⟩, ⟨4,1,false,(1851/4000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128203/1000000),(409567/1000000)), ((15111/100000),(1851/4000)), ((623911/1000000),(874349/1000000)), ((267569/500000),(10859/12500)), ((578057/1000000),(874421/1000000)), ((619843/1000000),(434333/500000)), ((18809/125000),(185127/500000)), ((15221/40000),(76601/125000)), ((112331/250000),(195403/250000)), ((81317/250000),(135127/200000)), ((196657/250000),1), ((5143/40000),(429963/1000000)), ((166303/1000000),(57797/125000)), ((798499/1000000),1)]
def cutGroup9 : List Cut := [⟨5,12,true,(166303/1000000)⟩, ⟨6,2,false,(874349/1000000)⟩, ⟨6,10,true,(196657/250000)⟩, ⟨7,11,false,(429963/1000000)⟩, ⟨8,5,false,(434333/500000)⟩, ⟨8,13,true,(798499/1000000)⟩, ⟨9,7,false,(76601/125000)⟩, ⟨11,9,true,(81317/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128203/1000000),(403869/1000000)), ((15111/100000),(1851/4000)), ((623911/1000000),(874349/1000000)), ((267569/500000),(434333/500000)), ((578057/1000000),(874421/1000000)), ((619843/1000000),(434333/500000)), ((9473/62500),(369607/1000000)), ((384579/1000000),(76601/125000)), ((56259/125000),(390699/500000)), ((81317/250000),(674203/1000000)), ((196657/250000),1), ((5143/40000),(429963/1000000)), ((166303/1000000),(57797/125000)), ((798499/1000000),1)]
def cutGroup10 : List Cut := [⟨12,0,false,(403869/1000000)⟩, ⟨12,7,true,(384579/1000000)⟩, ⟨13,9,false,(674203/1000000)⟩, ⟨14,6,true,(9473/62500)⟩, ⟨15,6,false,(369607/1000000)⟩, ⟨16,8,false,(390699/500000)⟩, ⟨18,8,true,(56259/125000)⟩, ⟨19,3,false,(434333/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((32147/250000),(403869/1000000)), ((15111/100000),(1851/4000)), ((15599/25000),(437169/500000)), ((267569/500000),(868651/1000000)), ((578057/1000000),(437169/500000)), ((619843/1000000),(868651/1000000)), ((9473/62500),(369607/1000000)), ((384579/1000000),(76601/125000)), ((56259/125000),(390699/500000)), ((81317/250000),(674203/1000000)), ((196657/250000),1), ((32147/250000),(429963/1000000)), ((166303/1000000),(57797/125000)), ((798499/1000000),1)]
def cutGroup11 : List Cut := [⟨20,4,false,(874349/1000000)⟩, ⟨21,0,true,(32147/250000)⟩, ⟨22,11,true,(32147/250000)⟩, ⟨23,2,false,(437169/500000)⟩, ⟨24,4,false,(437169/500000)⟩, ⟨25,3,false,(868651/1000000)⟩, ⟨26,5,false,(868651/1000000)⟩, ⟨27,2,true,(15599/25000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,5,true,(309951/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11304628743/100000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((42426893103/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3076806397/62500000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-136667629763/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((54302149687/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-69752504811/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-68266874723/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1607171263/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1569543721/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-28277909297/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((77355254709/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9753516921/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((58366831983/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-99790617641/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((21006816369/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨138, false, (1859147611/3125000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨34, false, (202561391079/250000000000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨25, false, (157244408493/250000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (89227367597/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨289, true, (129332175517/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (68266874723/500000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (207887649597/500000000000)⟩, ⟨249, true, (50932036743/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (37295221037/125000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (210986731993/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨39, true, (313397961107/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (321155607041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((321155607041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (202418125033/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((202418125033/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (645014501739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((645014501739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1859147611/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1859147611/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (141607/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((141607/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437169/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437169/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (773584210707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((773584210707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (6957332263/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((6957332263/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (868651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((868651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (115629539163/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((115629539163/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (626844419/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((626844419/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (205069081947/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((205069081947/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (420379824183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((420379824183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (157058181357/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((157058181357/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (180807/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((180807/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (157058181357/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((157058181357/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (30849509771/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((30849509771/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (217853/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((217853/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (323532601647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((323532601647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16076030307/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16076030307/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (740063/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((740063/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (102670578793/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((102670578793/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (323532601647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((323532601647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437169/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437169/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (202561391079/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((202561391079/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (57837738511/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((57837738511/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (157244408493/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((157244408493/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1237893741/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1237893741/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (89227367597/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-89227367597/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (584086313147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-584086313147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (68223701721/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-68223701721/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62831/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62831/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (129332175517/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-129332175517/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (68266874723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-68266874723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (207887649597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-207887649597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (50932036743/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-50932036743/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (37295221037/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-37295221037/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (210986731993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-210986731993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (47438608921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-47438608921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (313397961107/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-313397961107/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (605421201293/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-605421201293/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (6321932579/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-6321932579/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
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
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 5 7 8 9
def clause : Clause := [[(-1,[578, 139]), (-1,[789, 135]), (1,[589, 137]), (-1,[579, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (-1,[47, 289]), (1,[27, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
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
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 65, 60], ⟨147, false, (496651/1000000)⟩⟩, ⟨.polynomial 1, [62, 59, 33], ⟨128, true, (322533/1000000)⟩⟩, ⟨.polynomial 2, [95, 80, 90, 89, 24], ⟨25, true, (118619/500000)⟩⟩, ⟨.polynomial 3, [90, 77, 88, 83, 20], ⟨36, true, (27699/200000)⟩⟩, ⟨.polynomial 4, [74, 56, 73, 58, 7], ⟨234, true, (32233/250000)⟩⟩, ⟨.polynomial 4, [75, 57, 74, 59, 21], ⟨138, true, (122097/1000000)⟩⟩, ⟨.polynomial 5, [89, 71, 88, 73, 34], ⟨147, true, (73099/500000)⟩⟩, ⟨.polynomial 6, [4, 57, 94, 69, 22], ⟨57, true, (108357/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (108357/1000000)⟩, ⟨147, true, (73099/500000)⟩, ⟨138, true, (122097/1000000)⟩, ⟨234, true, (32233/250000)⟩, ⟨36, true, (27699/200000)⟩, ⟨25, true, (118619/500000)⟩, ⟨128, true, (322533/1000000)⟩, ⟨147, false, (496651/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [75, 55, 69, 62, 22], ⟨146, true, (183531/1000000)⟩⟩, ⟨.polynomial 8, [72, 56, 70, 60, 23], ⟨156, true, (148013/1000000)⟩⟩, ⟨.polynomial 9, [80, 46, 69, 61, 21], ⟨139, true, (28787/125000)⟩⟩, ⟨.polynomial 10, [78, 47, 70, 55, 22], ⟨149, true, (61679/500000)⟩⟩, ⟨.polynomial 11, [10, 48, 71, 49, 23], ⟨189, true, (157963/1000000)⟩⟩, ⟨.polynomial 12, [95, 73, 89, 78, 12], ⟨27, true, (104487/1000000)⟩⟩, ⟨.polynomial 13, [49, 95, 43, 98, 48, 96, 35], ⟨579, true, (46983/500000)⟩⟩, ⟨.polynomial 14, [85, 95, 62, 12, 76, 102, 34], ⟨236, true, (161211/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (161211/1000000)⟩, ⟨579, true, (46983/500000)⟩, ⟨27, true, (104487/1000000)⟩, ⟨189, true, (157963/1000000)⟩, ⟨149, true, (61679/500000)⟩, ⟨139, true, (28787/125000)⟩, ⟨156, true, (148013/1000000)⟩, ⟨146, true, (183531/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [77, 95, 48, 13, 14, 96, 35], ⟨268, true, (70551/500000)⟩⟩, ⟨.polynomial 16, [64, 95, 48, 104, 6, 97, 36], ⟨369, true, (160213/1000000)⟩⟩, ⟨.polynomial 17, [64, 96, 47, 105, 63, 10, 36], ⟨379, true, (3311/31250)⟩⟩, ⟨.polynomial 18, [87, 96, 63, 109, 86, 99, 30], ⟨46, true, (125207/1000000)⟩⟩, ⟨.polynomial 19, [88, 96, 64, 6, 83, 102, 33], ⟨57, true, (37481/250000)⟩⟩, ⟨.polynomial 20, [108, 80, 69, 112, 99, 91, 32], ⟨39, true, (332449/1000000)⟩⟩, ⟨.polynomial 21, [51, 73, 9, 72, 52, 71, 26], ⟨178, true, (109683/1000000)⟩⟩, ⟨.polynomial 22, [103, 12, 97, 74, 101, 70, 46], ⟨569, true, (157147/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (157147/1000000)⟩, ⟨178, true, (109683/1000000)⟩, ⟨39, true, (332449/1000000)⟩, ⟨57, true, (37481/250000)⟩, ⟨46, true, (125207/1000000)⟩, ⟨379, true, (3311/31250)⟩, ⟨369, true, (160213/1000000)⟩, ⟨268, true, (70551/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [59, 13, 53, 75, 9, 18, 24], ⟨137, true, (4243/31250)⟩⟩, ⟨.polynomial 24, [13, 8, 84, 64, 89, 57, 38], ⟨689, true, (19159/125000)⟩⟩, ⟨.polynomial 25, [94, 57, 70, 83, 93, 2, 37], ⟨469, true, (179479/1000000)⟩⟩, ⟨.polynomial 26, [114, 56, 105, 73, 5, 62, 31], ⟨78, true, (31967/200000)⟩⟩, ⟨.polynomial 27, [23, 5, 95, 74, 98, 66, 36], ⟨278, true, (120451/1000000)⟩⟩, ⟨.polynomial 28, [96, 58, 17, 0, 88, 67, 41], ⟨178, true, (1253/10000)⟩⟩, ⟨.polynomial 29, [122, 59, 95, 102, 112, 86, 32], ⟨27, true, (6027/50000)⟩⟩, ⟨.polynomial 30, [118, 60, 81, 103, 10, 76, 31], ⟨37, true, (30513/200000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (30513/200000)⟩, ⟨27, true, (6027/50000)⟩, ⟨178, true, (1253/10000)⟩, ⟨278, true, (120451/1000000)⟩, ⟨78, true, (31967/200000)⟩, ⟨469, true, (179479/1000000)⟩, ⟨689, true, (19159/125000)⟩, ⟨137, true, (4243/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [98, 61, 72, 88, 97, 6, 34], ⟨267, true, (99621/1000000)⟩⟩, ⟨.polynomial 32, [2, 115, 98], ⟨24, true, (15327/50000)⟩⟩, ⟨.polynomial 33, [30, 108, 16], ⟨39, true, (97927/250000)⟩⟩, ⟨.polynomial 34, [15, 112, 26], ⟨14, true, (200869/500000)⟩⟩, ⟨.polynomial 35, [16, 110, 9], ⟨49, true, (198843/500000)⟩⟩, ⟨.polynomial 36, [119, 9, 75], ⟨48, true, (69167/200000)⟩⟩, ⟨.polynomial 37, [118, 115, 28], ⟨15, true, (334013/1000000)⟩⟩, ⟨.polynomial 38, [119, 113, 15], ⟨59, true, (343147/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (343147/1000000)⟩, ⟨15, true, (334013/1000000)⟩, ⟨48, true, (69167/200000)⟩, ⟨49, true, (198843/500000)⟩, ⟨14, true, (200869/500000)⟩, ⟨39, true, (97927/250000)⟩, ⟨24, true, (15327/50000)⟩, ⟨267, true, (99621/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (343147/1000000)⟩, ⟨15, true, (334013/1000000)⟩, ⟨48, true, (69167/200000)⟩, ⟨49, true, (198843/500000)⟩, ⟨14, true, (200869/500000)⟩, ⟨39, true, (97927/250000)⟩, ⟨24, true, (15327/50000)⟩, ⟨267, true, (99621/1000000)⟩, ⟨37, true, (30513/200000)⟩, ⟨27, true, (6027/50000)⟩, ⟨178, true, (1253/10000)⟩, ⟨78, true, (31967/200000)⟩, ⟨137, true, (4243/31250)⟩, ⟨57, true, (37481/250000)⟩, ⟨379, true, (3311/31250)⟩, ⟨369, true, (160213/1000000)⟩, ⟨268, true, (70551/500000)⟩, ⟨236, true, (161211/1000000)⟩, ⟨579, true, (46983/500000)⟩, ⟨149, true, (61679/500000)⟩, ⟨139, true, (28787/125000)⟩, ⟨156, true, (148013/1000000)⟩, ⟨146, true, (183531/1000000)⟩, ⟨147, true, (73099/500000)⟩, ⟨138, true, (122097/1000000)⟩, ⟨36, true, (27699/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨34, false, (202561391079/250000000000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨25, false, (157244408493/250000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (207887649597/500000000000)⟩, ⟨249, true, (50932036743/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 36, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 78, 81, 82, 83, 84, 85, 87, 90, 91, 92, 93, 94, 95, 97, 99, 101, 102, 103, 104, 105, 107, 108, 109, 111, 113, 114, 115, 117, 120, 122, 124, 126, 127, 128, 129, 130, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [17, 75, 66], ⟨123, true, (347211/1000000)⟩⟩, ⟨.polynomial 40, [39, 80, 24], ⟨127, false, (629453/1000000)⟩⟩, ⟨.polynomial 41, [77, 9, 59], ⟨127, true, (285621/1000000)⟩⟩, ⟨.polynomial 42, [78, 19, 59], ⟨128, true, (163551/500000)⟩⟩, ⟨.polynomial 43, [71, 18, 22], ⟨359, true, (146459/500000)⟩⟩, ⟨.polynomial 44, [28, 65, 15], ⟨148, true, (182249/500000)⟩⟩, ⟨.polynomial 45, [64, 24, 60], ⟨589, true, (139983/500000)⟩⟩, ⟨.polynomial 46, [9, 60], ⟨248, true, (68297/500000)⟩⟩]
def state5 : List Endpoint := [⟨248, true, (68297/500000)⟩, ⟨589, true, (139983/500000)⟩, ⟨148, true, (182249/500000)⟩, ⟨359, true, (146459/500000)⟩, ⟨128, true, (163551/500000)⟩, ⟨127, true, (285621/1000000)⟩, ⟨127, false, (629453/1000000)⟩, ⟨123, true, (347211/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [7, 6], ⟨237, true, (133571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,3, true⟩, [62, 88, 98, 18, 105, 59], ⟨37, false, (110557/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 89, 99, 19, 14, 90], ⟨147, true, (1029/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [64, 90, 100, 20, 14, 89], ⟨479, true, (7561/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [65, 91, 101, 21, 98, 86, 31], ⟨179, true, (126859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 86, 98, 108, 105, 96, 8], ⟨356, true, (69481/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 84, 103, 22, 15, 82, 78], ⟨157, true, (8263/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 82, 28, 23, 17, 84, 77], ⟨478, true, (119893/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (119893/1000000)⟩, ⟨157, true, (8263/40000)⟩, ⟨356, true, (69481/200000)⟩, ⟨179, true, (126859/1000000)⟩, ⟨479, true, (7561/62500)⟩, ⟨147, true, (1029/6250)⟩, ⟨37, false, (110557/200000)⟩, ⟨237, true, (133571/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 82, 103, 41, 16, 11, 75], ⟨569, true, (31537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 83, 104, 42, 101, 31, 4], ⟨679, true, (67649/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [64, 2, 29, 107, 18, 79, 11], ⟨579, true, (157019/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 40, 106, 107, 25, 100, 99], ⟨246, true, (68989/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [64, 41, 107, 108, 109, 83, 9], ⟨467, true, (1614/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [63, 4, 106, 109, 113, 26], ⟨36, true, (150299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 89, 98, 13, 117, 0, 110], ⟨67, true, (6273/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 90, 99, 14, 97, 43, 82], ⟨179, true, (33643/250000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (33643/250000)⟩, ⟨67, true, (6273/62500)⟩, ⟨36, true, (150299/1000000)⟩, ⟨467, true, (1614/15625)⟩, ⟨246, true, (68989/200000)⟩, ⟨579, true, (157019/1000000)⟩, ⟨679, true, (67649/500000)⟩, ⟨569, true, (31537/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 46, 99, 4, 106, 93, 48], ⟨368, true, (52277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 14, 22, 104, 107, 94, 49], ⟨378, true, (19223/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 11, 38, 93, 95, 88, 20], ⟨478, true, (60939/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [55, 81, 15, 0, 33, 121, 120], ⟨27, true, (164369/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [56, 82, 16, 1, 108, 24, 102], ⟨127, true, (347857/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 83, 17, 2, 51, 85, 84], ⟨167, true, (106053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 40, 88, 15, 113, 29, 112], ⟨237, true, (150983/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 85, 12, 89, 123, 122, 36], ⟨37, true, (210443/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (210443/1000000)⟩, ⟨237, true, (150983/1000000)⟩, ⟨167, true, (106053/1000000)⟩, ⟨127, true, (347857/1000000)⟩, ⟨27, true, (164369/1000000)⟩, ⟨478, true, (60939/500000)⟩, ⟨378, true, (19223/200000)⟩, ⟨368, true, (52277/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (210443/1000000)⟩, ⟨237, true, (150983/1000000)⟩, ⟨167, true, (106053/1000000)⟩, ⟨127, true, (347857/1000000)⟩, ⟨27, true, (164369/1000000)⟩, ⟨478, true, (60939/500000)⟩, ⟨378, true, (19223/200000)⟩, ⟨368, true, (52277/500000)⟩, ⟨179, true, (33643/250000)⟩, ⟨67, true, (6273/62500)⟩, ⟨36, true, (150299/1000000)⟩, ⟨467, true, (1614/15625)⟩, ⟨579, true, (157019/1000000)⟩, ⟨679, true, (67649/500000)⟩, ⟨569, true, (31537/200000)⟩, ⟨157, true, (8263/40000)⟩, ⟨356, true, (69481/200000)⟩, ⟨37, false, (110557/200000)⟩, ⟨248, true, (68297/500000)⟩, ⟨123, true, (347211/1000000)⟩, ⟨59, true, (343147/1000000)⟩, ⟨14, true, (200869/500000)⟩, ⟨178, true, (1253/10000)⟩, ⟨57, true, (37481/250000)⟩, ⟨379, true, (3311/31250)⟩, ⟨369, true, (160213/1000000)⟩, ⟨139, true, (28787/125000)⟩, ⟨156, true, (148013/1000000)⟩, ⟨138, true, (122097/1000000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨25, false, (157244408493/250000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (207887649597/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 22, 24, 31, 32, 36, 42, 45, 46, 47, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [29, 56, 12, 58, 67, 28, 26], ⟨137, true, (102327/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [30, 57, 13, 59, 17, 8, 26], ⟨367, true, (5911/40000)⟩⟩, ⟨.polynomial 48, [22, 55], ⟨259, true, (32163/125000)⟩⟩, ⟨.polynomial 49, [81, 40], ⟨249, true, (111317/250000)⟩⟩, ⟨.polynomial 50, [15, 6], ⟨124, true, (716199/1000000)⟩⟩, ⟨.polynomial 51, [9, 90, 82], ⟨24, true, (350369/1000000)⟩⟩, ⟨.polynomial 52, [16, 87, 31], ⟨39, true, (50439/125000)⟩⟩, ⟨.polynomial 53, [91, 88, 21], ⟨59, true, (68737/200000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (68737/200000)⟩, ⟨39, true, (50439/125000)⟩, ⟨24, true, (350369/1000000)⟩, ⟨124, true, (716199/1000000)⟩, ⟨249, true, (111317/250000)⟩, ⟨259, true, (32163/125000)⟩, ⟨367, true, (5911/40000)⟩, ⟨137, true, (102327/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [91, 17, 10], ⟨17, true, (299421/1000000)⟩⟩, ⟨.polynomial 55, [18, 90, 22], ⟨79, true, (164333/500000)⟩⟩, ⟨.polynomial 56, [11, 85, 76], ⟨235, true, (336983/1000000)⟩⟩, ⟨.polynomial 57, [80, 9, 22], ⟨346, true, (344071/1000000)⟩⟩, ⟨.polynomial 58, [78, 36, 24], ⟨359, true, (355971/1000000)⟩⟩, ⟨.polynomial 59, [71, 25, 69], ⟨589, true, (343019/1000000)⟩⟩, ⟨.polynomial 2, [106, 6, 103, 102, 64], ⟨25, true, (122281/500000)⟩⟩, ⟨.polynomial 3, [103, 96, 8, 99, 60], ⟨36, true, (76039/500000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (76039/500000)⟩, ⟨25, true, (122281/500000)⟩, ⟨589, true, (343019/1000000)⟩, ⟨359, true, (355971/1000000)⟩, ⟨346, true, (344071/1000000)⟩, ⟨235, true, (336983/1000000)⟩, ⟨79, true, (164333/500000)⟩, ⟨17, true, (299421/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [35, 34, 96, 11, 54], ⟨234, true, (71061/500000)⟩⟩, ⟨.polynomial 4, [36, 85, 97, 87, 61], ⟨138, true, (66097/500000)⟩⟩, ⟨.polynomial 5, [39, 95, 103, 13, 73], ⟨147, true, (6719/40000)⟩⟩, ⟨.polynomial 7, [14, 84, 93, 89, 61], ⟨146, true, (186817/1000000)⟩⟩, ⟨.polynomial 9, [39, 79, 93, 87, 59], ⟨139, true, (23803/100000)⟩⟩, ⟨.polynomial 10, [16, 80, 94, 84, 60], ⟨149, true, (1007/8000)⟩⟩, ⟨.polynomial 14, [41, 106, 87, 7, 96, 110, 69], ⟨236, true, (172067/1000000)⟩⟩, ⟨.polynomial 17, [29, 15, 79, 111, 87, 46, 69], ⟨379, true, (2963/25000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (2963/25000)⟩, ⟨236, true, (172067/1000000)⟩, ⟨149, true, (1007/8000)⟩, ⟨139, true, (23803/100000)⟩, ⟨146, true, (186817/1000000)⟩, ⟨147, true, (6719/40000)⟩, ⟨138, true, (66097/500000)⟩, ⟨234, true, (71061/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [103, 107, 87, 115, 19, 108, 63], ⟨46, true, (127723/1000000)⟩⟩, ⟨.polynomial 19, [104, 16, 88, 29, 101, 110, 66], ⟨57, true, (82769/500000)⟩⟩, ⟨.polynomial 61, [114, 98, 13, 117, 18, 3, 76], ⟨256, true, (180853/1000000)⟩⟩, ⟨.polynomial 22, [111, 6, 108, 94, 19, 92, 78], ⟨569, true, (33511/200000)⟩⟩, ⟨.polynomial 62, [6, 5, 101, 16, 24, 93, 69], ⟨369, true, (45779/250000)⟩⟩, ⟨.polynomial 63, [26, 114, 21, 106, 118, 91, 83], ⟨479, true, (65057/500000)⟩⟩, ⟨.polynomial 26, [118, 86, 22, 36, 23, 88, 62], ⟨78, true, (179177/1000000)⟩⟩, ⟨.polynomial 27, [14, 53, 26, 37, 50, 36, 67], ⟨278, true, (148463/1000000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (148463/1000000)⟩, ⟨78, true, (179177/1000000)⟩, ⟨479, true, (65057/500000)⟩, ⟨369, true, (45779/250000)⟩, ⟨569, true, (33511/200000)⟩, ⟨256, true, (180853/1000000)⟩, ⟨57, true, (82769/500000)⟩, ⟨46, true, (127723/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨278, true, (148463/1000000)⟩, ⟨78, true, (179177/1000000)⟩, ⟨479, true, (65057/500000)⟩, ⟨369, true, (45779/250000)⟩, ⟨569, true, (33511/200000)⟩, ⟨256, true, (180853/1000000)⟩, ⟨57, true, (82769/500000)⟩, ⟨46, true, (127723/1000000)⟩, ⟨379, true, (2963/25000)⟩, ⟨236, true, (172067/1000000)⟩, ⟨149, true, (1007/8000)⟩, ⟨139, true, (23803/100000)⟩, ⟨146, true, (186817/1000000)⟩, ⟨147, true, (6719/40000)⟩, ⟨138, true, (66097/500000)⟩, ⟨36, true, (76039/500000)⟩, ⟨589, true, (343019/1000000)⟩, ⟨235, true, (336983/1000000)⟩, ⟨79, true, (164333/500000)⟩, ⟨24, true, (350369/1000000)⟩, ⟨124, true, (716199/1000000)⟩, ⟨249, true, (111317/250000)⟩, ⟨137, true, (102327/500000)⟩, ⟨37, true, (210443/1000000)⟩, ⟨237, true, (150983/1000000)⟩, ⟨127, true, (347857/1000000)⟩, ⟨27, true, (164369/1000000)⟩, ⟨478, true, (60939/500000)⟩, ⟨179, true, (33643/250000)⟩, ⟨579, true, (157019/1000000)⟩, ⟨157, true, (8263/40000)⟩, ⟨37, false, (110557/200000)⟩, ⟨156, true, (148013/1000000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 26, 27, 28, 31, 32, 33, 35, 36, 37, 40, 44, 47, 49, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [20, 59, 10, 0, 75, 27, 44], ⟨178, true, (141893/1000000)⟩⟩, ⟨.polynomial 33, [16, 82, 4], ⟨39, true, (214097/500000)⟩⟩, ⟨.polynomial 34, [9, 85, 14], ⟨14, true, (20377/50000)⟩⟩, ⟨.polynomial 36, [88, 4, 30], ⟨48, true, (78811/200000)⟩⟩, ⟨.polynomial 38, [88, 85, 8], ⟨59, true, (70711/200000)⟩⟩, ⟨.polynomial 39, [14, 81, 72], ⟨123, true, (358067/1000000)⟩⟩, ⟨.polynomial 64, [11, 82, 38], ⟨125, true, (210933/500000)⟩⟩, ⟨.polynomial 65, [78, 15, 9], ⟨349, true, (170817/500000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (170817/500000)⟩, ⟨125, true, (210933/500000)⟩, ⟨123, true, (358067/1000000)⟩, ⟨59, true, (70711/200000)⟩, ⟨48, true, (78811/200000)⟩, ⟨14, true, (20377/50000)⟩, ⟨39, true, (214097/500000)⟩, ⟨178, true, (141893/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [76, 16, 37], ⟨359, true, (368539/1000000)⟩⟩, ⟨.polynomial 44, [22, 36, 8], ⟨148, true, (215873/500000)⟩⟩, ⟨.polynomial 46, [6, 68], ⟨248, true, (155639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [69, 89, 96, 37, 8, 31], ⟨147, true, (168847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 86, 93, 103, 100, 29, 3], ⟨356, true, (397279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 81, 19, 36, 9, 83, 77], ⟨478, true, (62511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [69, 81, 97, 29, 9, 5, 76], ⟨569, true, (3401/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 82, 98, 30, 33, 23, 43], ⟨679, true, (9531/62500)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (9531/62500)⟩, ⟨569, true, (3401/20000)⟩, ⟨478, true, (62511/500000)⟩, ⟨356, true, (397279/1000000)⟩, ⟨147, true, (168847/1000000)⟩, ⟨248, true, (155639/1000000)⟩, ⟨148, true, (215873/500000)⟩, ⟨359, true, (368539/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [69, 2, 17, 101, 11, 79, 32], ⟨579, true, (33687/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 49, 100, 101, 36, 96, 37], ⟨246, true, (179081/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 50, 101, 102, 103, 83, 6], ⟨467, true, (103901/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [68, 4, 100, 103, 107, 17], ⟨36, true, (77899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [67, 88, 97, 44, 111, 0, 104], ⟨67, true, (4043/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 89, 98, 45, 96, 32, 83], ⟨179, true, (135567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 89, 98, 31, 43, 14, 32], ⟨469, true, (41019/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [69, 90, 99, 32, 16, 92], ⟨156, true, (29783/200000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (29783/200000)⟩, ⟨469, true, (41019/200000)⟩, ⟨179, true, (135567/1000000)⟩, ⟨67, true, (4043/40000)⟩, ⟨36, true, (77899/500000)⟩, ⟨467, true, (103901/1000000)⟩, ⟨246, true, (179081/500000)⟩, ⟨579, true, (33687/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 36, 100, 6, 104, 94, 38], ⟨368, true, (2729/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 13, 50, 103, 105, 95, 39], ⟨378, true, (24299/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 28, 34, 97, 20, 46, 101], ⟨127, true, (359281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 29, 35, 98, 94, 39, 87], ⟨167, true, (107373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 58, 50, 96, 98, 92, 18], ⟨478, true, (129031/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [64, 88, 31, 0, 48, 119, 118], ⟨27, true, (172661/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 89, 32, 1, 102, 44, 41], ⟨137, true, (212999/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [65, 30, 92, 61, 48, 25, 111], ⟨237, true, (166203/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (166203/1000000)⟩, ⟨137, true, (212999/1000000)⟩, ⟨27, true, (172661/1000000)⟩, ⟨478, true, (129031/1000000)⟩, ⟨167, true, (107373/1000000)⟩, ⟨127, true, (359281/1000000)⟩, ⟨378, true, (24299/250000)⟩, ⟨368, true, (2729/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (166203/1000000)⟩, ⟨137, true, (212999/1000000)⟩, ⟨27, true, (172661/1000000)⟩, ⟨478, true, (129031/1000000)⟩, ⟨167, true, (107373/1000000)⟩, ⟨127, true, (359281/1000000)⟩, ⟨378, true, (24299/250000)⟩, ⟨368, true, (2729/25000)⟩, ⟨156, true, (29783/200000)⟩, ⟨469, true, (41019/200000)⟩, ⟨179, true, (135567/1000000)⟩, ⟨67, true, (4043/40000)⟩, ⟨36, true, (77899/500000)⟩, ⟨467, true, (103901/1000000)⟩, ⟨246, true, (179081/500000)⟩, ⟨579, true, (33687/200000)⟩, ⟨679, true, (9531/62500)⟩, ⟨569, true, (3401/20000)⟩, ⟨356, true, (397279/1000000)⟩, ⟨248, true, (155639/1000000)⟩, ⟨123, true, (358067/1000000)⟩, ⟨14, true, (20377/50000)⟩, ⟨178, true, (141893/1000000)⟩, ⟨369, true, (45779/250000)⟩, ⟨256, true, (180853/1000000)⟩, ⟨57, true, (82769/500000)⟩, ⟨46, true, (127723/1000000)⟩, ⟨379, true, (2963/25000)⟩, ⟨124, true, (716199/1000000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 26, 29, 31, 35, 37, 38, 39, 40, 52, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [30, 56, 15, 58, 18, 7, 23], ⟨367, true, (10099/62500)⟩⟩, ⟨.polynomial 49, [29, 39], ⟨249, true, (45951/100000)⟩⟩, ⟨.polynomial 50, [15, 6], ⟨124, true, (179531/250000)⟩⟩, ⟨.polynomial 51, [5, 85, 78], ⟨24, true, (358661/1000000)⟩⟩, ⟨.polynomial 52, [16, 82, 27], ⟨39, true, (215957/500000)⟩⟩, ⟨.polynomial 66, [31, 83, 14], ⟨49, true, (212909/500000)⟩⟩, ⟨.polynomial 53, [87, 84, 23], ⟨59, true, (7121/20000)⟩⟩, ⟨.polynomial 54, [87, 18, 11], ⟨17, true, (37681/125000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (37681/125000)⟩, ⟨59, true, (7121/20000)⟩, ⟨49, true, (212909/500000)⟩, ⟨39, true, (215957/500000)⟩, ⟨24, true, (358661/1000000)⟩, ⟨124, true, (179531/250000)⟩, ⟨249, true, (45951/100000)⟩, ⟨367, true, (10099/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [19, 86, 24], ⟨79, true, (346571/1000000)⟩⟩, ⟨.polynomial 56, [9, 83, 74], ⟨235, true, (352203/1000000)⟩⟩, ⟨.polynomial 67, [34, 83, 18], ⟨125, true, (26423/62500)⟩⟩, ⟨.polynomial 57, [79, 10, 24], ⟨346, true, (71697/200000)⟩⟩, ⟨.polynomial 58, [77, 39, 27], ⟨359, true, (75991/200000)⟩⟩, ⟨.polynomial 59, [71, 28, 69], ⟨589, true, (70887/200000)⟩⟩, ⟨.polynomial 2, [103, 7, 100, 99, 65], ⟨25, true, (122981/500000)⟩⟩, ⟨.polynomial 3, [100, 93, 10, 96, 61], ⟨36, true, (156359/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (156359/1000000)⟩, ⟨25, true, (122981/500000)⟩, ⟨589, true, (70887/200000)⟩, ⟨359, true, (75991/200000)⟩, ⟨346, true, (71697/200000)⟩, ⟨125, true, (26423/62500)⟩, ⟨235, true, (352203/1000000)⟩, ⟨79, true, (346571/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [36, 35, 93, 13, 55], ⟨234, true, (38173/250000)⟩⟩, ⟨.polynomial 68, [101, 44, 12, 23, 46], ⟨389, true, (47941/500000)⟩⟩, ⟨.polynomial 4, [38, 85, 95, 87, 63], ⟨138, true, (133801/1000000)⟩⟩, ⟨.polynomial 5, [40, 94, 101, 16, 74], ⟨147, true, (10571/62500)⟩⟩, ⟨.polynomial 7, [17, 84, 93, 89, 63], ⟨146, true, (93551/500000)⟩⟩, ⟨.polynomial 9, [41, 80, 93, 87, 61], ⟨139, true, (239261/1000000)⟩⟩, ⟨.polynomial 10, [19, 81, 94, 85, 62], ⟨149, true, (126093/1000000)⟩⟩, ⟨.polynomial 14, [43, 104, 87, 8, 96, 108, 71], ⟨236, true, (173829/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (173829/1000000)⟩, ⟨149, true, (126093/1000000)⟩, ⟨139, true, (239261/1000000)⟩, ⟨146, true, (93551/500000)⟩, ⟨147, true, (10571/62500)⟩, ⟨138, true, (133801/1000000)⟩, ⟨389, true, (47941/500000)⟩, ⟨234, true, (38173/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 17, [30, 17, 80, 109, 6, 49, 71], ⟨379, true, (6127/50000)⟩⟩, ⟨.polynomial 18, [101, 105, 88, 113, 22, 106, 65], ⟨46, true, (63971/500000)⟩⟩, ⟨.polynomial 19, [102, 18, 89, 28, 15, 108, 68], ⟨57, true, (2628/15625)⟩⟩, ⟨.polynomial 69, [110, 98, 87, 115, 20, 41, 76], ⟨256, true, (38273/200000)⟩⟩, ⟨.polynomial 70, [110, 15, 19, 98, 22, 93, 81], ⟨479, true, (135517/1000000)⟩⟩, ⟨.polynomial 62, [6, 5, 101, 17, 27, 93, 71], ⟨369, true, (18957/100000)⟩⟩, ⟨.polynomial 71, [115, 87, 17, 110, 23, 94, 81], ⟨156, true, (37971/250000)⟩⟩, ⟨.polynomial 26, [116, 87, 24, 37, 26, 89, 64], ⟨78, true, (18513/100000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (18513/100000)⟩, ⟨156, true, (37971/250000)⟩, ⟨369, true, (18957/100000)⟩, ⟨479, true, (135517/1000000)⟩, ⟨256, true, (38273/200000)⟩, ⟨57, true, (2628/15625)⟩, ⟨46, true, (63971/500000)⟩, ⟨379, true, (6127/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [15, 54, 29, 38, 52, 35, 69], ⟨278, true, (158483/1000000)⟩⟩, ⟨.polynomial 28, [30, 89, 10, 0, 105, 36, 74], ⟨178, true, (146021/1000000)⟩⟩, ⟨.polynomial 33, [18, 112, 4], ⟨39, true, (438929/1000000)⟩⟩, ⟨.polynomial 34, [9, 115, 14], ⟨14, true, (102011/250000)⟩⟩, ⟨.polynomial 36, [118, 4, 39], ⟨48, true, (407161/1000000)⟩⟩, ⟨.polynomial 37, [118, 117, 6], ⟨15, true, (84471/250000)⟩⟩, ⟨.polynomial 39, [14, 111, 102], ⟨123, true, (359829/1000000)⟩⟩, ⟨.polynomial 64, [11, 112, 8], ⟨125, true, (436249/1000000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (436249/1000000)⟩, ⟨123, true, (359829/1000000)⟩, ⟨15, true, (84471/250000)⟩, ⟨48, true, (407161/1000000)⟩, ⟨14, true, (102011/250000)⟩, ⟨39, true, (438929/1000000)⟩, ⟨178, true, (146021/1000000)⟩, ⟨278, true, (158483/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨125, true, (436249/1000000)⟩, ⟨123, true, (359829/1000000)⟩, ⟨15, true, (84471/250000)⟩, ⟨48, true, (407161/1000000)⟩, ⟨14, true, (102011/250000)⟩, ⟨39, true, (438929/1000000)⟩, ⟨178, true, (146021/1000000)⟩, ⟨78, true, (18513/100000)⟩, ⟨156, true, (37971/250000)⟩, ⟨369, true, (18957/100000)⟩, ⟨479, true, (135517/1000000)⟩, ⟨57, true, (2628/15625)⟩, ⟨46, true, (63971/500000)⟩, ⟨379, true, (6127/50000)⟩, ⟨236, true, (173829/1000000)⟩, ⟨149, true, (126093/1000000)⟩, ⟨139, true, (239261/1000000)⟩, ⟨146, true, (93551/500000)⟩, ⟨147, true, (10571/62500)⟩, ⟨138, true, (133801/1000000)⟩, ⟨36, true, (156359/1000000)⟩, ⟨589, true, (70887/200000)⟩, ⟨235, true, (352203/1000000)⟩, ⟨79, true, (346571/1000000)⟩, ⟨59, true, (7121/20000)⟩, ⟨24, true, (358661/1000000)⟩, ⟨124, true, (179531/250000)⟩, ⟨249, true, (45951/100000)⟩, ⟨237, true, (166203/1000000)⟩, ⟨137, true, (212999/1000000)⟩, ⟨27, true, (172661/1000000)⟩, ⟨478, true, (129031/1000000)⟩, ⟨127, true, (359281/1000000)⟩, ⟨179, true, (135567/1000000)⟩, ⟨579, true, (33687/200000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 30, 31, 33, 36, 37, 38, 40, 41, 42, 43, 45, 50, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [74, 13, 10], ⟨349, true, (351057/1000000)⟩⟩, ⟨.polynomial 43, [72, 14, 35], ⟨359, true, (15359/40000)⟩⟩, ⟨.polynomial 44, [20, 33, 8], ⟨148, true, (111047/250000)⟩⟩, ⟨.polynomial 46, [6, 64], ⟨248, true, (32163/200000)⟩⟩, ⟨.polynomial 72, [35, 46], ⟨347, true, (93929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [66, 86, 93, 35, 9, 31], ⟨147, true, (42303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [67, 87, 94, 36, 8, 6, 75], ⟨157, true, (104097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 84, 91, 101, 98, 29, 5], ⟨356, true, (102371/250000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (102371/250000)⟩, ⟨157, true, (104097/500000)⟩, ⟨147, true, (42303/250000)⟩, ⟨347, true, (93929/1000000)⟩, ⟨248, true, (32163/200000)⟩, ⟨148, true, (111047/250000)⟩, ⟨359, true, (15359/40000)⟩, ⟨349, true, (351057/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [66, 78, 94, 28, 32, 6, 73], ⟨569, true, (172627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 79, 95, 29, 32, 22, 42], ⟨679, true, (78943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [66, 41, 17, 98, 34, 76, 31], ⟨579, true, (42929/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 19, 97, 98, 36, 93, 37], ⟨246, true, (90203/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 20, 98, 99, 100, 80, 6], ⟨467, true, (103953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 4, 97, 100, 104, 18], ⟨36, true, (19677/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [64, 85, 94, 42, 108, 0, 101], ⟨67, true, (101283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [65, 86, 95, 43, 93, 31, 80], ⟨179, true, (5429/40000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (5429/40000)⟩, ⟨67, true, (101283/1000000)⟩, ⟨36, true, (19677/125000)⟩, ⟨467, true, (103953/1000000)⟩, ⟨246, true, (90203/250000)⟩, ⟨579, true, (42929/250000)⟩, ⟨679, true, (78943/500000)⟩, ⟨569, true, (172627/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 86, 95, 30, 43, 15, 31], ⟨469, true, (13047/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 34, 96, 5, 100, 90, 36], ⟨368, true, (109947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 12, 50, 99, 101, 91, 37], ⟨378, true, (12171/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 29, 32, 14, 20, 45, 97], ⟨127, true, (362719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 30, 33, 15, 90, 37, 83], ⟨167, true, (53953/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 14, 50, 92, 94, 88, 18], ⟨478, true, (65177/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [60, 84, 32, 0, 47, 115, 114], ⟨27, true, (174221/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [61, 85, 33, 1, 98, 42, 39], ⟨137, true, (42903/200000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (42903/200000)⟩, ⟨27, true, (174221/1000000)⟩, ⟨478, true, (65177/500000)⟩, ⟨167, true, (53953/500000)⟩, ⟨127, true, (362719/1000000)⟩, ⟨378, true, (12171/125000)⟩, ⟨368, true, (109947/1000000)⟩, ⟨469, true, (13047/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [61, 30, 88, 17, 46, 25, 107], ⟨237, true, (85197/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 87, 14, 89, 17, 7, 34], ⟨367, true, (32969/200000)⟩⟩, ⟨.polynomial 49, [52, 70], ⟨249, true, (92149/200000)⟩⟩, ⟨.polynomial 50, [14, 6], ⟨124, true, (718709/1000000)⟩⟩, ⟨.polynomial 51, [5, 116, 109], ⟨24, true, (360221/1000000)⟩⟩, ⟨.polynomial 52, [15, 113, 38], ⟨39, true, (219993/500000)⟩⟩, ⟨.polynomial 66, [42, 114, 13], ⟨49, true, (214847/500000)⟩⟩, ⟨.polynomial 53, [118, 115, 22], ⟨59, true, (358627/1000000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (358627/1000000)⟩, ⟨49, true, (214847/500000)⟩, ⟨39, true, (219993/500000)⟩, ⟨24, true, (360221/1000000)⟩, ⟨124, true, (718709/1000000)⟩, ⟨249, true, (92149/200000)⟩, ⟨367, true, (32969/200000)⟩, ⟨237, true, (85197/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨59, true, (358627/1000000)⟩, ⟨49, true, (214847/500000)⟩, ⟨39, true, (219993/500000)⟩, ⟨24, true, (360221/1000000)⟩, ⟨124, true, (718709/1000000)⟩, ⟨249, true, (92149/200000)⟩, ⟨367, true, (32969/200000)⟩, ⟨237, true, (85197/500000)⟩, ⟨137, true, (42903/200000)⟩, ⟨27, true, (174221/1000000)⟩, ⟨478, true, (65177/500000)⟩, ⟨167, true, (53953/500000)⟩, ⟨127, true, (362719/1000000)⟩, ⟨378, true, (12171/125000)⟩, ⟨179, true, (5429/40000)⟩, ⟨67, true, (101283/1000000)⟩, ⟨467, true, (103953/1000000)⟩, ⟨246, true, (90203/250000)⟩, ⟨579, true, (42929/250000)⟩, ⟨679, true, (78943/500000)⟩, ⟨356, true, (102371/250000)⟩, ⟨347, true, (93929/1000000)⟩, ⟨248, true, (32163/200000)⟩, ⟨125, true, (436249/1000000)⟩, ⟨123, true, (359829/1000000)⟩, ⟨14, true, (102011/250000)⟩, ⟨178, true, (146021/1000000)⟩, ⟨57, true, (2628/15625)⟩, ⟨379, true, (6127/50000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 27, 28, 32, 33, 36, 38, 43, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [79, 15, 11], ⟨17, true, (302189/1000000)⟩⟩, ⟨.polynomial 55, [16, 78, 20], ⟨79, true, (352169/1000000)⟩⟩, ⟨.polynomial 56, [9, 75, 67], ⟨235, true, (178197/500000)⟩⟩, ⟨.polynomial 57, [24, 9, 19], ⟨346, true, (362727/1000000)⟩⟩, ⟨.polynomial 58, [69, 32, 22], ⟨359, true, (48407/125000)⟩⟩, ⟨.polynomial 59, [63, 23, 61], ⟨589, true, (89429/250000)⟩⟩, ⟨.polynomial 2, [94, 6, 91, 90, 57], ⟨25, true, (123127/500000)⟩⟩, ⟨.polynomial 3, [91, 84, 9, 87, 53], ⟨36, true, (19697/125000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (19697/125000)⟩, ⟨25, true, (123127/500000)⟩, ⟨589, true, (89429/250000)⟩, ⟨359, true, (48407/125000)⟩, ⟨346, true, (362727/1000000)⟩, ⟨235, true, (178197/500000)⟩, ⟨79, true, (352169/1000000)⟩, ⟨17, true, (302189/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [32, 30, 84, 12, 47], ⟨234, true, (155423/1000000)⟩⟩, ⟨.polynomial 68, [92, 37, 11, 22, 38], ⟨389, true, (19623/200000)⟩⟩, ⟨.polynomial 4, [34, 77, 86, 78, 55], ⟨138, true, (67031/500000)⟩⟩, ⟨.polynomial 5, [36, 85, 92, 15, 66], ⟨147, true, (1693/10000)⟩⟩, ⟨.polynomial 7, [16, 76, 84, 80, 55], ⟨146, true, (187189/1000000)⟩⟩, ⟨.polynomial 9, [37, 72, 84, 79, 53], ⟨139, true, (11973/50000)⟩⟩, ⟨.polynomial 10, [18, 73, 85, 77, 54], ⟨149, true, (1577/12500)⟩⟩, ⟨.polynomial 14, [39, 95, 79, 8, 87, 99, 63], ⟨236, true, (43531/250000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (43531/250000)⟩, ⟨149, true, (1577/12500)⟩, ⟨139, true, (11973/50000)⟩, ⟨146, true, (187189/1000000)⟩, ⟨147, true, (1693/10000)⟩, ⟨138, true, (67031/500000)⟩, ⟨389, true, (19623/200000)⟩, ⟨234, true, (155423/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [29, 16, 72, 100, 6, 43, 63], ⟨379, true, (123621/1000000)⟩⟩, ⟨.polynomial 18, [92, 96, 80, 104, 21, 97, 57], ⟨46, true, (16001/125000)⟩⟩, ⟨.polynomial 19, [93, 17, 81, 27, 41, 99, 60], ⟨57, true, (170109/1000000)⟩⟩, ⟨.polynomial 73, [85, 96, 83, 19, 39, 97, 70], ⟨156, true, (9569/62500)⟩⟩, ⟨.polynomial 69, [102, 90, 80, 107, 20, 37, 69], ⟨256, true, (38739/200000)⟩⟩, ⟨.polynomial 70, [102, 16, 19, 90, 22, 86, 74], ⟨479, true, (13751/100000)⟩⟩, ⟨.polynomial 62, [7, 6, 93, 18, 27, 86, 64], ⟨369, true, (191121/1000000)⟩⟩, ⟨.polynomial 26, [107, 79, 23, 36, 25, 81, 56], ⟨78, true, (186631/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (186631/1000000)⟩, ⟨369, true, (191121/1000000)⟩, ⟨479, true, (13751/100000)⟩, ⟨256, true, (38739/200000)⟩, ⟨156, true, (9569/62500)⟩, ⟨57, true, (170109/1000000)⟩, ⟨46, true, (16001/125000)⟩, ⟨379, true, (123621/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [15, 50, 28, 37, 48, 34, 61], ⟨278, true, (32137/200000)⟩⟩, ⟨.polynomial 28, [29, 81, 10, 0, 96, 35, 66], ⟨178, true, (36717/250000)⟩⟩, ⟨.polynomial 33, [18, 103, 3], ⟨39, true, (441697/1000000)⟩⟩, ⟨.polynomial 34, [9, 106, 14], ⟨14, true, (408197/1000000)⟩⟩, ⟨.polynomial 36, [109, 4, 38], ⟨48, true, (81997/200000)⟩⟩, ⟨.polynomial 37, [109, 108, 9], ⟨15, true, (10597/31250)⟩⟩, ⟨.polynomial 39, [14, 102, 94], ⟨123, true, (90031/250000)⟩⟩, ⟨.polynomial 64, [10, 103, 11], ⟨125, true, (439799/1000000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (439799/1000000)⟩, ⟨123, true, (90031/250000)⟩, ⟨15, true, (10597/31250)⟩, ⟨48, true, (81997/200000)⟩, ⟨14, true, (408197/1000000)⟩, ⟨39, true, (441697/1000000)⟩, ⟨178, true, (36717/250000)⟩, ⟨278, true, (32137/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [53, 15, 10], ⟨349, true, (17753/50000)⟩⟩, ⟨.polynomial 43, [98, 16, 51], ⟨359, true, (388337/1000000)⟩⟩, ⟨.polynomial 44, [22, 44, 8], ⟨148, true, (223261/500000)⟩⟩, ⟨.polynomial 46, [6, 90], ⟨248, true, (161931/1000000)⟩⟩, ⟨.polynomial 72, [46, 72], ⟨347, true, (23723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [92, 111, 118, 46, 9, 41], ⟨147, true, (169323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [93, 112, 119, 47, 8, 6, 101], ⟨157, true, (208911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 109, 116, 126, 123, 36, 5], ⟨356, true, (412867/1000000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (412867/1000000)⟩, ⟨157, true, (208911/1000000)⟩, ⟨147, true, (169323/1000000)⟩, ⟨347, true, (23723/250000)⟩, ⟨248, true, (161931/1000000)⟩, ⟨148, true, (223261/500000)⟩, ⟨359, true, (388337/1000000)⟩, ⟨349, true, (17753/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [92, 104, 119, 32, 40, 6, 99], ⟨569, true, (1389/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 105, 120, 33, 39, 24, 55], ⟨679, true, (19927/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [92, 52, 18, 123, 42, 102, 36], ⟨579, true, (43263/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [91, 23, 122, 123, 46, 118, 47], ⟨246, true, (72283/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [92, 24, 123, 124, 125, 106, 6], ⟨467, true, (103969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [91, 4, 122, 125, 129, 18], ⟨36, true, (157833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [90, 111, 119, 53, 133, 0, 126], ⟨67, true, (12667/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [91, 112, 120, 54, 118, 33, 106], ⟨179, true, (135751/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (135751/1000000)⟩, ⟨67, true, (12667/125000)⟩, ⟨36, true, (157833/1000000)⟩, ⟨467, true, (103969/1000000)⟩, ⟨246, true, (72283/200000)⟩, ⟨579, true, (43263/250000)⟩, ⟨679, true, (19927/125000)⟩, ⟨569, true, (1389/8000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨179, true, (135751/1000000)⟩, ⟨67, true, (12667/125000)⟩, ⟨36, true, (157833/1000000)⟩, ⟨467, true, (103969/1000000)⟩, ⟨246, true, (72283/200000)⟩, ⟨579, true, (43263/250000)⟩, ⟨679, true, (19927/125000)⟩, ⟨569, true, (1389/8000)⟩, ⟨356, true, (412867/1000000)⟩, ⟨157, true, (208911/1000000)⟩, ⟨147, true, (169323/1000000)⟩, ⟨347, true, (23723/250000)⟩, ⟨248, true, (161931/1000000)⟩, ⟨148, true, (223261/500000)⟩, ⟨349, true, (17753/50000)⟩, ⟨125, true, (439799/1000000)⟩, ⟨123, true, (90031/250000)⟩, ⟨14, true, (408197/1000000)⟩, ⟨178, true, (36717/250000)⟩, ⟨369, true, (191121/1000000)⟩, ⟨479, true, (13751/100000)⟩, ⟨57, true, (170109/1000000)⟩, ⟨46, true, (16001/125000)⟩, ⟨379, true, (123621/1000000)⟩, ⟨236, true, (43531/250000)⟩, ⟨149, true, (1577/12500)⟩, ⟨139, true, (11973/50000)⟩, ⟨146, true, (187189/1000000)⟩, ⟨138, true, (67031/500000)⟩, ⟨235, true, (178197/500000)⟩, ⟨24, true, (360221/1000000)⟩, ⟨124, true, (718709/1000000)⟩, ⟨249, true, (92149/200000)⟩, ⟨137, true, (42903/200000)⟩, ⟨127, true, (362719/1000000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 25, 26, 29, 30, 31, 32, 33, 34, 35, 37, 45, 51, 52, 53, 56, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 70, 78, 24, 32, 14, 25], ⟨469, true, (8383/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 28, 79, 5, 83, 74, 29], ⟨368, true, (27521/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 12, 36, 82, 84, 75, 30], ⟨378, true, (24349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 23, 26, 14, 19, 34, 80], ⟨127, true, (363687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 24, 27, 15, 74, 31, 67], ⟨167, true, (108051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 14, 38, 76, 78, 72, 18], ⟨478, true, (65301/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [44, 68, 26, 0, 36, 98, 97], ⟨27, true, (34903/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [45, 69, 27, 1, 81, 35, 33], ⟨137, true, (107383/500000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (107383/500000)⟩, ⟨27, true, (34903/200000)⟩, ⟨478, true, (65301/500000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨127, true, (363687/1000000)⟩, ⟨378, true, (24349/250000)⟩, ⟨368, true, (27521/250000)⟩, ⟨469, true, (8383/40000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 26, 72, 17, 37, 24, 90], ⟨237, true, (171459/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 71, 14, 73, 17, 7, 28], ⟨367, true, (165657/1000000)⟩⟩, ⟨.polynomial 49, [41, 54], ⟨249, true, (461121/1000000)⟩⟩, ⟨.polynomial 50, [14, 6], ⟨124, true, (71887/100000)⟩⟩, ⟨.polynomial 51, [5, 99, 92], ⟨24, true, (72103/200000)⟩⟩, ⟨.polynomial 52, [15, 96, 32], ⟨39, true, (220977/500000)⟩⟩, ⟨.polynomial 66, [36, 97, 13], ⟨49, true, (430583/1000000)⟩⟩, ⟨.polynomial 53, [101, 98, 22], ⟨59, true, (2877/8000)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (2877/8000)⟩, ⟨49, true, (430583/1000000)⟩, ⟨39, true, (220977/500000)⟩, ⟨24, true, (72103/200000)⟩, ⟨124, true, (71887/100000)⟩, ⟨249, true, (461121/1000000)⟩, ⟨367, true, (165657/1000000)⟩, ⟨237, true, (171459/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [101, 17, 11], ⟨17, true, (302387/1000000)⟩⟩, ⟨.polynomial 55, [18, 100, 23], ⟨79, true, (44219/125000)⟩⟩, ⟨.polynomial 56, [9, 97, 89], ⟨235, true, (357459/1000000)⟩⟩, ⟨.polynomial 57, [30, 9, 22], ⟨346, true, (182259/500000)⟩⟩, ⟨.polynomial 58, [91, 43, 25], ⟨359, true, (389673/1000000)⟩⟩, ⟨.polynomial 59, [85, 26, 83], ⟨589, true, (89763/250000)⟩⟩, ⟨.polynomial 2, [116, 6, 113, 112, 79], ⟨25, true, (246367/1000000)⟩⟩, ⟨.polynomial 3, [113, 106, 9, 109, 75], ⟨36, true, (9867/62500)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (9867/62500)⟩, ⟨25, true, (246367/1000000)⟩, ⟨589, true, (89763/250000)⟩, ⟨359, true, (389673/1000000)⟩, ⟨346, true, (182259/500000)⟩, ⟨235, true, (357459/1000000)⟩, ⟨79, true, (44219/125000)⟩, ⟨17, true, (302387/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [40, 36, 106, 12, 69], ⟨234, true, (78001/500000)⟩⟩, ⟨.polynomial 68, [114, 48, 11, 22, 60], ⟨389, true, (49333/500000)⟩⟩, ⟨.polynomial 4, [42, 99, 108, 100, 77], ⟨138, true, (67053/500000)⟩⟩, ⟨.polynomial 5, [44, 107, 114, 15, 88], ⟨147, true, (169347/1000000)⟩⟩, ⟨.polynomial 7, [16, 98, 106, 102, 77], ⟨146, true, (187213/1000000)⟩⟩, ⟨.polynomial 9, [45, 94, 106, 101, 75], ⟨139, true, (119747/500000)⟩⟩, ⟨.polynomial 10, [18, 95, 107, 99, 76], ⟨149, true, (63089/500000)⟩⟩, ⟨.polynomial 14, [47, 117, 101, 8, 109, 121, 85], ⟨236, true, (174183/1000000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (174183/1000000)⟩, ⟨149, true, (63089/500000)⟩, ⟨139, true, (119747/500000)⟩, ⟨146, true, (187213/1000000)⟩, ⟨147, true, (169347/1000000)⟩, ⟨138, true, (67053/500000)⟩, ⟨389, true, (49333/500000)⟩, ⟨234, true, (78001/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 17, [29, 16, 94, 122, 6, 53, 85], ⟨379, true, (124067/1000000)⟩⟩, ⟨.polynomial 18, [114, 118, 102, 126, 21, 119, 79], ⟨46, true, (64013/500000)⟩⟩, ⟨.polynomial 19, [115, 17, 103, 27, 49, 121, 82], ⟨57, true, (170597/1000000)⟩⟩, ⟨.polynomial 73, [107, 118, 105, 19, 43, 119, 92], ⟨156, true, (96/625)⟩⟩, ⟨.polynomial 69, [124, 112, 102, 129, 20, 40, 91], ⟨256, true, (194413/1000000)⟩⟩, ⟨.polynomial 70, [124, 16, 19, 112, 22, 108, 96], ⟨479, true, (138089/1000000)⟩⟩, ⟨.polynomial 62, [7, 6, 115, 18, 27, 108, 86], ⟨369, true, (47937/250000)⟩⟩, ⟨.polynomial 26, [129, 101, 23, 36, 25, 103, 78], ⟨78, true, (187041/1000000)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (187041/1000000)⟩, ⟨369, true, (47937/250000)⟩, ⟨479, true, (138089/1000000)⟩, ⟨256, true, (194413/1000000)⟩, ⟨156, true, (96/625)⟩, ⟨57, true, (170597/1000000)⟩, ⟨46, true, (64013/500000)⟩, ⟨379, true, (124067/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨78, true, (187041/1000000)⟩, ⟨369, true, (47937/250000)⟩, ⟨479, true, (138089/1000000)⟩, ⟨256, true, (194413/1000000)⟩, ⟨156, true, (96/625)⟩, ⟨57, true, (170597/1000000)⟩, ⟨46, true, (64013/500000)⟩, ⟨379, true, (124067/1000000)⟩, ⟨236, true, (174183/1000000)⟩, ⟨149, true, (63089/500000)⟩, ⟨139, true, (119747/500000)⟩, ⟨146, true, (187213/1000000)⟩, ⟨147, true, (169347/1000000)⟩, ⟨138, true, (67053/500000)⟩, ⟨234, true, (78001/500000)⟩, ⟨36, true, (9867/62500)⟩, ⟨589, true, (89763/250000)⟩, ⟨235, true, (357459/1000000)⟩, ⟨79, true, (44219/125000)⟩, ⟨59, true, (2877/8000)⟩, ⟨24, true, (72103/200000)⟩, ⟨124, true, (71887/100000)⟩, ⟨249, true, (461121/1000000)⟩, ⟨237, true, (171459/1000000)⟩, ⟨137, true, (107383/500000)⟩, ⟨27, true, (34903/200000)⟩, ⟨478, true, (65301/500000)⟩, ⟨127, true, (363687/1000000)⟩, ⟨378, true, (24349/250000)⟩, ⟨179, true, (135751/1000000)⟩, ⟨579, true, (43263/250000)⟩, ⟨347, true, (23723/250000)⟩, ⟨123, true, (90031/250000)⟩, ⟨178, true, (36717/250000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 24, 27, 28, 29, 31, 32, 33, 34, 36, 37, 40, 45, 51, 56, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [14, 33, 21, 28, 32, 26, 42], ⟨278, true, (161123/1000000)⟩⟩, ⟨.polynomial 28, [22, 62, 10, 0, 77, 27, 47], ⟨178, true, (147037/1000000)⟩⟩, ⟨.polynomial 33, [17, 84, 3], ⟨39, true, (22131/50000)⟩⟩, ⟨.polynomial 34, [9, 87, 14], ⟨14, true, (408239/1000000)⟩⟩, ⟨.polynomial 36, [90, 4, 30], ⟨48, true, (410643/1000000)⟩⟩, ⟨.polynomial 37, [90, 89, 9], ⟨15, true, (849/2500)⟩⟩, ⟨.polynomial 39, [14, 83, 75], ⟨123, true, (360183/1000000)⟩⟩, ⟨.polynomial 64, [10, 84, 11], ⟨125, true, (441013/1000000)⟩⟩]
def state37 : List Endpoint := [⟨125, true, (441013/1000000)⟩, ⟨123, true, (360183/1000000)⟩, ⟨15, true, (849/2500)⟩, ⟨48, true, (410643/1000000)⟩, ⟨14, true, (408239/1000000)⟩, ⟨39, true, (22131/50000)⟩, ⟨178, true, (147037/1000000)⟩, ⟨278, true, (161123/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [39, 15, 10], ⟨349, true, (44631/125000)⟩⟩, ⟨.polynomial 43, [79, 16, 39], ⟨359, true, (390119/1000000)⟩⟩, ⟨.polynomial 44, [22, 36, 8], ⟨148, true, (223493/500000)⟩⟩, ⟨.polynomial 46, [6, 71], ⟨248, true, (162191/1000000)⟩⟩, ⟨.polynomial 72, [38, 53], ⟨347, true, (95073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 92, 99, 38, 9, 34], ⟨147, true, (84677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 93, 100, 39, 8, 6, 82], ⟨157, true, (13073/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 90, 97, 107, 104, 32, 5], ⟨356, true, (206931/500000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (206931/500000)⟩, ⟨157, true, (13073/62500)⟩, ⟨147, true, (84677/500000)⟩, ⟨347, true, (95073/1000000)⟩, ⟨248, true, (162191/1000000)⟩, ⟨148, true, (223493/500000)⟩, ⟨359, true, (390119/1000000)⟩, ⟨349, true, (44631/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [73, 85, 100, 31, 35, 6, 80], ⟨569, true, (21753/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 86, 101, 32, 35, 24, 46], ⟨679, true, (159929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [73, 44, 18, 104, 37, 83, 34], ⟨579, true, (34697/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 23, 103, 104, 39, 99, 40], ⟨246, true, (36157/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [73, 24, 104, 105, 106, 87, 6], ⟨467, true, (51987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [72, 4, 103, 106, 110, 18], ⟨36, true, (157973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [71, 92, 100, 45, 114, 0, 107], ⟨67, true, (50677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [72, 93, 101, 46, 99, 33, 87], ⟨179, true, (27151/200000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (27151/200000)⟩, ⟨67, true, (50677/500000)⟩, ⟨36, true, (157973/1000000)⟩, ⟨467, true, (51987/500000)⟩, ⟨246, true, (36157/100000)⟩, ⟨579, true, (34697/200000)⟩, ⟨679, true, (159929/1000000)⟩, ⟨569, true, (21753/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 93, 101, 32, 46, 15, 33], ⟨469, true, (209937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 36, 102, 5, 106, 97, 38], ⟨368, true, (11011/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 12, 53, 105, 107, 98, 39], ⟨378, true, (487/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 29, 34, 14, 20, 48, 103], ⟨127, true, (364037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 30, 35, 15, 97, 39, 90], ⟨167, true, (108109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 14, 53, 99, 101, 95, 18], ⟨478, true, (32663/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [67, 91, 32, 0, 50, 121, 120], ⟨27, true, (174571/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [68, 92, 33, 1, 104, 44, 41], ⟨137, true, (21481/100000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (21481/100000)⟩, ⟨27, true, (174571/1000000)⟩, ⟨478, true, (32663/250000)⟩, ⟨167, true, (108109/1000000)⟩, ⟨127, true, (364037/1000000)⟩, ⟨378, true, (487/5000)⟩, ⟨368, true, (11011/100000)⟩, ⟨469, true, (209937/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨137, true, (21481/100000)⟩, ⟨27, true, (174571/1000000)⟩, ⟨478, true, (32663/250000)⟩, ⟨167, true, (108109/1000000)⟩, ⟨127, true, (364037/1000000)⟩, ⟨378, true, (487/5000)⟩, ⟨368, true, (11011/100000)⟩, ⟨469, true, (209937/1000000)⟩, ⟨179, true, (27151/200000)⟩, ⟨67, true, (50677/500000)⟩, ⟨36, true, (157973/1000000)⟩, ⟨467, true, (51987/500000)⟩, ⟨246, true, (36157/100000)⟩, ⟨579, true, (34697/200000)⟩, ⟨679, true, (159929/1000000)⟩, ⟨569, true, (21753/125000)⟩, ⟨356, true, (206931/500000)⟩, ⟨157, true, (13073/62500)⟩, ⟨347, true, (95073/1000000)⟩, ⟨248, true, (162191/1000000)⟩, ⟨125, true, (441013/1000000)⟩, ⟨123, true, (360183/1000000)⟩, ⟨14, true, (408239/1000000)⟩, ⟨178, true, (147037/1000000)⟩, ⟨369, true, (47937/250000)⟩, ⟨57, true, (170597/1000000)⟩, ⟨46, true, (64013/500000)⟩, ⟨379, true, (124067/1000000)⟩, ⟨235, true, (357459/1000000)⟩, ⟨124, true, (71887/100000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 28, 30, 33, 37, 38, 39, 49, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [32, 23, 59, 17, 28, 21, 77], ⟨237, true, (85857/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 58, 14, 60, 17, 7, 25], ⟨367, true, (16591/100000)⟩⟩, ⟨.polynomial 49, [31, 41], ⟨249, true, (57653/125000)⟩⟩, ⟨.polynomial 50, [14, 6], ⟨124, true, (718933/1000000)⟩⟩, ⟨.polynomial 51, [5, 86, 79], ⟨24, true, (360571/1000000)⟩⟩, ⟨.polynomial 52, [15, 83, 29], ⟨39, true, (442721/1000000)⟩⟩, ⟨.polynomial 66, [32, 84, 13], ⟨49, true, (430963/1000000)⟩⟩, ⟨.polynomial 53, [88, 85, 22], ⟨59, true, (45003/125000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (45003/125000)⟩, ⟨49, true, (430963/1000000)⟩, ⟨39, true, (442721/1000000)⟩, ⟨24, true, (360571/1000000)⟩, ⟨124, true, (718933/1000000)⟩, ⟨249, true, (57653/125000)⟩, ⟨367, true, (16591/100000)⟩, ⟨237, true, (85857/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [88, 17, 11], ⟨17, true, (302463/1000000)⟩⟩, ⟨.polynomial 55, [18, 87, 23], ⟨79, true, (354283/1000000)⟩⟩, ⟨.polynomial 56, [9, 84, 76], ⟨235, true, (178857/500000)⟩⟩, ⟨.polynomial 57, [29, 9, 22], ⟨346, true, (364957/1000000)⟩⟩, ⟨.polynomial 58, [78, 39, 25], ⟨359, true, (48819/125000)⟩⟩, ⟨.polynomial 59, [72, 26, 70], ⟨589, true, (71897/200000)⟩⟩, ⟨.polynomial 2, [103, 6, 100, 99, 66], ⟨25, true, (61603/250000)⟩⟩, ⟨.polynomial 3, [100, 93, 9, 96, 62], ⟨36, true, (39497/250000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (39497/250000)⟩, ⟨25, true, (61603/250000)⟩, ⟨589, true, (71897/200000)⟩, ⟨359, true, (48819/125000)⟩, ⟨346, true, (364957/1000000)⟩, ⟨235, true, (178857/500000)⟩, ⟨79, true, (354283/1000000)⟩, ⟨17, true, (302463/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [37, 35, 93, 12, 56], ⟨234, true, (78069/500000)⟩⟩, ⟨.polynomial 68, [101, 44, 11, 22, 47], ⟨389, true, (98879/1000000)⟩⟩, ⟨.polynomial 4, [39, 86, 95, 87, 64], ⟨138, true, (26823/200000)⟩⟩, ⟨.polynomial 5, [41, 94, 101, 15, 75], ⟨147, true, (169363/1000000)⟩⟩, ⟨.polynomial 7, [16, 85, 93, 89, 64], ⟨146, true, (93611/500000)⟩⟩, ⟨.polynomial 9, [42, 81, 93, 88, 62], ⟨139, true, (239501/1000000)⟩⟩, ⟨.polynomial 10, [18, 82, 94, 86, 63], ⟨149, true, (25237/200000)⟩⟩, ⟨.polynomial 14, [44, 104, 88, 8, 96, 108, 72], ⟨236, true, (87099/500000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (87099/500000)⟩, ⟨149, true, (25237/200000)⟩, ⟨139, true, (239501/1000000)⟩, ⟨146, true, (93611/500000)⟩, ⟨147, true, (169363/1000000)⟩, ⟨138, true, (26823/200000)⟩, ⟨389, true, (98879/1000000)⟩, ⟨234, true, (78069/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 17, [29, 16, 81, 109, 6, 49, 72], ⟨379, true, (124211/1000000)⟩⟩, ⟨.polynomial 18, [101, 105, 89, 113, 21, 106, 66], ⟨46, true, (128033/1000000)⟩⟩, ⟨.polynomial 19, [102, 17, 90, 27, 46, 108, 69], ⟨57, true, (4269/25000)⟩⟩, ⟨.polynomial 73, [94, 105, 92, 19, 43, 106, 79], ⟨156, true, (76879/500000)⟩⟩, ⟨.polynomial 69, [111, 99, 89, 116, 20, 40, 78], ⟨256, true, (97331/500000)⟩⟩, ⟨.polynomial 70, [111, 16, 19, 99, 22, 95, 83], ⟨479, true, (138299/1000000)⟩⟩, ⟨.polynomial 62, [7, 6, 102, 18, 27, 95, 73], ⟨369, true, (5997/31250)⟩⟩, ⟨.polynomial 26, [116, 88, 23, 36, 25, 90, 65], ⟨78, true, (187199/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (187199/1000000)⟩, ⟨369, true, (5997/31250)⟩, ⟨479, true, (138299/1000000)⟩, ⟨256, true, (97331/500000)⟩, ⟨156, true, (76879/500000)⟩, ⟨57, true, (4269/25000)⟩, ⟨46, true, (128033/1000000)⟩, ⟨379, true, (124211/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [15, 55, 28, 37, 53, 34, 70], ⟨278, true, (2519/15625)⟩⟩, ⟨.polynomial 28, [29, 90, 10, 0, 105, 35, 75], ⟨178, true, (36769/250000)⟩⟩, ⟨.polynomial 33, [18, 112, 3], ⟨39, true, (110723/250000)⟩⟩, ⟨.polynomial 34, [9, 115, 14], ⟨14, true, (81651/200000)⟩⟩, ⟨.polynomial 36, [118, 4, 38], ⟨48, true, (410851/1000000)⟩⟩, ⟨.polynomial 37, [118, 117, 9], ⟨15, true, (169879/500000)⟩⟩, ⟨.polynomial 39, [14, 111, 103], ⟨123, true, (180099/500000)⟩⟩, ⟨.polynomial 64, [10, 112, 11], ⟨125, true, (22071/50000)⟩⟩]
def state45 : List Endpoint := [⟨125, true, (22071/50000)⟩, ⟨123, true, (180099/500000)⟩, ⟨15, true, (169879/500000)⟩, ⟨48, true, (410851/1000000)⟩, ⟨14, true, (81651/200000)⟩, ⟨39, true, (110723/250000)⟩, ⟨178, true, (36769/250000)⟩, ⟨278, true, (2519/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨125, true, (22071/50000)⟩, ⟨123, true, (180099/500000)⟩, ⟨15, true, (169879/500000)⟩, ⟨48, true, (410851/1000000)⟩, ⟨14, true, (81651/200000)⟩, ⟨39, true, (110723/250000)⟩, ⟨178, true, (36769/250000)⟩, ⟨78, true, (187199/1000000)⟩, ⟨369, true, (5997/31250)⟩, ⟨479, true, (138299/1000000)⟩, ⟨156, true, (76879/500000)⟩, ⟨57, true, (4269/25000)⟩, ⟨46, true, (128033/1000000)⟩, ⟨379, true, (124211/1000000)⟩, ⟨236, true, (87099/500000)⟩, ⟨149, true, (25237/200000)⟩, ⟨139, true, (239501/1000000)⟩, ⟨146, true, (93611/500000)⟩, ⟨147, true, (169363/1000000)⟩, ⟨138, true, (26823/200000)⟩, ⟨36, true, (39497/250000)⟩, ⟨589, true, (71897/200000)⟩, ⟨235, true, (178857/500000)⟩, ⟨79, true, (354283/1000000)⟩, ⟨59, true, (45003/125000)⟩, ⟨24, true, (360571/1000000)⟩, ⟨124, true, (718933/1000000)⟩, ⟨249, true, (57653/125000)⟩, ⟨237, true, (85857/500000)⟩, ⟨137, true, (21481/100000)⟩, ⟨27, true, (174571/1000000)⟩, ⟨478, true, (32663/250000)⟩, ⟨127, true, (364037/1000000)⟩, ⟨179, true, (27151/200000)⟩, ⟨579, true, (34697/200000)⟩, ⟨347, true, (95073/1000000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 30, 32, 35, 36, 37, 39, 40, 41, 42, 44, 48, 53, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [35, 13, 9], ⟨349, true, (357583/1000000)⟩⟩, ⟨.polynomial 43, [73, 14, 35], ⟨359, true, (48837/125000)⟩⟩, ⟨.polynomial 44, [20, 33, 8], ⟨148, true, (447091/1000000)⟩⟩, ⟨.polynomial 46, [6, 65], ⟨248, true, (162273/1000000)⟩⟩, ⟨.polynomial 72, [35, 47], ⟨347, true, (95109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [67, 86, 93, 35, 9, 31], ⟨147, true, (33873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [68, 87, 94, 36, 8, 6, 76], ⟨157, true, (209253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 84, 91, 101, 98, 29, 5], ⟨356, true, (41413/100000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (41413/100000)⟩, ⟨157, true, (209253/1000000)⟩, ⟨147, true, (33873/200000)⟩, ⟨347, true, (95109/1000000)⟩, ⟨248, true, (162273/1000000)⟩, ⟨148, true, (447091/1000000)⟩, ⟨359, true, (48837/125000)⟩, ⟨349, true, (357583/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [67, 79, 94, 28, 32, 6, 74], ⟨569, true, (43541/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 80, 95, 29, 32, 22, 42], ⟨679, true, (5003/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [67, 41, 17, 98, 34, 77, 31], ⟨579, true, (43407/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [66, 21, 97, 98, 36, 93, 37], ⟨246, true, (90403/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 22, 98, 99, 100, 81, 6], ⟨467, true, (4159/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 4, 97, 100, 104, 18], ⟨36, true, (79007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [65, 86, 94, 42, 108, 0, 101], ⟨67, true, (1267/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 87, 95, 43, 93, 31, 81], ⟨179, true, (33939/250000)⟩⟩]
def state47 : List Endpoint := [⟨179, true, (33939/250000)⟩, ⟨67, true, (1267/12500)⟩, ⟨36, true, (79007/500000)⟩, ⟨467, true, (4159/40000)⟩, ⟨246, true, (90403/250000)⟩, ⟨579, true, (43407/250000)⟩, ⟨679, true, (5003/31250)⟩, ⟨569, true, (43541/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 87, 95, 30, 43, 15, 31], ⟨469, true, (210037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 34, 96, 5, 100, 91, 36], ⟨368, true, (22023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 12, 50, 99, 101, 92, 37], ⟨378, true, (97401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 28, 32, 14, 20, 45, 97], ⟨127, true, (182077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 29, 33, 15, 91, 37, 84], ⟨167, true, (3379/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 14, 50, 93, 95, 89, 18], ⟨478, true, (130663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [61, 85, 31, 0, 47, 115, 114], ⟨27, true, (87291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [62, 86, 32, 1, 98, 42, 39], ⟨137, true, (214819/1000000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (214819/1000000)⟩, ⟨27, true, (87291/500000)⟩, ⟨478, true, (130663/1000000)⟩, ⟨167, true, (3379/31250)⟩, ⟨127, true, (182077/500000)⟩, ⟨378, true, (97401/1000000)⟩, ⟨368, true, (22023/200000)⟩, ⟨469, true, (210037/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 30, 89, 17, 46, 25, 107], ⟨237, true, (6871/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 88, 14, 90, 17, 7, 33], ⟨367, true, (6639/40000)⟩⟩, ⟨.polynomial 49, [52, 71], ⟨249, true, (28829/62500)⟩⟩, ⟨.polynomial 50, [14, 6], ⟨124, true, (718953/1000000)⟩⟩, ⟨.polynomial 51, [5, 116, 109], ⟨24, true, (180291/500000)⟩⟩, ⟨.polynomial 52, [15, 113, 37], ⟨39, true, (221459/500000)⟩⟩, ⟨.polynomial 66, [42, 114, 13], ⟨49, true, (43107/100000)⟩⟩, ⟨.polynomial 53, [118, 115, 22], ⟨59, true, (90041/250000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (90041/250000)⟩, ⟨49, true, (43107/100000)⟩, ⟨39, true, (221459/500000)⟩, ⟨24, true, (180291/500000)⟩, ⟨124, true, (718953/1000000)⟩, ⟨249, true, (28829/62500)⟩, ⟨367, true, (6639/40000)⟩, ⟨237, true, (6871/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨59, true, (90041/250000)⟩, ⟨49, true, (43107/100000)⟩, ⟨39, true, (221459/500000)⟩, ⟨24, true, (180291/500000)⟩, ⟨124, true, (718953/1000000)⟩, ⟨249, true, (28829/62500)⟩, ⟨367, true, (6639/40000)⟩, ⟨237, true, (6871/40000)⟩, ⟨137, true, (214819/1000000)⟩, ⟨27, true, (87291/500000)⟩, ⟨478, true, (130663/1000000)⟩, ⟨167, true, (3379/31250)⟩, ⟨127, true, (182077/500000)⟩, ⟨378, true, (97401/1000000)⟩, ⟨179, true, (33939/250000)⟩, ⟨67, true, (1267/12500)⟩, ⟨467, true, (4159/40000)⟩, ⟨246, true, (90403/250000)⟩, ⟨579, true, (43407/250000)⟩, ⟨679, true, (5003/31250)⟩, ⟨356, true, (41413/100000)⟩, ⟨347, true, (95109/1000000)⟩, ⟨248, true, (162273/1000000)⟩, ⟨125, true, (22071/50000)⟩, ⟨123, true, (180099/500000)⟩, ⟨14, true, (81651/200000)⟩, ⟨178, true, (36769/250000)⟩, ⟨57, true, (4269/25000)⟩, ⟨379, true, (124211/1000000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨234, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 27, 28, 32, 33, 36, 38, 43, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [79, 15, 11], ⟨17, true, (37811/125000)⟩⟩, ⟨.polynomial 55, [16, 78, 20], ⟨79, true, (44307/125000)⟩⟩, ⟨.polynomial 56, [9, 75, 67], ⟨235, true, (14311/40000)⟩⟩, ⟨.polynomial 57, [24, 9, 19], ⟨346, true, (365059/1000000)⟩⟩, ⟨.polynomial 58, [69, 32, 22], ⟨359, true, (390839/1000000)⟩⟩, ⟨.polynomial 59, [63, 23, 61], ⟨589, true, (89907/250000)⟩⟩, ⟨.polynomial 2, [94, 6, 91, 90, 57], ⟨25, true, (61607/250000)⟩⟩, ⟨.polynomial 3, [91, 84, 9, 87, 53], ⟨36, true, (158017/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (158017/1000000)⟩, ⟨25, true, (61607/250000)⟩, ⟨589, true, (89907/250000)⟩, ⟨359, true, (390839/1000000)⟩, ⟨346, true, (365059/1000000)⟩, ⟨235, true, (14311/40000)⟩, ⟨79, true, (44307/125000)⟩, ⟨17, true, (37811/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [32, 30, 84, 12, 47], ⟨234, true, (7809/50000)⟩⟩, ⟨.polynomial 68, [92, 37, 11, 22, 38], ⟨389, true, (98939/1000000)⟩⟩, ⟨.polynomial 4, [34, 77, 86, 78, 55], ⟨138, true, (134117/1000000)⟩⟩, ⟨.polynomial 5, [36, 85, 92, 15, 66], ⟨147, true, (21171/125000)⟩⟩, ⟨.polynomial 7, [16, 76, 84, 80, 55], ⟨146, true, (7489/40000)⟩⟩, ⟨.polynomial 10, [17, 72, 84, 76, 53], ⟨149, true, (126187/1000000)⟩⟩, ⟨.polynomial 14, [38, 94, 78, 7, 86, 98, 62], ⟨236, true, (87101/500000)⟩⟩, ⟨.polynomial 17, [28, 15, 71, 99, 5, 42, 62], ⟨379, true, (124257/1000000)⟩⟩]
def state51 : List Endpoint := [⟨379, true, (124257/1000000)⟩, ⟨236, true, (87101/500000)⟩, ⟨149, true, (126187/1000000)⟩, ⟨146, true, (7489/40000)⟩, ⟨147, true, (21171/125000)⟩, ⟨138, true, (134117/1000000)⟩, ⟨389, true, (98939/1000000)⟩, ⟨234, true, (7809/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [91, 95, 79, 103, 20, 96, 56], ⟨46, true, (32009/250000)⟩⟩, ⟨.polynomial 19, [92, 16, 80, 26, 40, 98, 59], ⟨57, true, (170813/1000000)⟩⟩, ⟨.polynomial 73, [84, 95, 82, 18, 38, 96, 69], ⟨156, true, (38451/250000)⟩⟩, ⟨.polynomial 69, [101, 89, 79, 106, 19, 36, 68], ⟨256, true, (24343/125000)⟩⟩, ⟨.polynomial 70, [101, 15, 18, 89, 21, 85, 73], ⟨479, true, (69183/500000)⟩⟩, ⟨.polynomial 62, [7, 6, 92, 17, 26, 85, 63], ⟨369, true, (95971/500000)⟩⟩, ⟨.polynomial 26, [106, 78, 22, 35, 24, 80, 55], ⟨78, true, (46811/250000)⟩⟩, ⟨.polynomial 27, [14, 49, 27, 36, 47, 33, 60], ⟨278, true, (4031/25000)⟩⟩]
def state52 : List Endpoint := [⟨278, true, (4031/25000)⟩, ⟨78, true, (46811/250000)⟩, ⟨369, true, (95971/500000)⟩, ⟨479, true, (69183/500000)⟩, ⟨256, true, (24343/125000)⟩, ⟨156, true, (38451/250000)⟩, ⟨57, true, (170813/1000000)⟩, ⟨46, true, (32009/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [28, 80, 10, 0, 95, 34, 65], ⟨178, true, (73543/500000)⟩⟩, ⟨.polynomial 33, [17, 102, 3], ⟨39, true, (442959/1000000)⟩⟩, ⟨.polynomial 34, [9, 105, 13], ⟨14, true, (408261/1000000)⟩⟩, ⟨.polynomial 36, [108, 4, 37], ⟨48, true, (410907/1000000)⟩⟩, ⟨.polynomial 37, [108, 107, 9], ⟨15, true, (84951/250000)⟩⟩, ⟨.polynomial 39, [14, 101, 93], ⟨123, true, (180101/500000)⟩⟩, ⟨.polynomial 64, [10, 102, 11], ⟨125, true, (110387/250000)⟩⟩, ⟨.polynomial 65, [52, 15, 10], ⟨349, true, (89433/250000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (89433/250000)⟩, ⟨125, true, (110387/250000)⟩, ⟨123, true, (180101/500000)⟩, ⟨15, true, (84951/250000)⟩, ⟨48, true, (410907/1000000)⟩, ⟨14, true, (408261/1000000)⟩, ⟨39, true, (442959/1000000)⟩, ⟨178, true, (73543/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [97, 16, 50], ⟨359, true, (78177/200000)⟩⟩, ⟨.polynomial 44, [21, 43, 8], ⟨148, true, (447117/1000000)⟩⟩, ⟨.polynomial 46, [6, 89], ⟨248, true, (32459/200000)⟩⟩, ⟨.polynomial 72, [45, 71], ⟨347, true, (95117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [91, 110, 117, 45, 9, 40], ⟨147, true, (169369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [92, 111, 118, 46, 8, 6, 100], ⟨157, true, (209279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [92, 108, 115, 125, 122, 35, 5], ⟨356, true, (82841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [91, 103, 118, 31, 39, 6, 98], ⟨569, true, (43553/250000)⟩⟩]
def state54 : List Endpoint := [⟨569, true, (43553/250000)⟩, ⟨356, true, (82841/200000)⟩, ⟨157, true, (209279/1000000)⟩, ⟨147, true, (169369/1000000)⟩, ⟨347, true, (95117/1000000)⟩, ⟨248, true, (32459/200000)⟩, ⟨148, true, (447117/1000000)⟩, ⟨359, true, (78177/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨569, true, (43553/250000)⟩, ⟨356, true, (82841/200000)⟩, ⟨157, true, (209279/1000000)⟩, ⟨147, true, (169369/1000000)⟩, ⟨347, true, (95117/1000000)⟩, ⟨248, true, (32459/200000)⟩, ⟨148, true, (447117/1000000)⟩, ⟨349, true, (89433/250000)⟩, ⟨125, true, (110387/250000)⟩, ⟨123, true, (180101/500000)⟩, ⟨39, true, (442959/1000000)⟩, ⟨178, true, (73543/500000)⟩, ⟨78, true, (46811/250000)⟩, ⟨369, true, (95971/500000)⟩, ⟨479, true, (69183/500000)⟩, ⟨156, true, (38451/250000)⟩, ⟨57, true, (170813/1000000)⟩, ⟨46, true, (32009/250000)⟩, ⟨379, true, (124257/1000000)⟩, ⟨236, true, (87101/500000)⟩, ⟨149, true, (126187/1000000)⟩, ⟨146, true, (7489/40000)⟩, ⟨138, true, (134117/1000000)⟩, ⟨36, true, (158017/1000000)⟩, ⟨589, true, (89907/250000)⟩, ⟨235, true, (14311/40000)⟩, ⟨79, true, (44307/125000)⟩, ⟨59, true, (90041/250000)⟩, ⟨24, true, (180291/500000)⟩, ⟨124, true, (718953/1000000)⟩, ⟨249, true, (28829/62500)⟩, ⟨237, true, (6871/40000)⟩, ⟨137, true, (214819/1000000)⟩, ⟨478, true, (130663/1000000)⟩, ⟨127, true, (182077/500000)⟩, ⟨179, true, (33939/250000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨158, false, (202418125033/250000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨235, false, (180807/250000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 32, 34, 37, 38, 40, 43, 44, 45, 47, 48, 50, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 70, 85, 23, 26, 18, 35], ⟨679, true, (3203/20000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [57, 34, 13, 88, 28, 67, 25], ⟨579, true, (6947/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 17, 87, 88, 30, 83, 31], ⟨246, true, (45203/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [57, 18, 88, 89, 90, 71, 6], ⟨467, true, (12997/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [56, 4, 87, 90, 94, 14], ⟨36, true, (19753/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [56, 76, 84, 36, 98, 0, 91], ⟨67, true, (101361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 76, 84, 25, 36, 13, 26], ⟨469, true, (105033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 28, 85, 4, 89, 80, 29], ⟨368, true, (110117/1000000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (110117/1000000)⟩, ⟨469, true, (105033/500000)⟩, ⟨67, true, (101361/1000000)⟩, ⟨36, true, (19753/125000)⟩, ⟨467, true, (12997/125000)⟩, ⟨246, true, (45203/125000)⟩, ⟨579, true, (6947/40000)⟩, ⟨679, true, (3203/20000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 11, 42, 88, 90, 81, 30], ⟨378, true, (48701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 23, 27, 13, 79, 30, 72], ⟨167, true, (54067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 12, 42, 81, 83, 77, 16], ⟨478, true, (65333/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [50, 73, 25, 0, 39, 103, 102], ⟨27, true, (21823/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 23, 76, 14, 37, 21, 94], ⟨237, true, (17179/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 75, 11, 77, 14, 5, 26], ⟨367, true, (165993/1000000)⟩⟩, ⟨.polynomial 49, [43, 59], ⟨249, true, (461277/1000000)⟩⟩, ⟨.polynomial 50, [11, 5], ⟨124, true, (8987/12500)⟩⟩]
def state56 : List Endpoint := [⟨124, true, (8987/12500)⟩, ⟨249, true, (461277/1000000)⟩, ⟨367, true, (165993/1000000)⟩, ⟨237, true, (17179/100000)⟩, ⟨27, true, (21823/125000)⟩, ⟨478, true, (65333/500000)⟩, ⟨167, true, (54067/500000)⟩, ⟨378, true, (48701/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 51, [4, 103, 96], ⟨24, true, (45073/125000)⟩⟩, ⟨.polynomial 52, [12, 100, 30], ⟨39, true, (221483/500000)⟩⟩, ⟨.polynomial 66, [35, 101, 11], ⟨49, true, (215551/500000)⟩⟩, ⟨.polynomial 53, [105, 102, 19], ⟨59, true, (90053/250000)⟩⟩, ⟨.polynomial 54, [105, 14, 10], ⟨17, true, (60499/200000)⟩⟩, ⟨.polynomial 55, [15, 104, 20], ⟨79, true, (354511/1000000)⟩⟩, ⟨.polynomial 56, [9, 101, 93], ⟨235, true, (35779/100000)⟩⟩, ⟨.polynomial 57, [27, 9, 19], ⟨346, true, (182543/500000)⟩⟩]
def state57 : List Endpoint := [⟨346, true, (182543/500000)⟩, ⟨235, true, (35779/100000)⟩, ⟨79, true, (354511/1000000)⟩, ⟨17, true, (60499/200000)⟩, ⟨59, true, (90053/250000)⟩, ⟨49, true, (215551/500000)⟩, ⟨39, true, (221483/500000)⟩, ⟨24, true, (45073/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨346, true, (182543/500000)⟩, ⟨235, true, (35779/100000)⟩, ⟨79, true, (354511/1000000)⟩, ⟨17, true, (60499/200000)⟩, ⟨59, true, (90053/250000)⟩, ⟨49, true, (215551/500000)⟩, ⟨39, true, (221483/500000)⟩, ⟨24, true, (45073/125000)⟩, ⟨124, true, (8987/12500)⟩, ⟨249, true, (461277/1000000)⟩, ⟨27, true, (21823/125000)⟩, ⟨478, true, (65333/500000)⟩, ⟨378, true, (48701/500000)⟩, ⟨368, true, (110117/1000000)⟩, ⟨67, true, (101361/1000000)⟩, ⟨467, true, (12997/125000)⟩, ⟨246, true, (45203/125000)⟩, ⟨579, true, (6947/40000)⟩, ⟨356, true, (82841/200000)⟩, ⟨347, true, (95117/1000000)⟩, ⟨248, true, (32459/200000)⟩, ⟨125, true, (110387/250000)⟩, ⟨123, true, (180101/500000)⟩, ⟨178, true, (73543/500000)⟩, ⟨57, true, (170813/1000000)⟩, ⟨379, true, (124257/1000000)⟩, ⟨138, true, (134117/1000000)⟩, ⟨179, true, (33939/250000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨489, false, (645014501739/1000000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨348, false, (6957332263/25000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (68223701721/125000000000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6321932579/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 20, 21, 22, 25, 28, 29, 32, 33, 35, 40, 42, 46, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 58, [60, 25, 17], ⟨359, true, (97733/250000)⟩⟩, ⟨.polynomial 59, [55, 18, 53], ⟨589, true, (14387/40000)⟩⟩, ⟨.polynomial 2, [84, 6, 81, 80, 49], ⟨25, true, (123217/500000)⟩⟩, ⟨.polynomial 3, [81, 74, 9, 77, 45], ⟨36, true, (6321/40000)⟩⟩, ⟨.polynomial 60, [26, 24, 74, 12, 41], ⟨234, true, (156191/1000000)⟩⟩, ⟨.polynomial 68, [82, 30, 11, 17, 33], ⟨389, true, (24739/250000)⟩⟩, ⟨.polynomial 7, [14, 65, 73, 69, 47], ⟨146, true, (93613/500000)⟩⟩, ⟨.polynomial 9, [29, 62, 73, 68, 45], ⟨139, true, (239503/1000000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (239503/1000000)⟩, ⟨146, true, (93613/500000)⟩, ⟨389, true, (24739/250000)⟩, ⟨234, true, (156191/1000000)⟩, ⟨36, true, (6321/40000)⟩, ⟨25, true, (123217/500000)⟩, ⟨589, true, (14387/40000)⟩, ⟨359, true, (97733/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 10, [16, 63, 74, 66, 46], ⟨149, true, (31547/250000)⟩⟩, ⟨.polynomial 14, [31, 83, 68, 6, 76, 87, 53], ⟨236, true, (174203/1000000)⟩⟩, ⟨.polynomial 17, [22, 14, 62, 88, 4, 34, 53], ⟨379, true, (7767/62500)⟩⟩, ⟨.polynomial 18, [80, 84, 69, 92, 19, 85, 49], ⟨46, true, (128037/1000000)⟩⟩, ⟨.polynomial 19, [81, 15, 70, 22, 33, 87, 52], ⟨57, true, (170829/1000000)⟩⟩, ⟨.polynomial 73, [74, 84, 72, 17, 31, 85, 60], ⟨156, true, (76909/500000)⟩⟩, ⟨.polynomial 69, [90, 79, 70, 95, 18, 30, 59], ⟨256, true, (194771/1000000)⟩⟩, ⟨.polynomial 70, [90, 14, 17, 79, 20, 75, 64], ⟨479, true, (138387/1000000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (138387/1000000)⟩, ⟨256, true, (194771/1000000)⟩, ⟨156, true, (76909/500000)⟩, ⟨57, true, (170829/1000000)⟩, ⟨46, true, (128037/1000000)⟩, ⟨379, true, (7767/62500)⟩, ⟨236, true, (174203/1000000)⟩, ⟨149, true, (31547/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [7, 6, 82, 16, 25, 75, 56], ⟨369, true, (11997/62500)⟩⟩, ⟨.polynomial 26, [95, 69, 21, 29, 23, 71, 48], ⟨78, true, (93629/500000)⟩⟩, ⟨.polynomial 27, [13, 41, 26, 30, 40, 29, 53], ⟨278, true, (161247/1000000)⟩⟩, ⟨.polynomial 28, [27, 71, 10, 0, 85, 30, 58], ⟨178, true, (147089/1000000)⟩⟩, ⟨.polynomial 33, [16, 91, 3], ⟨39, true, (442977/1000000)⟩⟩, ⟨.polynomial 34, [9, 94, 14], ⟨14, true, (408263/1000000)⟩⟩, ⟨.polynomial 36, [97, 4, 33], ⟨48, true, (102731/250000)⟩⟩, ⟨.polynomial 39, [13, 90, 82], ⟨123, true, (360203/1000000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (360203/1000000)⟩, ⟨48, true, (102731/250000)⟩, ⟨14, true, (408263/1000000)⟩, ⟨39, true, (442977/1000000)⟩, ⟨178, true, (147089/1000000)⟩, ⟨278, true, (161247/1000000)⟩, ⟨78, true, (93629/500000)⟩, ⟨369, true, (11997/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 64, [9, 91, 10], ⟨125, true, (441589/1000000)⟩⟩, ⟨.polynomial 65, [44, 14, 9], ⟨349, true, (22361/62500)⟩⟩, ⟨.polynomial 43, [86, 15, 43], ⟨359, true, (390947/1000000)⟩⟩, ⟨.polynomial 46, [4, 78], ⟨248, true, (81151/500000)⟩⟩, ⟨.polynomial 72, [39, 62], ⟨347, true, (1189/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [80, 97, 104, 39, 7, 37], ⟨147, true, (169371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 95, 101, 111, 108, 31, 3], ⟨356, true, (207113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [79, 90, 104, 27, 35, 4, 86], ⟨569, true, (174227/1000000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (174227/1000000)⟩, ⟨356, true, (207113/500000)⟩, ⟨147, true, (169371/1000000)⟩, ⟨347, true, (1189/12500)⟩, ⟨248, true, (81151/500000)⟩, ⟨359, true, (390947/1000000)⟩, ⟨349, true, (22361/62500)⟩, ⟨125, true, (441589/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 91, 105, 28, 34, 21, 59], ⟨679, true, (160167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [79, 44, 15, 108, 37, 89, 31], ⟨579, true, (17369/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [78, 20, 107, 108, 41, 103, 42], ⟨246, true, (361627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [77, 3, 106, 109, 113, 14], ⟨36, true, (79013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 95, 103, 26, 45, 10, 27], ⟨469, true, (8403/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 21, 26, 8, 96, 30, 90], ⟨167, true, (13517/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [68, 90, 22, 49, 45, 118, 117], ⟨27, true, (34917/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [69, 91, 23, 50, 102, 65, 31], ⟨137, true, (107411/500000)⟩⟩]
def state62 : List Endpoint := [⟨137, true, (107411/500000)⟩, ⟨27, true, (34917/200000)⟩, ⟨167, true, (13517/125000)⟩, ⟨469, true, (8403/40000)⟩, ⟨36, true, (79013/500000)⟩, ⟨246, true, (361627/1000000)⟩, ⟨579, true, (17369/100000)⟩, ⟨679, true, (160167/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨137, true, (107411/500000)⟩, ⟨27, true, (34917/200000)⟩, ⟨167, true, (13517/125000)⟩, ⟨469, true, (8403/40000)⟩, ⟨36, true, (79013/500000)⟩, ⟨246, true, (361627/1000000)⟩, ⟨579, true, (17369/100000)⟩, ⟨679, true, (160167/1000000)⟩, ⟨569, true, (174227/1000000)⟩, ⟨356, true, (207113/500000)⟩, ⟨147, true, (169371/1000000)⟩, ⟨347, true, (1189/12500)⟩, ⟨248, true, (81151/500000)⟩, ⟨125, true, (441589/1000000)⟩, ⟨123, true, (360203/1000000)⟩, ⟨178, true, (147089/1000000)⟩, ⟨369, true, (11997/62500)⟩, ⟨57, true, (170829/1000000)⟩, ⟨46, true, (128037/1000000)⟩, ⟨379, true, (7767/62500)⟩, ⟨149, true, (31547/250000)⟩, ⟨146, true, (93613/500000)⟩, ⟨124, true, (8987/12500)⟩, ⟨478, true, (65333/500000)⟩, ⟨378, true, (48701/500000)⟩, ⟨368, true, (110117/1000000)⟩, ⟨67, true, (101361/1000000)⟩, ⟨467, true, (12997/125000)⟩, ⟨179, true, (33939/250000)⟩, ⟨37, false, (110557/200000)⟩, ⟨589, false, (321155607041/500000000000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨129, false, (115629539163/250000000000)⟩, ⟨128, false, (626844419/781250000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨124, false, (868651/1000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨59, false, (30849509771/50000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨15, false, (323532601647/500000000000)⟩, ⟨49, false, (16076030307/20000000000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨39, false, (102670578793/125000000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (584086313147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47438608921/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 20, 23, 27, 28, 29, 31, 33, 48, 51, 52, 53, 54, 55, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [30, 51, 6, 53, 9, 25, 16], ⟨367, true, (165997/1000000)⟩⟩, ⟨.polynomial 49, [23, 36], ⟨249, true, (230641/500000)⟩⟩, ⟨.polynomial 50, [29, 4], ⟨124, true, (359481/500000)⟩⟩, ⟨.polynomial 52, [7, 72, 19], ⟨39, true, (221489/500000)⟩⟩, ⟨.polynomial 66, [22, 73, 7], ⟨49, true, (53889/125000)⟩⟩, ⟨.polynomial 53, [77, 74, 13], ⟨59, true, (360227/1000000)⟩⟩, ⟨.polynomial 54, [77, 32, 8], ⟨17, true, (302497/1000000)⟩⟩, ⟨.polynomial 55, [33, 76, 14], ⟨79, true, (11079/31250)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (11079/31250)⟩, ⟨17, true, (302497/1000000)⟩, ⟨59, true, (360227/1000000)⟩, ⟨49, true, (53889/125000)⟩, ⟨39, true, (221489/500000)⟩, ⟨124, true, (359481/500000)⟩, ⟨249, true, (230641/500000)⟩, ⟨367, true, (165997/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 57, [19, 7, 35], ⟨346, true, (365093/1000000)⟩⟩, ⟨.polynomial 58, [68, 28, 15], ⟨359, true, (195481/500000)⟩⟩, ⟨.polynomial 74, [20, 33, 25], ⟨148, true, (223563/500000)⟩⟩, ⟨.polynomial 59, [64, 17, 62], ⟨589, true, (35969/100000)⟩⟩, ⟨.polynomial 2, [91, 6, 89, 88, 58], ⟨25, true, (49287/200000)⟩⟩, ⟨.polynomial 3, [89, 82, 9, 85, 54], ⟨36, true, (158027/1000000)⟩⟩, ⟨.polynomial 60, [28, 26, 82, 11, 50], ⟨234, true, (31239/200000)⟩⟩, ⟨.polynomial 68, [90, 34, 11, 39, 44], ⟨389, true, (98961/1000000)⟩⟩]
def state64 : List Endpoint := [⟨389, true, (98961/1000000)⟩, ⟨234, true, (31239/200000)⟩, ⟨36, true, (158027/1000000)⟩, ⟨25, true, (49287/200000)⟩, ⟨589, true, (35969/100000)⟩, ⟨148, true, (223563/500000)⟩, ⟨359, true, (195481/500000)⟩, ⟨346, true, (365093/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 14, [30, 88, 74, 3, 81, 92, 59], ⟨236, true, (43551/250000)⟩⟩, ⟨.polynomial 17, [41, 11, 68, 93, 1, 34, 59], ⟨379, true, (31069/250000)⟩⟩, ⟨.polynomial 19, [85, 11, 75, 19, 31, 91, 57], ⟨57, true, (34167/200000)⟩⟩, ⟨.polynomial 73, [79, 88, 77, 13, 28, 89, 65], ⟨156, true, (76911/500000)⟩⟩, ⟨.polynomial 69, [94, 83, 75, 98, 14, 25, 64], ⟨256, true, (194779/1000000)⟩⟩, ⟨.polynomial 70, [94, 11, 13, 83, 16, 80, 69], ⟨479, true, (69197/500000)⟩⟩, ⟨.polynomial 62, [42, 5, 86, 13, 20, 80, 61], ⟨369, true, (38391/200000)⟩⟩, ⟨.polynomial 26, [99, 74, 17, 47, 19, 76, 54], ⟨78, true, (187261/1000000)⟩⟩]
def state65 : List Endpoint := [⟨78, true, (187261/1000000)⟩, ⟨369, true, (38391/200000)⟩, ⟨479, true, (69197/500000)⟩, ⟨256, true, (194779/1000000)⟩, ⟨156, true, (76911/500000)⟩, ⟨57, true, (34167/200000)⟩, ⟨379, true, (31069/250000)⟩, ⟨236, true, (43551/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨78, true, (187261/1000000)⟩, ⟨369, true, (38391/200000)⟩, ⟨479, true, (69197/500000)⟩, ⟨256, true, (194779/1000000)⟩, ⟨156, true, (76911/500000)⟩, ⟨57, true, (34167/200000)⟩, ⟨379, true, (31069/250000)⟩, ⟨236, true, (43551/250000)⟩, ⟨234, true, (31239/200000)⟩, ⟨36, true, (158027/1000000)⟩, ⟨589, true, (35969/100000)⟩, ⟨148, true, (223563/500000)⟩, ⟨79, true, (11079/31250)⟩, ⟨59, true, (360227/1000000)⟩, ⟨124, true, (359481/500000)⟩, ⟨249, true, (230641/500000)⟩, ⟨137, true, (107411/500000)⟩, ⟨27, true, (34917/200000)⟩, ⟨579, true, (17369/100000)⟩, ⟨147, true, (169371/1000000)⟩, ⟨347, true, (1189/12500)⟩, ⟨123, true, (360203/1000000)⟩, ⟨178, true, (147089/1000000)⟩, ⟨46, true, (128037/1000000)⟩, ⟨149, true, (31547/250000)⟩, ⟨146, true, (93613/500000)⟩, ⟨478, true, (65333/500000)⟩, ⟨378, true, (48701/500000)⟩, ⟨67, true, (101361/1000000)⟩, ⟨467, true, (12997/125000)⟩, ⟨179, true, (33939/250000)⟩, ⟨37, false, (110557/200000)⟩, ⟨359, false, (141607/200000)⟩, ⟨135, false, (437169/500000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨134, false, (868651/1000000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨123, false, (157058181357/250000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨48, false, (740063/1000000)⟩, ⟨13, false, (323532601647/500000000000)⟩, ⟨35, false, (437169/500000)⟩, ⟨29, false, (57837738511/125000000000)⟩, ⟨24, false, (1237893741/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 18, 21, 22, 24, 25, 30, 34, 35, 38, 39, 42, 44, 45, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 61, 62, 64, 66, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 27, [8, 22, 14, 27, 21, 26, 35], ⟨278, true, (161249/1000000)⟩⟩, ⟨.polynomial 33, [10, 62, 2], ⟨39, true, (221491/500000)⟩⟩, ⟨.polynomial 37, [65, 64, 6], ⟨15, true, (169911/500000)⟩⟩, ⟨.polynomial 39, [10, 61, 55], ⟨123, true, (90051/250000)⟩⟩, ⟨.polynomial 64, [7, 62, 8], ⟨125, true, (441601/1000000)⟩⟩, ⟨.polynomial 65, [25, 11, 7], ⟨349, true, (35779/100000)⟩⟩, ⟨.polynomial 43, [59, 12, 24], ⟨359, true, (195483/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [51, 66, 71, 24, 4, 2, 58], ⟨157, true, (20929/100000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (20929/100000)⟩, ⟨359, true, (195483/500000)⟩, ⟨349, true, (35779/100000)⟩, ⟨125, true, (441601/1000000)⟩, ⟨123, true, (90051/250000)⟩, ⟨15, true, (169911/500000)⟩, ⟨39, true, (221491/500000)⟩, ⟨278, true, (161249/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [51, 64, 69, 76, 8, 7, 53], ⟨678, true, (125663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [50, 61, 71, 18, 22, 2, 57], ⟨569, true, (21779/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 62, 72, 19, 22, 16, 40], ⟨679, true, (40043/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [51, 37, 11, 75, 24, 60, 21], ⟨579, true, (34739/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 64, 70, 19, 27, 6, 36], ⟨469, true, (105039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 15, 19, 33, 65, 38, 59], ⟨167, true, (108137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 6, 30, 67, 68, 64, 25], ⟨478, true, (130667/1000000)⟩⟩, ⟨.polynomial 50, [44, 1], ⟨124, true, (718963/1000000)⟩⟩]
def state67 : List Endpoint := [⟨124, true, (718963/1000000)⟩, ⟨478, true, (130667/1000000)⟩, ⟨167, true, (108137/1000000)⟩, ⟨469, true, (105039/500000)⟩, ⟨579, true, (34739/200000)⟩, ⟨679, true, (40043/250000)⟩, ⟨569, true, (21779/125000)⟩, ⟨678, true, (125663/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨124, true, (718963/1000000)⟩, ⟨478, true, (130667/1000000)⟩, ⟨469, true, (105039/500000)⟩, ⟨579, true, (34739/200000)⟩, ⟨679, true, (40043/250000)⟩, ⟨569, true, (21779/125000)⟩, ⟨678, true, (125663/1000000)⟩, ⟨123, true, (90051/250000)⟩, ⟨39, true, (221491/500000)⟩, ⟨278, true, (161249/1000000)⟩, ⟨57, true, (34167/200000)⟩, ⟨379, true, (31069/250000)⟩, ⟨147, true, (169371/1000000)⟩, ⟨347, true, (1189/12500)⟩, ⟨46, true, (128037/1000000)⟩, ⟨378, true, (48701/500000)⟩, ⟨67, true, (101361/1000000)⟩, ⟨37, false, (110557/200000)⟩, ⟨359, false, (141607/200000)⟩, ⟨349, false, (773584210707/1000000000000)⟩, ⟨125, false, (205069081947/250000000000)⟩, ⟨249, false, (420379824183/500000000000)⟩, ⟨58, false, (217853/250000)⟩, ⟨35, false, (437169/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (131349/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62831/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (605421201293/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 3, 4, 5, 6, 7, 12, 14, 15, 21, 22, 35, 36, 39, 43, 44, 47, 48, 50, 52, 53, 55, 58, 61, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 85] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [14, 36, 2], ⟨49, true, (86223/200000)⟩⟩, ⟨.polynomial 53, [38, 37, 6], ⟨59, true, (45029/125000)⟩⟩, ⟨.polynomial 55, [18, 38, 6], ⟨79, true, (354533/1000000)⟩⟩, ⟨.polynomial 58, [32, 14, 6], ⟨359, true, (390971/1000000)⟩⟩, ⟨.polynomial 68, [43, 15, 12, 19, 21], ⟨389, true, (49481/500000)⟩⟩, ⟨.polynomial 10, [5, 31, 38, 32, 25], ⟨149, true, (126189/1000000)⟩⟩, ⟨.polynomial 17, [21, 4, 30, 46, 1, 16, 28], ⟨379, true, (62139/500000)⟩⟩, ⟨.polynomial 70, [45, 3, 4, 38, 6, 36, 30], ⟨479, true, (34599/250000)⟩⟩]
def state68 : List Endpoint := [⟨479, true, (34599/250000)⟩, ⟨379, true, (62139/500000)⟩, ⟨149, true, (126189/1000000)⟩, ⟨389, true, (49481/500000)⟩, ⟨359, true, (390971/1000000)⟩, ⟨79, true, (354533/1000000)⟩, ⟨59, true, (45029/125000)⟩, ⟨49, true, (86223/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [48, 32, 6, 23, 16, 33, 26], ⟨78, true, (187263/1000000)⟩⟩, ⟨.polynomial 28, [9, 33, 3, 18, 42, 10, 30], ⟨178, true, (14709/100000)⟩⟩, ⟨.polynomial 36, [48, 1, 11], ⟨48, true, (41093/100000)⟩⟩, ⟨.polynomial 44, [23, 12, 1], ⟨148, true, (55891/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 4, 5, 25, 19, 12, 45], ⟨127, true, (22763/62500)⟩⟩]
def state69 : List Endpoint := [⟨127, true, (22763/62500)⟩, ⟨148, true, (55891/125000)⟩, ⟨48, true, (41093/100000)⟩, ⟨178, true, (14709/100000)⟩, ⟨78, true, (187263/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-41093/100000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-45029/125000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-90051/250000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-55891/125000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-125663/1000000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-22763/62500),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (41093/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((41093/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (45029/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((45029/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (90051/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((90051/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨148, true, (55891/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((55891/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (125663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((125663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (22763/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((22763/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.projected_budgets.2.t3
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((8119/62500),(399327/1000000)), ((158121/1000000),(22959/50000)), ((39019/62500),(437017/500000)), ((270319/500000),(217043/250000)), ((72803/125000),(437017/500000)), ((620117/1000000),(217043/250000)), ((152441/1000000),(366773/1000000)), ((387809/1000000),(61043/100000)), ((91027/200000),(781059/1000000)), ((330337/1000000),(336287/500000)), ((787623/1000000),1), ((129897/1000000),(421063/1000000)), ((16861/100000),(9203/20000)), ((31991/40000),1)]

def box0 : Box := [((32147/250000),(403869/1000000)), ((30953/200000),(114917/250000)), ((15599/25000),(54639/62500)), ((269759/500000),(868651/1000000)), ((579691/1000000),(437169/500000)), ((309951/500000),(868651/1000000)), ((9473/62500),(369607/1000000)), ((384579/1000000),(76601/125000)), ((56259/125000),(390699/500000)), ((81317/250000),(674203/1000000)), ((196657/250000),1), ((129243/1000000),(429963/1000000)), ((168221/1000000),(9219/20000)), ((798499/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(30953/200000)⟩, ⟨1,3,true,(269759/500000)⟩, ⟨2,4,true,(579691/1000000)⟩, ⟨2,12,false,(9219/20000)⟩, ⟨3,11,true,(129243/1000000)⟩, ⟨4,1,false,(114917/250000)⟩, ⟨5,12,true,(168221/1000000)⟩, ⟨6,2,false,(54639/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((32147/250000),(50151/125000)), ((30953/200000),(114917/250000)), ((15599/25000),(54639/62500)), ((269759/500000),(868651/1000000)), ((579691/1000000),(437169/500000)), ((309951/500000),(434147/500000)), ((9473/62500),(369607/1000000)), ((193007/500000),(4891/8000)), ((56259/125000),(390699/500000)), ((329251/1000000),(674203/1000000)), ((196743/250000),1), ((129243/1000000),(421523/1000000)), ((168221/1000000),(9219/20000)), ((399699/500000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(196743/250000)⟩, ⟨7,11,false,(421523/1000000)⟩, ⟨8,5,false,(434147/500000)⟩, ⟨8,13,true,(399699/500000)⟩, ⟨9,7,false,(4891/8000)⟩, ⟨10,9,true,(329251/1000000)⟩, ⟨11,0,false,(50151/125000)⟩, ⟨11,7,true,(193007/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129263/1000000),(50151/125000)), ((30953/200000),(114917/250000)), ((15599/25000),(54639/62500)), ((269759/500000),(434147/500000)), ((579691/1000000),(54639/62500)), ((309951/500000),(434147/500000)), ((19019/125000),(91863/250000)), ((193007/500000),(4891/8000)), ((227089/500000),(781301/1000000)), ((329251/1000000),(168367/250000)), ((196743/250000),1), ((129243/1000000),(421523/1000000)), ((168221/1000000),(9219/20000)), ((399699/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(168367/250000)⟩, ⟨13,6,true,(19019/125000)⟩, ⟨14,6,false,(91863/250000)⟩, ⟨15,8,false,(781301/1000000)⟩, ⟨16,8,true,(227089/500000)⟩, ⟨17,3,false,(434147/500000)⟩, ⟨18,4,false,(54639/62500)⟩, ⟨19,0,true,(129263/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((5171/40000),(50151/125000)), ((30953/200000),(114917/250000)), ((7803/12500),(10927/12500)), ((269759/500000),(868261/1000000)), ((579691/1000000),(10927/12500)), ((155007/250000),(868261/1000000)), ((19019/125000),(91863/250000)), ((193007/500000),(4891/8000)), ((227089/500000),(781301/1000000)), ((329251/1000000),(168367/250000)), ((196743/250000),1), ((129263/1000000),(421523/1000000)), ((168221/1000000),(9219/20000)), ((399699/500000),1)]
def cutGroup3 : List Cut := [⟨20,11,true,(129263/1000000)⟩, ⟨21,2,false,(10927/12500)⟩, ⟨22,4,false,(10927/12500)⟩, ⟨23,3,false,(868261/1000000)⟩, ⟨24,5,false,(868261/1000000)⟩, ⟨25,2,true,(7803/12500)⟩, ⟨25,5,true,(155007/250000)⟩, ⟨26,0,true,(5171/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5171/40000),(50151/125000)), ((4909/31250),(57413/125000)), ((7803/12500),(874081/1000000)), ((540193/1000000),(868261/1000000)), ((36371/62500),(10927/12500)), ((155007/250000),(868261/1000000)), ((19019/125000),(91863/250000)), ((193007/500000),(4891/8000)), ((227089/500000),(781301/1000000)), ((329251/1000000),(168367/250000)), ((196743/250000),1), ((64847/500000),(421523/1000000)), ((21063/125000),(92089/200000)), ((399699/500000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(4909/31250)⟩, ⟨1,3,true,(540193/1000000)⟩, ⟨2,4,true,(36371/62500)⟩, ⟨2,12,false,(92089/200000)⟩, ⟨3,11,true,(64847/500000)⟩, ⟨4,1,false,(57413/125000)⟩, ⟨5,12,true,(21063/125000)⟩, ⟨6,2,false,(874081/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5171/40000),(399831/1000000)), ((4909/31250),(57413/125000)), ((7803/12500),(874081/1000000)), ((540193/1000000),(868261/1000000)), ((36371/62500),(10927/12500)), ((155007/250000),(54263/62500)), ((19019/125000),(91863/250000)), ((24201/62500),(610681/1000000)), ((227089/500000),(781301/1000000)), ((329979/1000000),(168367/250000)), ((393739/500000),1), ((64847/500000),(421133/1000000)), ((21063/125000),(92089/200000)), ((799659/1000000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(393739/500000)⟩, ⟨7,11,false,(421133/1000000)⟩, ⟨8,5,false,(54263/62500)⟩, ⟨8,13,true,(799659/1000000)⟩, ⟨9,7,false,(610681/1000000)⟩, ⟨10,9,true,(329979/1000000)⟩, ⟨11,0,false,(399831/1000000)⟩, ⟨11,7,true,(24201/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32427/250000),(399831/1000000)), ((4909/31250),(57413/125000)), ((7803/12500),(874081/1000000)), ((540193/1000000),(54263/62500)), ((36371/62500),(874081/1000000)), ((155007/250000),(54263/62500)), ((152361/1000000),(367001/1000000)), ((24201/62500),(610681/1000000)), ((227423/500000),(156227/200000)), ((329979/1000000),(42051/62500)), ((393739/500000),1), ((64847/500000),(421133/1000000)), ((21063/125000),(92089/200000)), ((799659/1000000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(42051/62500)⟩, ⟨13,6,true,(152361/1000000)⟩, ⟨14,6,false,(367001/1000000)⟩, ⟨15,8,false,(156227/200000)⟩, ⟨16,8,true,(227423/500000)⟩, ⟨17,3,false,(54263/62500)⟩, ⟨18,4,false,(874081/1000000)⟩, ⟨19,0,true,(32427/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32427/250000),(399831/1000000)), ((158121/1000000),(57413/125000)), ((624291/1000000),(87407/100000)), ((540193/1000000),(868191/1000000)), ((36371/62500),(87407/100000)), ((155023/250000),(868191/1000000)), ((152361/1000000),(367001/1000000)), ((24201/62500),(610681/1000000)), ((227423/500000),(156227/200000)), ((329979/1000000),(42051/62500)), ((393739/500000),1), ((32427/250000),(421133/1000000)), ((21063/125000),(92089/200000)), ((799659/1000000),1)]
def cutGroup7 : List Cut := [⟨20,11,true,(32427/250000)⟩, ⟨21,2,false,(87407/100000)⟩, ⟨22,4,false,(87407/100000)⟩, ⟨23,3,false,(868191/1000000)⟩, ⟨24,5,false,(868191/1000000)⟩, ⟨25,2,true,(624291/1000000)⟩, ⟨25,5,true,(155023/250000)⟩, ⟨0,1,true,(158121/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32427/250000),(399831/1000000)), ((158121/1000000),(22959/50000)), ((624291/1000000),(437017/500000)), ((270319/500000),(868191/1000000)), ((72803/125000),(87407/100000)), ((155023/250000),(868191/1000000)), ((152361/1000000),(367001/1000000)), ((24201/62500),(610681/1000000)), ((227423/500000),(156227/200000)), ((329979/1000000),(42051/62500)), ((787623/1000000),1), ((129897/1000000),(421133/1000000)), ((16861/100000),(9203/20000)), ((799659/1000000),1)]
def cutGroup8 : List Cut := [⟨1,3,true,(270319/500000)⟩, ⟨2,4,true,(72803/125000)⟩, ⟨2,12,false,(9203/20000)⟩, ⟨3,11,true,(129897/1000000)⟩, ⟨4,1,false,(22959/50000)⟩, ⟨5,12,true,(16861/100000)⟩, ⟨6,2,false,(437017/500000)⟩, ⟨6,10,true,(787623/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32427/250000),(399327/1000000)), ((158121/1000000),(22959/50000)), ((624291/1000000),(437017/500000)), ((270319/500000),(868191/1000000)), ((72803/125000),(87407/100000)), ((155023/250000),(217043/250000)), ((152361/1000000),(367001/1000000)), ((387809/1000000),(61043/100000)), ((227423/500000),(156227/200000)), ((330337/1000000),(336287/500000)), ((787623/1000000),1), ((129897/1000000),(421063/1000000)), ((16861/100000),(9203/20000)), ((31991/40000),1)]
def cutGroup9 : List Cut := [⟨7,11,false,(421063/1000000)⟩, ⟨8,5,false,(217043/250000)⟩, ⟨8,13,true,(31991/40000)⟩, ⟨9,7,false,(61043/100000)⟩, ⟨10,9,true,(330337/1000000)⟩, ⟨11,0,false,(399327/1000000)⟩, ⟨11,7,true,(387809/1000000)⟩, ⟨12,9,false,(336287/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((8119/62500),(399327/1000000)), ((158121/1000000),(22959/50000)), ((39019/62500),(437017/500000)), ((270319/500000),(217043/250000)), ((72803/125000),(437017/500000)), ((155023/250000),(217043/250000)), ((152441/1000000),(366773/1000000)), ((387809/1000000),(61043/100000)), ((91027/200000),(781059/1000000)), ((330337/1000000),(336287/500000)), ((787623/1000000),1), ((129897/1000000),(421063/1000000)), ((16861/100000),(9203/20000)), ((31991/40000),1)]
def cutGroup10 : List Cut := [⟨13,6,true,(152441/1000000)⟩, ⟨14,6,false,(366773/1000000)⟩, ⟨15,8,false,(781059/1000000)⟩, ⟨16,8,true,(91027/200000)⟩, ⟨17,3,false,(217043/250000)⟩, ⟨18,4,false,(437017/500000)⟩, ⟨19,0,true,(8119/62500)⟩, ⟨25,2,true,(39019/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,5,true,(620117/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-24289617697/200000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((3915044391/50000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-11034427417/200000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-145342428967/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((44103477873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1852154849/12500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-69688271733/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1358708523/25000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((234869839/50000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-579915479/2500000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((14440486579/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-81171525777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((52954557123/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-204787717417/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((15538017629/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [((721/1000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1]), ((-158121/1000000),[])]
def factor15 : Polynomial := [(-1,[3]), ((217043/250000),[])]
def factor16 : Polynomial := [(-1,[0]), ((399327/1000000),[])]
def factor17 : Polynomial := [(-1,[4]), ((437017/500000),[])]
def factor18 : Polynomial := [(-1,[1]), ((22959/50000),[])]
def factor19 : Polynomial := [(-1,[5]), ((217043/250000),[])]
def factor20 : Polynomial := [(1,[7]), ((-387809/1000000),[])]
def factor21 : Polynomial := [(1,[0]), ((-8119/62500),[])]
def factor22 : Polynomial := [(1,[6]), ((-152441/1000000),[])]
def factor23 : Polynomial := [(-1,[9]), ((336287/500000),[])]
def factor24 : Polynomial := [(1,[8]), ((-91027/200000),[])]
def factor25 : Polynomial := [(-1,[8]), ((781059/1000000),[])]
def factor26 : Polynomial := [(1,[11]), ((-129897/1000000),[])]
def factor27 : Polynomial := [(-1,[13]), (1,[])]
def factor28 : Polynomial := [(-1,[12]), ((9203/20000),[])]
def factor29 : Polynomial := [(-1,[2]), ((437017/500000),[])]
def factor30 : Polynomial := [(1,[3]), ((-270319/500000),[])]
def factor31 : Polynomial := [(-1,[10]), (1,[])]
def factor32 : Polynomial := [(1,[10]), ((-787623/1000000),[])]
def factor33 : Polynomial := [(1,[12]), ((-16861/100000),[])]
def factor34 : Polynomial := [(1,[9]), ((-330337/1000000),[])]
def factor35 : Polynomial := [(1,[4]), ((-72803/125000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35], [(284,[14, 15]), (370,[16, 17]), (1000,[18, 19]), (291,[18, 20]), (339,[21, 22]), (266,[18, 23]), (1,[21, 24]), (222,[16, 25]), (26,[14, 26]), (709,[14, 27]), (709,[21, 28]), (155,[29, 15]), (181,[29, 26]), (18,[15, 17]), (44,[15, 25]), (86,[30, 31]), (38,[15, 32]), (100,[17, 19]), (370,[17, 20]), (477,[19, 22]), (100,[19, 33]), (145,[24, 26]), (145,[34, 31]), (145,[24, 27]), (145,[23, 28]), (145,[31, 27]), (145,[26, 28]), (31,[31, 35]), (26,[0]), (100,[1]), (523,[2, 29]), (31,[3, 32]), (222,[4]), (370,[5]), (709,[6]), (18,[7]), (266,[8]), (1000,[9]), (709,[10]), (155,[11]), (523,[12]), (145,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (158121/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (217043/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (399327/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (437017/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (22959/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (217043/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (387809/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (8119/62500) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (152441/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (336287/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (91027/200000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (781059/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (129897/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (9203/20000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (437017/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (270319/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (787623/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (16861/100000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (330337/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (72803/125000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmm
