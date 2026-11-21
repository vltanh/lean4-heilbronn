module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpm

/-! The scalar contradiction of the RE/HA route Rmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmpmp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,1,8) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1366177063101/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3710910751771/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-661277999611/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((48800741/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-59380723769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((11863224203/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2638165590239/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-36084161759/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9019217/125500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10770472288429/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31148350067/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((17103722622059/25100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb19 = some (Bracket.fact (6,1,8) true))
  let tb20 := (Bracket.fact (6,1,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨369, false, (3793999337357/6275000000000)⟩, ⟨136, false, (1013386350526607/1575025000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (16414027662493/25100000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (47508279321/251000000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨34, true, (8794756934291/25100000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,9) true (3793999337357/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 6 9 true
              [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((3793999337357/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (1013386350526607/1575025000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((1013386350526607/1575025000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5195070373/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5195070373/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11516517/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11516517/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51972856237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51972856237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16414027662493/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16414027662493/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13583483/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13583483/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87649355849579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87649355849579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (540823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-540823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (47508279321/251000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-47508279321/251000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (542330973337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-542330973337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8794756934291/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8794756934291/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11028143763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11028143763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11028143763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11028143763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 3 4 9
def clause : Clause := [[(-1,[234, 79]), (-1,[349, 27]), (1,[249, 37]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (1,[359, 47]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 6 3 4 7 9
def clause : Clause := [[(-1,[347, 169]), (1,[479, 136]), (-1,[379, 146]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (7,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 7 3 4 5 9
def clause : Clause := [[(-1,[345, 179]), (-1,[459, 137]), (-1,[359, 147]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,6,7,9⟩
def clause : Clause := [[(-1,[346, 479]), (1,[347, 469]), (-1,[349, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 0 4 1 7
def clause : Clause := [[(1,[14, 267]), (-1,[147, 26]), (-1,[17, 246]), (-1,[47, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(1,[135, 679]), (-1,[159, 367]), (-1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,2,3,9⟩
def clause : Clause := [[(-1,[24, 349]), (1,[34, 249]), (-1,[49, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 6 3 4 5 9
def clause : Clause := [[(-1,[345, 69]), (-1,[459, 36]), (-1,[359, 46]), (1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 9 0 1 6 7
def clause : Clause := [[(-1,[16, 379]), (-1,[167, 39]), (-1,[67, 139]), (1,[17, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (-1,[567, 139]), (1,[157, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 9 0 4 1 7
def clause : Clause := [[(1,[14, 579]), (-1,[147, 59]), (-1,[17, 459]), (-1,[47, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 7 0 3 4 6
def clause : Clause := [[(-1,[34, 167]), (-1,[346, 17]), (-1,[46, 137]), (1,[36, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 3) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 23], ⟨467, false, (14047/62500)⟩⟩, ⟨.polynomial 1, [5, 45, 37], ⟨469, false, (226301/500000)⟩⟩, ⟨.polynomial 2, [72, 62, 69, 66, 23], ⟨13, true, (29201/250000)⟩⟩, ⟨.polynomial 3, [73, 48, 0, 56, 23], ⟨123, true, (14693/125000)⟩⟩, ⟨.polynomial 4, [74, 45, 67, 57, 24], ⟨239, true, (142013/1000000)⟩⟩, ⟨.polynomial 5, [70, 44, 69, 49, 11], ⟨36, true, (90473/500000)⟩⟩, ⟨.polynomial 6, [51, 41, 49, 43, 10], ⟨137, true, (13717/125000)⟩⟩, ⟨.polynomial 7, [60, 41, 58, 53, 12], ⟨245, true, (26433/125000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (26433/125000)⟩, ⟨137, true, (13717/125000)⟩, ⟨36, true, (90473/500000)⟩, ⟨239, true, (142013/1000000)⟩, ⟨123, true, (14693/125000)⟩, ⟨13, true, (29201/250000)⟩, ⟨469, false, (226301/500000)⟩, ⟨467, false, (14047/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 52, 58, 53, 20], ⟨146, true, (87/500)⟩⟩, ⟨.polynomial 9, [62, 40, 60, 50, 14], ⟨249, true, (457821/1000000)⟩⟩, ⟨.polynomial 10, [60, 51, 0, 54, 22], ⟨469, true, (2536/15625)⟩⟩, ⟨.polynomial 11, [75, 44, 73, 50, 17], ⟨56, true, (145127/1000000)⟩⟩, ⟨.polynomial 12, [9, 43, 69, 57, 29], ⟨139, true, (5007/50000)⟩⟩, ⟨.polynomial 13, [53, 4, 51, 47, 18], ⟨156, true, (73373/500000)⟩⟩, ⟨.polynomial 14, [54, 40, 7, 0, 15], ⟨157, true, (413/4000)⟩⟩, ⟨.polynomial 15, [65, 51, 62, 59, 13], ⟨236, true, (114657/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (114657/1000000)⟩, ⟨157, true, (413/4000)⟩, ⟨156, true, (73373/500000)⟩, ⟨139, true, (5007/50000)⟩, ⟨56, true, (145127/1000000)⟩, ⟨469, true, (2536/15625)⟩, ⟨249, true, (457821/1000000)⟩, ⟨146, true, (87/500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 44, 3, 48, 18], ⟨149, true, (49041/500000)⟩⟩, ⟨.polynomial 17, [55, 76, 43, 81, 10, 5, 31], ⟨367, true, (27973/200000)⟩⟩, ⟨.polynomial 18, [42, 82, 53, 78, 5, 77, 31], ⟨137, true, (25969/200000)⟩⟩, ⟨.polynomial 19, [72, 74, 60, 85, 14, 80, 27], ⟨37, true, (118307/1000000)⟩⟩, ⟨.polynomial 20, [66, 75, 52, 0, 61, 79, 22], ⟨47, true, (26957/200000)⟩⟩, ⟨.polynomial 21, [43, 86, 75, 65, 77, 63, 25], ⟨68, true, (102449/1000000)⟩⟩, ⟨.polynomial 22, [13, 57, 48, 63, 52, 9, 22], ⟨147, true, (74457/500000)⟩⟩, ⟨.polynomial 23, [91, 0, 82, 74, 89, 57, 40], ⟨257, true, (116667/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (116667/1000000)⟩, ⟨147, true, (74457/500000)⟩, ⟨68, true, (102449/1000000)⟩, ⟨47, true, (26957/200000)⟩, ⟨37, true, (118307/1000000)⟩, ⟨137, true, (25969/200000)⟩, ⟨367, true, (27973/200000)⟩, ⟨149, true, (49041/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 1, 83, 69, 4, 58, 41], ⟨357, true, (53093/250000)⟩⟩, ⟨.polynomial 25, [95, 58, 89, 75, 93, 69, 36], ⟨46, true, (12511/125000)⟩⟩, ⟨.polynomial 26, [69, 51, 61, 17, 67, 52, 27], ⟨479, true, (16579/100000)⟩⟩, ⟨.polynomial 27, [10, 9, 14, 57, 68, 53, 32], ⟨679, true, (99913/1000000)⟩⟩, ⟨.polynomial 28, [92, 52, 88, 63, 25, 55, 31], ⟨79, true, (4977/50000)⟩⟩, ⟨.polynomial 29, [82, 53, 80, 64, 25, 2, 34], ⟨279, true, (5461/50000)⟩⟩, ⟨.polynomial 30, [24, 4, 74], ⟨34, true, (187017/500000)⟩⟩, ⟨.polynomial 31, [10, 89, 8], ⟨14, true, (376699/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (376699/1000000)⟩, ⟨34, true, (187017/500000)⟩, ⟨279, true, (5461/50000)⟩, ⟨79, true, (4977/50000)⟩, ⟨679, true, (99913/1000000)⟩, ⟨479, true, (16579/100000)⟩, ⟨46, true, (12511/125000)⟩, ⟨357, true, (53093/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨14, true, (376699/1000000)⟩, ⟨34, true, (187017/500000)⟩, ⟨279, true, (5461/50000)⟩, ⟨79, true, (4977/50000)⟩, ⟨679, true, (99913/1000000)⟩, ⟨479, true, (16579/100000)⟩, ⟨46, true, (12511/125000)⟩, ⟨357, true, (53093/250000)⟩, ⟨257, true, (116667/1000000)⟩, ⟨147, true, (74457/500000)⟩, ⟨68, true, (102449/1000000)⟩, ⟨47, true, (26957/200000)⟩, ⟨137, true, (25969/200000)⟩, ⟨367, true, (27973/200000)⟩, ⟨149, true, (49041/500000)⟩, ⟨236, true, (114657/1000000)⟩, ⟨157, true, (413/4000)⟩, ⟨139, true, (5007/50000)⟩, ⟨469, true, (2536/15625)⟩, ⟨146, true, (87/500)⟩, ⟨245, true, (26433/125000)⟩, ⟨36, true, (90473/500000)⟩, ⟨467, false, (14047/62500)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 23, 24, 26, 31, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 61, 64, 65, 66, 67, 71, 72, 73, 76, 78, 80, 81, 82, 83, 84, 89, 90, 91, 94, 96, 99, 100, 101, 102] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 59, 16], ⟨15, true, (1157/4000)⟩⟩, ⟨.polynomial 33, [61, 4, 42], ⟨59, true, (14277/50000)⟩⟩, ⟨.polynomial 34, [17, 57, 53], ⟨234, true, (300657/1000000)⟩⟩, ⟨.polynomial 35, [11, 5, 44], ⟨259, true, (318887/1000000)⟩⟩, ⟨.polynomial 36, [11, 51, 45], ⟨359, true, (99593/250000)⟩⟩, ⟨.polynomial 37, [17, 18, 45], ⟨136, true, (36271/100000)⟩⟩, ⟨.polynomial 38, [19, 53, 10], ⟨369, true, (166389/500000)⟩⟩, ⟨.polynomial 39, [18, 29], ⟨67, true, (26293/250000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (26293/250000)⟩, ⟨369, true, (166389/500000)⟩, ⟨136, true, (36271/100000)⟩, ⟨359, true, (99593/250000)⟩, ⟨259, true, (318887/1000000)⟩, ⟨234, true, (300657/1000000)⟩, ⟨59, true, (14277/50000)⟩, ⟨15, true, (1157/4000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5], ⟨123, true, (300657/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨13, true, (1157/4000)⟩⟩, ⟨.polynomial 42, [62], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [49, 62, 17, 32, 48, 46], ⟨16, false, (656979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [47, 21, 71, 23, 78, 9, 3], ⟨237, true, (155817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 22, 72, 24, 11, 57, 55], ⟨579, true, (131077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 57, 24, 20, 80, 11, 71], ⟨236, true, (121253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 31, 74, 75, 80, 35, 71], ⟨247, true, (5793/25000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (5793/25000)⟩, ⟨236, true, (121253/1000000)⟩, ⟨579, true, (131077/1000000)⟩, ⟨237, true, (155817/1000000)⟩, ⟨16, false, (656979/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (1157/4000)⟩, ⟨123, true, (300657/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [48, 32, 75, 76, 37, 64, 10], ⟨367, true, (144763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 33, 76, 77, 23, 62, 36], ⟨467, true, (52761/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [49, 4, 21, 78, 19, 70, 68], ⟨347, true, (5568/15625)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [7, 59, 11, 78, 80, 65, 64], ⟨457, true, (54651/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 71, 75, 5, 84, 82, 81], ⟨56, true, (56453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [51, 72, 76, 6, 50, 49], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [52, 73, 77, 7, 13, 46], ⟨136, false, (587113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 74, 78, 8, 77, 72, 69], ⟨156, true, (214163/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (214163/1000000)⟩, ⟨136, false, (587113/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (56453/250000)⟩, ⟨457, true, (54651/500000)⟩, ⟨347, true, (5568/15625)⟩, ⟨467, true, (52761/500000)⟩, ⟨367, true, (144763/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 75, 79, 9, 32, 31, 4], ⟨567, true, (124863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 76, 80, 10, 21, 20, 69], ⟨569, true, (8393/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 71, 74, 77, 13, 10, 34], ⟨267, true, (73961/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 46, 21, 78, 93, 92, 90], ⟨26, true, (15869/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [52, 47, 22, 79, 25, 19], ⟨236, true, (78159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, false⟩, [53, 48, 23, 80, 52, 46], ⟨369, false, (17587/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 39, 42, 11, 79, 76], ⟨157, true, (689/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [54, 49, 24, 82, 55, 45], ⟨146, false, (20643/50000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (20643/50000)⟩, ⟨157, true, (689/6250)⟩, ⟨369, false, (17587/31250)⟩, ⟨236, true, (78159/500000)⟩, ⟨26, true, (15869/125000)⟩, ⟨267, true, (73961/500000)⟩, ⟨569, true, (8393/50000)⟩, ⟨567, true, (124863/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨146, false, (20643/50000)⟩, ⟨157, true, (689/6250)⟩, ⟨369, false, (17587/31250)⟩, ⟨236, true, (78159/500000)⟩, ⟨26, true, (15869/125000)⟩, ⟨267, true, (73961/500000)⟩, ⟨569, true, (8393/50000)⟩, ⟨567, true, (124863/1000000)⟩, ⟨156, true, (214163/1000000)⟩, ⟨136, false, (587113/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (56453/250000)⟩, ⟨347, true, (5568/15625)⟩, ⟨467, true, (52761/500000)⟩, ⟨367, true, (144763/1000000)⟩, ⟨247, true, (5793/25000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (1157/4000)⟩, ⟨123, true, (300657/1000000)⟩, ⟨359, true, (99593/250000)⟩, ⟨14, true, (376699/1000000)⟩, ⟨679, true, (99913/1000000)⟩, ⟨479, true, (16579/100000)⟩, ⟨357, true, (53093/250000)⟩, ⟨257, true, (116667/1000000)⟩, ⟨147, true, (74457/500000)⟩, ⟨47, true, (26957/200000)⟩, ⟨137, true, (25969/200000)⟩, ⟨149, true, (49041/500000)⟩, ⟨469, true, (2536/15625)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 22, 23, 27, 32, 36, 37, 39, 40, 41, 43, 44, 46, 50, 55, 56, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 92, 94, 95, 96, 97, 98] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [30, 22, 48, 12, 17, 20, 57], ⟨17, true, (164453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 23, 49, 13, 19, 57, 55], ⟨127, true, (23157/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 3, 29, 25, 65, 63, 62], ⟨27, true, (4311/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 46, 17, 30, 56, 50, 49], ⟨457, true, (2031/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [13, 47, 18, 31, 55, 32, 33], ⟨479, true, (206679/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 48, 19, 32, 55, 13], ⟨157, true, (133087/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 49, 20, 33, 25, 50, 12], ⟨579, true, (157927/1000000)⟩⟩, ⟨.polynomial 43, [20, 50], ⟨134, true, (176343/250000)⟩⟩]
def state8 : List Endpoint := [⟨134, true, (176343/250000)⟩, ⟨579, true, (157927/1000000)⟩, ⟨157, true, (133087/1000000)⟩, ⟨479, true, (206679/1000000)⟩, ⟨457, true, (2031/15625)⟩, ⟨27, true, (4311/40000)⟩, ⟨127, true, (23157/125000)⟩, ⟨17, true, (164453/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [21, 29], ⟨349, true, (142457/200000)⟩⟩, ⟨.polynomial 44, [67, 8, 3], ⟨15, true, (19527/50000)⟩⟩, ⟨.polynomial 45, [13, 65, 62], ⟨234, true, (171159/500000)⟩⟩, ⟨.polynomial 46, [26, 9, 36], ⟨124, true, (56589/100000)⟩⟩, ⟨.polynomial 47, [10, 17, 55], ⟨126, true, (213089/500000)⟩⟩, ⟨.polynomial 48, [36, 61, 6], ⟨359, true, (463299/1000000)⟩⟩, ⟨.polynomial 49, [41, 28, 57], ⟨136, true, (45951/125000)⟩⟩, ⟨.polynomial 7, [4, 62, 3, 68, 46], ⟨245, true, (114183/500000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (114183/500000)⟩, ⟨136, true, (45951/125000)⟩, ⟨359, true, (463299/1000000)⟩, ⟨126, true, (213089/500000)⟩, ⟨124, true, (56589/100000)⟩, ⟨234, true, (171159/500000)⟩, ⟨15, true, (19527/50000)⟩, ⟨349, true, (142457/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [4, 68, 71, 8, 51], ⟨146, true, (35827/200000)⟩⟩, ⟨.polynomial 50, [76, 64, 7, 70, 33], ⟨45, true, (30503/125000)⟩⟩, ⟨.polynomial 12, [35, 46, 75, 10, 57], ⟨139, true, (24959/200000)⟩⟩, ⟨.polynomial 51, [11, 63, 0, 66, 35], ⟨149, true, (112361/1000000)⟩⟩, ⟨.polynomial 52, [75, 5, 7, 72, 20], ⟨236, true, (89403/500000)⟩⟩, ⟨.polynomial 17, [6, 79, 64, 80, 48, 32, 58], ⟨367, true, (86323/500000)⟩⟩, ⟨.polynomial 18, [64, 81, 70, 12, 3, 80, 58], ⟨137, true, (149037/1000000)⟩⟩, ⟨.polynomial 53, [12, 22, 15, 20, 41, 49, 57], ⟨37, true, (39439/200000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (39439/200000)⟩, ⟨137, true, (149037/1000000)⟩, ⟨367, true, (86323/500000)⟩, ⟨236, true, (89403/500000)⟩, ⟨149, true, (112361/1000000)⟩, ⟨139, true, (24959/200000)⟩, ⟨45, true, (30503/125000)⟩, ⟨146, true, (35827/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [77, 11, 71, 3, 74, 79, 55], ⟨256, true, (109137/500000)⟩⟩, ⟨.polynomial 55, [7, 2, 21, 42, 83, 17, 41], ⟨47, true, (48393/250000)⟩⟩, ⟨.polynomial 56, [1, 3, 33, 44, 50, 11, 42], ⟨267, true, (15667/100000)⟩⟩, ⟨.polynomial 22, [10, 75, 70, 18, 40, 8, 29], ⟨147, true, (85353/500000)⟩⟩, ⟨.polynomial 23, [89, 0, 86, 16, 25, 75, 67], ⟨257, true, (127253/1000000)⟩⟩, ⟨.polynomial 24, [88, 1, 87, 21, 5, 76, 68], ⟨357, true, (60603/250000)⟩⟩, ⟨.polynomial 57, [83, 72, 75, 7, 16, 2, 60], ⟨157, true, (28837/200000)⟩⟩, ⟨.polynomial 27, [11, 9, 12, 44, 22, 74, 62], ⟨679, true, (28183/250000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (28183/250000)⟩, ⟨157, true, (28837/200000)⟩, ⟨357, true, (60603/250000)⟩, ⟨257, true, (127253/1000000)⟩, ⟨147, true, (85353/500000)⟩, ⟨267, true, (15667/100000)⟩, ⟨47, true, (48393/250000)⟩, ⟨256, true, (109137/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨679, true, (28183/250000)⟩, ⟨157, true, (28837/200000)⟩, ⟨357, true, (60603/250000)⟩, ⟨257, true, (127253/1000000)⟩, ⟨147, true, (85353/500000)⟩, ⟨267, true, (15667/100000)⟩, ⟨47, true, (48393/250000)⟩, ⟨256, true, (109137/500000)⟩, ⟨137, true, (149037/1000000)⟩, ⟨367, true, (86323/500000)⟩, ⟨236, true, (89403/500000)⟩, ⟨149, true, (112361/1000000)⟩, ⟨139, true, (24959/200000)⟩, ⟨45, true, (30503/125000)⟩, ⟨245, true, (114183/500000)⟩, ⟨124, true, (56589/100000)⟩, ⟨234, true, (171159/500000)⟩, ⟨15, true, (19527/50000)⟩, ⟨349, true, (142457/200000)⟩, ⟨134, true, (176343/250000)⟩, ⟨579, true, (157927/1000000)⟩, ⟨479, true, (206679/1000000)⟩, ⟨457, true, (2031/15625)⟩, ⟨127, true, (23157/125000)⟩, ⟨17, true, (164453/1000000)⟩, ⟨26, true, (15869/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨247, true, (5793/25000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (1157/4000)⟩, ⟨123, true, (300657/1000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 36, 42, 47, 48, 49, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [58, 43, 17, 49, 29, 20, 28], ⟨79, true, (36737/200000)⟩⟩, ⟨.polynomial 29, [17, 44, 16, 50, 31, 22, 33], ⟨279, true, (8363/50000)⟩⟩, ⟨.polynomial 31, [8, 26, 6], ⟨14, true, (528731/1000000)⟩⟩, ⟨.polynomial 32, [60, 27, 4], ⟨15, true, (200819/500000)⟩⟩, ⟨.polynomial 33, [61, 3, 24], ⟨59, true, (108653/250000)⟩⟩, ⟨.polynomial 34, [15, 60, 57], ⟨234, true, (182403/500000)⟩⟩, ⟨.polynomial 58, [33, 29, 10], ⟨124, true, (293841/500000)⟩⟩, ⟨.polynomial 59, [34, 5, 28], ⟨249, true, (605659/1000000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (605659/1000000)⟩, ⟨124, true, (293841/500000)⟩, ⟨234, true, (182403/500000)⟩, ⟨59, true, (108653/250000)⟩, ⟨15, true, (200819/500000)⟩, ⟨14, true, (528731/1000000)⟩, ⟨279, true, (8363/50000)⟩, ⟨79, true, (36737/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [11, 31, 9], ⟨125, true, (228347/500000)⟩⟩, ⟨.polynomial 35, [12, 7, 29], ⟨259, true, (11311/25000)⟩⟩, ⟨.polynomial 61, [15, 8, 10], ⟨269, true, (218331/500000)⟩⟩, ⟨.polynomial 36, [13, 60, 31], ⟨359, true, (493339/1000000)⟩⟩, ⟨.polynomial 37, [20, 21, 56], ⟨136, true, (414683/1000000)⟩⟩, ⟨.polynomial 38, [22, 62, 13], ⟨369, true, (189189/500000)⟩⟩, ⟨.polynomial 40, [8], ⟨123, true, (182403/500000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (200819/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (200819/500000)⟩, ⟨123, true, (182403/500000)⟩, ⟨369, true, (189189/500000)⟩, ⟨136, true, (414683/1000000)⟩, ⟨359, true, (493339/1000000)⟩, ⟨269, true, (218331/500000)⟩, ⟨259, true, (11311/25000)⟩, ⟨125, true, (228347/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 20, 40, 22, 11, 62, 61], ⟨579, true, (34089/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 0, 16, 74, 78, 31, 9], ⟨247, true, (62641/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 1, 17, 75, 43, 25, 7], ⟨267, true, (196009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 71, 74, 29, 79, 77, 32], ⟨56, true, (15343/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [56, 72, 75, 30, 5, 52], ⟨136, false, (578073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [57, 73, 76, 31, 14, 40], ⟨146, true, (36441/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [58, 74, 77, 32, 14, 40], ⟨469, true, (185713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 75, 78, 33, 14, 74, 71], ⟨156, true, (22931/100000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (22931/100000)⟩, ⟨469, true, (185713/1000000)⟩, ⟨146, true, (36441/200000)⟩, ⟨136, false, (578073/1000000)⟩, ⟨56, true, (15343/62500)⟩, ⟨267, true, (196009/1000000)⟩, ⟨247, true, (62641/250000)⟩, ⟨579, true, (34089/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 76, 79, 34, 27, 26, 46], ⟨567, true, (7211/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 77, 80, 35, 15, 13, 71], ⟨569, true, (200061/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [59, 9, 24, 29, 20, 79, 44], ⟨347, true, (185823/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [60, 10, 25, 30, 82, 74, 4], ⟨467, true, (27167/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 6, 15, 80, 90, 89, 87], ⟨26, true, (131817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [61, 7, 16, 81, 23, 14], ⟨236, true, (105651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [61, 7, 16, 82, 61], ⟨369, false, (545889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [62, 8, 17, 83, 63, 42], ⟨146, false, (18139/50000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (18139/50000)⟩, ⟨369, false, (545889/1000000)⟩, ⟨236, true, (105651/500000)⟩, ⟨26, true, (131817/1000000)⟩, ⟨467, true, (27167/250000)⟩, ⟨347, true, (185823/500000)⟩, ⟨569, true, (200061/1000000)⟩, ⟨567, true, (7211/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 53, 81, 5, 16, 29, 88], ⟨17, true, (219499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 54, 82, 6, 18, 26, 87], ⟨127, true, (54229/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 35, 42, 36, 96, 94, 93], ⟨27, true, (109959/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 79, 44, 43, 88, 83, 82], ⟨457, true, (66017/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 80, 45, 44, 54, 47, 13], ⟨479, true, (227787/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 81, 46, 45, 88, 13], ⟨157, true, (146183/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 82, 47, 46, 26, 83, 12], ⟨579, true, (11563/62500)⟩⟩, ⟨.polynomial 43, [11, 83], ⟨134, true, (354259/500000)⟩⟩]
def state16 : List Endpoint := [⟨134, true, (354259/500000)⟩, ⟨579, true, (11563/62500)⟩, ⟨157, true, (146183/1000000)⟩, ⟨479, true, (227787/1000000)⟩, ⟨457, true, (66017/500000)⟩, ⟨27, true, (109959/1000000)⟩, ⟨127, true, (54229/250000)⟩, ⟨17, true, (219499/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨134, true, (354259/500000)⟩, ⟨579, true, (11563/62500)⟩, ⟨157, true, (146183/1000000)⟩, ⟨479, true, (227787/1000000)⟩, ⟨457, true, (66017/500000)⟩, ⟨27, true, (109959/1000000)⟩, ⟨127, true, (54229/250000)⟩, ⟨17, true, (219499/1000000)⟩, ⟨146, false, (18139/50000)⟩, ⟨369, false, (545889/1000000)⟩, ⟨236, true, (105651/500000)⟩, ⟨26, true, (131817/1000000)⟩, ⟨467, true, (27167/250000)⟩, ⟨567, true, (7211/50000)⟩, ⟨469, true, (185713/1000000)⟩, ⟨56, true, (15343/62500)⟩, ⟨267, true, (196009/1000000)⟩, ⟨247, true, (62641/250000)⟩, ⟨13, true, (200819/500000)⟩, ⟨123, true, (182403/500000)⟩, ⟨136, true, (414683/1000000)⟩, ⟨279, true, (8363/50000)⟩, ⟨79, true, (36737/200000)⟩, ⟨679, true, (28183/250000)⟩, ⟨357, true, (60603/250000)⟩, ⟨257, true, (127253/1000000)⟩, ⟨147, true, (85353/500000)⟩, ⟨47, true, (48393/250000)⟩, ⟨137, true, (149037/1000000)⟩, ⟨367, true, (86323/500000)⟩, ⟨149, true, (112361/1000000)⟩, ⟨139, true, (24959/200000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 21, 22, 24, 25, 27, 38, 39, 40, 42, 43, 44, 46, 48, 49, 51, 52, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [12, 23], ⟨349, true, (2913/4000)⟩⟩, ⟨.polynomial 62, [28, 8, 27], ⟨14, true, (583777/1000000)⟩⟩, ⟨.polynomial 63, [29, 24, 5], ⟨49, true, (151261/250000)⟩⟩, ⟨.polynomial 44, [62, 10, 5], ⟨15, true, (229341/500000)⟩⟩, ⟨.polynomial 45, [14, 61, 59], ⟨234, true, (198651/500000)⟩⟩, ⟨.polynomial 46, [22, 11, 31], ⟨124, true, (319093/500000)⟩⟩, ⟨.polynomial 64, [23, 27, 9], ⟨249, true, (645611/1000000)⟩⟩, ⟨.polynomial 47, [13, 23, 54], ⟨126, true, (20237/40000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (20237/40000)⟩, ⟨249, true, (645611/1000000)⟩, ⟨124, true, (319093/500000)⟩, ⟨234, true, (198651/500000)⟩, ⟨15, true, (229341/500000)⟩, ⟨49, true, (151261/250000)⟩, ⟨14, true, (583777/1000000)⟩, ⟨349, true, (2913/4000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 65, [63, 37, 20], ⟨347, true, (187157/500000)⟩⟩, ⟨.polynomial 66, [43, 61, 12], ⟨347, false, (100763/200000)⟩⟩, ⟨.polynomial 48, [34, 62, 11], ⟨359, true, (26021/50000)⟩⟩, ⟨.polynomial 67, [6, 42, 30, 10, 46], ⟨239, true, (359673/1000000)⟩⟩, ⟨.polynomial 68, [75, 26, 9, 69, 49], ⟨46, true, (101287/1000000)⟩⟩, ⟨.polynomial 69, [8, 62, 6, 69, 47], ⟨245, true, (263247/1000000)⟩⟩, ⟨.polynomial 8, [8, 69, 71, 14, 53], ⟨146, true, (37953/200000)⟩⟩, ⟨.polynomial 70, [70, 18, 14, 27, 5], ⟨469, true, (49781/250000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (49781/250000)⟩, ⟨146, true, (37953/200000)⟩, ⟨245, true, (263247/1000000)⟩, ⟨46, true, (101287/1000000)⟩, ⟨239, true, (359673/1000000)⟩, ⟨359, true, (26021/50000)⟩, ⟨347, false, (100763/200000)⟩, ⟨347, true, (187157/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [76, 67, 12, 72, 49], ⟨45, true, (270393/1000000)⟩⟩, ⟨.polynomial 12, [35, 47, 75, 17, 60], ⟨139, true, (1843/12500)⟩⟩, ⟨.polynomial 51, [18, 66, 0, 69, 51], ⟨149, true, (58323/500000)⟩⟩, ⟨.polynomial 52, [76, 39, 11, 74, 27], ⟨236, true, (236001/1000000)⟩⟩, ⟨.polynomial 17, [40, 79, 67, 80, 48, 35, 61], ⟨367, true, (190289/1000000)⟩⟩, ⟨.polynomial 18, [67, 81, 73, 17, 3, 80, 61], ⟨137, true, (16183/100000)⟩⟩, ⟨.polynomial 53, [17, 29, 22, 27, 41, 49, 60], ⟨37, true, (67237/250000)⟩⟩, ⟨.polynomial 71, [79, 30, 74, 0, 23, 82, 56], ⟨47, true, (111199/500000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (111199/500000)⟩, ⟨37, true, (67237/250000)⟩, ⟨137, true, (16183/100000)⟩, ⟨367, true, (190289/1000000)⟩, ⟨236, true, (236001/1000000)⟩, ⟨149, true, (58323/500000)⟩, ⟨139, true, (1843/12500)⟩, ⟨45, true, (270393/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 72, [50, 35, 31, 81, 0, 16, 67], ⟨267, true, (10321/50000)⟩⟩, ⟨.polynomial 54, [81, 17, 76, 5, 79, 82, 60], ⟨256, true, (125859/500000)⟩⟩, ⟨.polynomial 55, [9, 4, 30, 44, 85, 26, 59], ⟨47, true, (22563/100000)⟩⟩, ⟨.polynomial 73, [42, 5, 40, 45, 86, 47, 60], ⟨67, true, (188927/1000000)⟩⟩, ⟨.polynomial 74, [14, 6, 32, 47, 53, 28, 61], ⟨247, true, (250941/1000000)⟩⟩, ⟨.polynomial 75, [92, 49, 27, 9, 90, 84, 67], ⟨36, true, (24987/100000)⟩⟩, ⟨.polynomial 22, [15, 82, 77, 29, 42, 12, 39], ⟨147, true, (185747/1000000)⟩⟩, ⟨.polynomial 23, [93, 0, 90, 25, 36, 82, 74], ⟨257, true, (140037/1000000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (140037/1000000)⟩, ⟨147, true, (185747/1000000)⟩, ⟨36, true, (24987/100000)⟩, ⟨247, true, (250941/1000000)⟩, ⟨67, true, (188927/1000000)⟩, ⟨47, true, (22563/100000)⟩, ⟨256, true, (125859/500000)⟩, ⟨267, true, (10321/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨257, true, (140037/1000000)⟩, ⟨147, true, (185747/1000000)⟩, ⟨36, true, (24987/100000)⟩, ⟨247, true, (250941/1000000)⟩, ⟨67, true, (188927/1000000)⟩, ⟨47, true, (22563/100000)⟩, ⟨256, true, (125859/500000)⟩, ⟨267, true, (10321/50000)⟩, ⟨37, true, (67237/250000)⟩, ⟨137, true, (16183/100000)⟩, ⟨367, true, (190289/1000000)⟩, ⟨236, true, (236001/1000000)⟩, ⟨149, true, (58323/500000)⟩, ⟨139, true, (1843/12500)⟩, ⟨469, true, (49781/250000)⟩, ⟨46, true, (101287/1000000)⟩, ⟨239, true, (359673/1000000)⟩, ⟨359, true, (26021/50000)⟩, ⟨347, false, (100763/200000)⟩, ⟨347, true, (187157/500000)⟩, ⟨124, true, (319093/500000)⟩, ⟨234, true, (198651/500000)⟩, ⟨15, true, (229341/500000)⟩, ⟨349, true, (2913/4000)⟩, ⟨134, true, (354259/500000)⟩, ⟨579, true, (11563/62500)⟩, ⟨479, true, (227787/1000000)⟩, ⟨457, true, (66017/500000)⟩, ⟨127, true, (54229/250000)⟩, ⟨17, true, (219499/1000000)⟩, ⟨26, true, (131817/1000000)⟩, ⟨567, true, (7211/50000)⟩, ⟨13, true, (200819/500000)⟩, ⟨123, true, (182403/500000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 26, 27, 28, 31, 32, 33, 35, 36, 38, 39, 43, 45, 50, 51, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [59, 1, 58, 24, 8, 51, 43], ⟨357, true, (132701/500000)⟩⟩, ⟨.polynomial 57, [56, 47, 50, 10, 18, 2, 37], ⟨157, true, (33389/200000)⟩⟩, ⟨.polynomial 76, [50, 12, 15, 33, 19, 49, 37], ⟨679, true, (30291/250000)⟩⟩, ⟨.polynomial 28, [62, 49, 25, 55, 35, 28, 38], ⟨79, true, (116089/500000)⟩⟩, ⟨.polynomial 29, [25, 50, 24, 56, 37, 30, 41], ⟨279, true, (204677/1000000)⟩⟩, ⟨.polynomial 30, [7, 20, 59], ⟨34, true, (444157/1000000)⟩⟩, ⟨.polynomial 31, [11, 35, 7], ⟨14, true, (157719/250000)⟩⟩, ⟨.polynomial 31, [50, 12, 8], ⟨17, false, (85403/250000)⟩⟩]
def state21 : List Endpoint := [⟨17, false, (85403/250000)⟩, ⟨14, true, (157719/250000)⟩, ⟨34, true, (444157/1000000)⟩, ⟨279, true, (204677/1000000)⟩, ⟨79, true, (116089/500000)⟩, ⟨679, true, (30291/250000)⟩, ⟨157, true, (33389/200000)⟩, ⟨357, true, (132701/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [66, 37, 6], ⟨15, true, (119861/250000)⟩⟩, ⟨.polynomial 33, [67, 5, 34], ⟨59, true, (255093/500000)⟩⟩, ⟨.polynomial 77, [14, 6, 7], ⟨69, true, (542269/1000000)⟩⟩, ⟨.polynomial 34, [22, 67, 65], ⟨234, true, (422001/1000000)⟩⟩, ⟨.polynomial 58, [15, 40, 13], ⟨124, true, (163401/250000)⟩⟩, ⟨.polynomial 60, [13, 41, 11], ⟨125, true, (261949/500000)⟩⟩, ⟨.polynomial 35, [14, 9, 39], ⟨259, true, (264861/500000)⟩⟩, ⟨.polynomial 61, [22, 10, 12], ⟨269, true, (532261/1000000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (532261/1000000)⟩, ⟨259, true, (264861/500000)⟩, ⟨125, true, (261949/500000)⟩, ⟨124, true, (163401/250000)⟩, ⟨234, true, (422001/1000000)⟩, ⟨69, true, (542269/1000000)⟩, ⟨59, true, (255093/500000)⟩, ⟨15, true, (119861/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 78, [35, 25, 17], ⟨134, true, (721891/1000000)⟩⟩, ⟨.polynomial 79, [71, 53, 31], ⟨369, false, (266239/500000)⟩⟩, ⟨.polynomial 80, [17, 27, 16], ⟨135, true, (594177/1000000)⟩⟩, ⟨.polynomial 36, [18, 71, 44], ⟨359, true, (54341/100000)⟩⟩, ⟨.polynomial 37, [29, 30, 67], ⟨136, true, (445119/1000000)⟩⟩, ⟨.polynomial 38, [31, 73, 18], ⟨369, true, (404453/1000000)⟩⟩, ⟨.polynomial 40, [10], ⟨123, true, (422001/1000000)⟩⟩, ⟨.polynomial 41, [14], ⟨13, true, (119861/250000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (119861/250000)⟩, ⟨123, true, (422001/1000000)⟩, ⟨369, true, (404453/1000000)⟩, ⟨136, true, (445119/1000000)⟩, ⟨359, true, (54341/100000)⟩, ⟨135, true, (594177/1000000)⟩, ⟨369, false, (266239/500000)⟩, ⟨134, true, (721891/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [67, 25, 53, 29, 14, 73, 72], ⟨579, true, (195911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 0, 21, 83, 55, 31, 9], ⟨267, true, (28803/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [66, 80, 82, 37, 3, 63], ⟨136, false, (285007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [67, 81, 83, 38, 14, 10], ⟨146, true, (96911/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [68, 82, 84, 39, 14, 9, 79], ⟨156, true, (30781/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 83, 85, 40, 29, 28, 56], ⟨567, true, (75977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [70, 84, 86, 41, 15, 10, 79], ⟨569, true, (109003/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [69, 6, 26, 31, 19, 86, 54], ⟨347, true, (79951/200000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (79951/200000)⟩, ⟨569, true, (109003/500000)⟩, ⟨567, true, (75977/500000)⟩, ⟨156, true, (30781/125000)⟩, ⟨146, true, (96911/500000)⟩, ⟨136, false, (285007/500000)⟩, ⟨267, true, (28803/125000)⟩, ⟨579, true, (195911/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [70, 7, 27, 32, 88, 82, 46], ⟨467, true, (3523/31250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [67, 80, 7, 61, 10, 6], ⟨137, false, (260521/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,9, false⟩, [68, 81, 8, 62, 50, 47, 16], ⟨379, false, (50197/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [72, 7, 14, 89, 29, 11], ⟨36, true, (17277/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [73, 8, 15, 90, 24, 13], ⟨236, true, (51817/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, false⟩, [55, 4, 47, 91, 74, 3], ⟨136, false, (566663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, false⟩, [56, 5, 48, 92, 74, 3], ⟨369, false, (262467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [57, 6, 49, 93, 62, 65], ⟨469, true, (51251/250000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (51251/250000)⟩, ⟨369, false, (262467/500000)⟩, ⟨136, false, (566663/1000000)⟩, ⟨236, true, (51817/200000)⟩, ⟨36, true, (17277/62500)⟩, ⟨379, false, (50197/250000)⟩, ⟨137, false, (260521/1000000)⟩, ⟨467, true, (3523/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨469, true, (51251/250000)⟩, ⟨369, false, (262467/500000)⟩, ⟨136, false, (566663/1000000)⟩, ⟨236, true, (51817/200000)⟩, ⟨36, true, (17277/62500)⟩, ⟨467, true, (3523/31250)⟩, ⟨347, true, (79951/200000)⟩, ⟨569, true, (109003/500000)⟩, ⟨567, true, (75977/500000)⟩, ⟨156, true, (30781/125000)⟩, ⟨13, true, (119861/250000)⟩, ⟨123, true, (422001/1000000)⟩, ⟨369, true, (404453/1000000)⟩, ⟨136, true, (445119/1000000)⟩, ⟨359, true, (54341/100000)⟩, ⟨135, true, (594177/1000000)⟩, ⟨69, true, (542269/1000000)⟩, ⟨17, false, (85403/250000)⟩, ⟨14, true, (157719/250000)⟩, ⟨79, true, (116089/500000)⟩, ⟨679, true, (30291/250000)⟩, ⟨357, true, (132701/500000)⟩, ⟨147, true, (185747/1000000)⟩, ⟨67, true, (188927/1000000)⟩, ⟨47, true, (22563/100000)⟩, ⟨137, true, (16183/100000)⟩, ⟨367, true, (190289/1000000)⟩, ⟨149, true, (58323/500000)⟩, ⟨139, true, (1843/12500)⟩, ⟨46, true, (101287/1000000)⟩, ⟨349, true, (2913/4000)⟩, ⟨479, true, (227787/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 29, 32, 33, 36, 37, 39, 41, 44, 45, 49, 50, 52, 53, 55, 63, 66, 75, 76, 77, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [33, 0, 12, 47, 34, 27], ⟨146, false, (334581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 32, 46, 7, 11, 19, 51], ⟨17, true, (260413/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [4, 43, 28, 27, 41, 40], ⟨37, false, (262557/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [5, 44, 29, 28, 35, 49], ⟨357, false, (74041/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [6, 45, 30, 29, 34, 31, 4], ⟨479, true, (48451/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 46, 31, 30, 20, 14], ⟨157, true, (1049/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 47, 32, 31, 20, 48, 13], ⟨579, true, (10131/50000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [8, 27, 52, 33, 55, 51, 50], ⟨457, true, (33983/250000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (33983/250000)⟩, ⟨579, true, (10131/50000)⟩, ⟨157, true, (1049/6250)⟩, ⟨479, true, (48451/200000)⟩, ⟨357, false, (74041/200000)⟩, ⟨37, false, (262557/500000)⟩, ⟨17, true, (260413/1000000)⟩, ⟨146, false, (334581/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [13, 28], ⟨349, true, (2963/4000)⟩⟩, ⟨.polynomial 81, [13, 38, 56], ⟨34, true, (470719/1000000)⟩⟩, ⟨.polynomial 62, [34, 8, 32], ⟨14, true, (67179/100000)⟩⟩, ⟨.polynomial 62, [48, 35, 9], ⟨147, false, (133473/500000)⟩⟩, ⟨.polynomial 63, [36, 31, 7], ⟨49, true, (700063/1000000)⟩⟩, ⟨.polynomial 44, [64, 11, 7], ⟨15, true, (521253/1000000)⟩⟩, ⟨.polynomial 82, [65, 33, 7], ⟨59, true, (263899/500000)⟩⟩, ⟨.polynomial 83, [13, 38, 56], ⟨16, true, (27117/50000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (27117/50000)⟩, ⟨59, true, (263899/500000)⟩, ⟨15, true, (521253/1000000)⟩, ⟨49, true, (700063/1000000)⟩, ⟨147, false, (133473/500000)⟩, ⟨14, true, (67179/100000)⟩, ⟨34, true, (470719/1000000)⟩, ⟨349, true, (2963/4000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [19, 65, 63], ⟨234, true, (89017/200000)⟩⟩, ⟨.polynomial 84, [23, 42, 39], ⟨134, true, (186833/250000)⟩⟩, ⟨.polynomial 66, [51, 63, 13], ⟨347, false, (489347/1000000)⟩⟩, ⟨.polynomial 48, [40, 64, 12], ⟨359, true, (280511/500000)⟩⟩, ⟨.polynomial 85, [10, 70, 30, 7, 57], ⟨39, true, (251941/500000)⟩⟩, ⟨.polynomial 67, [4, 49, 32, 12, 55], ⟨239, true, (86303/200000)⟩⟩, ⟨.polynomial 86, [76, 13, 9, 5, 57], ⟨34, true, (50343/100000)⟩⟩, ⟨.polynomial 68, [77, 23, 10, 72, 58], ⟨46, true, (115221/1000000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (115221/1000000)⟩, ⟨34, true, (50343/100000)⟩, ⟨239, true, (86303/200000)⟩, ⟨39, true, (251941/500000)⟩, ⟨359, true, (280511/500000)⟩, ⟨347, false, (489347/1000000)⟩, ⟨134, true, (186833/250000)⟩, ⟨234, true, (89017/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [72, 51, 6, 67, 57], ⟨145, true, (15469/125000)⟩⟩, ⟨.polynomial 88, [7, 30, 72, 47, 6], ⟨146, true, (207471/1000000)⟩⟩, ⟨.polynomial 50, [78, 1, 12, 74, 58], ⟨45, true, (29479/100000)⟩⟩, ⟨.polynomial 89, [37, 67, 77, 52, 44], ⟨139, true, (174579/1000000)⟩⟩, ⟨.polynomial 51, [10, 70, 0, 3, 60], ⟨149, true, (126361/1000000)⟩⟩, ⟨.polynomial 90, [5, 42, 13, 76, 28], ⟨36, true, (76009/250000)⟩⟩, ⟨.polynomial 91, [70, 7, 75, 19, 2, 54, 66], ⟨137, true, (36047/200000)⟩⟩, ⟨.polynomial 92, [14, 16, 22, 84, 9, 4, 66], ⟨35, true, (140271/250000)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (140271/250000)⟩, ⟨137, true, (36047/200000)⟩, ⟨36, true, (76009/250000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨139, true, (174579/1000000)⟩, ⟨45, true, (29479/100000)⟩, ⟨146, true, (207471/1000000)⟩, ⟨145, true, (15469/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨35, true, (140271/250000)⟩, ⟨137, true, (36047/200000)⟩, ⟨36, true, (76009/250000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨139, true, (174579/1000000)⟩, ⟨45, true, (29479/100000)⟩, ⟨146, true, (207471/1000000)⟩, ⟨46, true, (115221/1000000)⟩, ⟨34, true, (50343/100000)⟩, ⟨39, true, (251941/500000)⟩, ⟨359, true, (280511/500000)⟩, ⟨134, true, (186833/250000)⟩, ⟨16, true, (27117/50000)⟩, ⟨59, true, (263899/500000)⟩, ⟨15, true, (521253/1000000)⟩, ⟨49, true, (700063/1000000)⟩, ⟨147, false, (133473/500000)⟩, ⟨349, true, (2963/4000)⟩, ⟨457, true, (33983/250000)⟩, ⟨357, false, (74041/200000)⟩, ⟨37, false, (262557/500000)⟩, ⟨369, false, (262467/500000)⟩, ⟨467, true, (3523/31250)⟩, ⟨347, true, (79951/200000)⟩, ⟨567, true, (75977/500000)⟩, ⟨156, true, (30781/125000)⟩, ⟨13, true, (119861/250000)⟩, ⟨136, true, (445119/1000000)⟩, ⟨69, true, (542269/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 17, 18, 19, 20, 23, 24, 28, 29, 33, 37, 38, 40, 41, 42, 45, 48, 64, 65, 68, 69, 72, 73, 74, 75, 77, 79, 80, 82, 83] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 93, [39, 28, 36, 2, 10, 7, 30], ⟨56, true, (59231/200000)⟩⟩, ⟨.polynomial 55, [6, 2, 19, 27, 42, 12, 30], ⟨47, true, (130239/500000)⟩⟩, ⟨.polynomial 73, [1, 3, 26, 28, 43, 29, 31], ⟨67, true, (58123/250000)⟩⟩, ⟨.polynomial 94, [15, 40, 37, 12, 0, 7, 24], ⟨17, true, (131337/500000)⟩⟩, ⟨.polynomial 22, [10, 41, 38, 21, 26, 8, 25], ⟨147, true, (51371/250000)⟩⟩, ⟨.polynomial 95, [30, 42, 39, 15, 29, 9, 26], ⟨157, true, (38711/200000)⟩⟩, ⟨.polynomial 96, [41, 29, 10, 24, 16, 1, 35], ⟨479, true, (244367/1000000)⟩⟩, ⟨.polynomial 97, [39, 26, 18, 48, 33, 25, 1], ⟨34, false, (744421/1000000)⟩⟩]
def state30 : List Endpoint := [⟨34, false, (744421/1000000)⟩, ⟨479, true, (244367/1000000)⟩, ⟨157, true, (38711/200000)⟩, ⟨147, true, (51371/250000)⟩, ⟨17, true, (131337/500000)⟩, ⟨67, true, (58123/250000)⟩, ⟨47, true, (130239/500000)⟩, ⟨56, true, (59231/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 98, [3, 21, 4, 44, 6, 43, 40], ⟨579, true, (52161/250000)⟩⟩, ⟨.polynomial 99, [17, 43, 47, 5, 16, 10, 25], ⟨36, true, (344693/1000000)⟩⟩, ⟨.polynomial 100, [13, 7, 50, 32, 25, 44, 42], ⟨679, true, (69701/500000)⟩⟩, ⟨.polynomial 28, [11, 44, 25, 48, 37, 2, 40], ⟨79, true, (5567/20000)⟩⟩, ⟨.polynomial 31, [10, 8, 7], ⟨14, true, (182159/250000)⟩⟩, ⟨.polynomial 31, [45, 11, 8], ⟨17, false, (287027/1000000)⟩⟩, ⟨.polynomial 101, [12, 2, 7], ⟨49, true, (156639/200000)⟩⟩, ⟨.polynomial 101, [13, 46, 3], ⟨479, false, (2289/8000)⟩⟩]
def state31 : List Endpoint := [⟨479, false, (2289/8000)⟩, ⟨49, true, (156639/200000)⟩, ⟨17, false, (287027/1000000)⟩, ⟨14, true, (182159/250000)⟩, ⟨79, true, (5567/20000)⟩, ⟨679, true, (69701/500000)⟩, ⟨36, true, (344693/1000000)⟩, ⟨579, true, (52161/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨479, false, (2289/8000)⟩, ⟨49, true, (156639/200000)⟩, ⟨17, false, (287027/1000000)⟩, ⟨14, true, (182159/250000)⟩, ⟨79, true, (5567/20000)⟩, ⟨679, true, (69701/500000)⟩, ⟨36, true, (344693/1000000)⟩, ⟨34, false, (744421/1000000)⟩, ⟨147, true, (51371/250000)⟩, ⟨17, true, (131337/500000)⟩, ⟨67, true, (58123/250000)⟩, ⟨47, true, (130239/500000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨46, true, (115221/1000000)⟩, ⟨37, false, (262557/500000)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 19, 23, 36, 47, 48, 49, 50, 53, 54, 56] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [10, 4, 5], ⟨69, true, (162561/250000)⟩⟩, ⟨.polynomial 102, [3, 15], ⟨13, false, (589751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [9, 22, 15, 8, 0, 18], ⟨16, false, (633653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, false⟩, [10, 23, 16, 9, 7, 22, 3], ⟨679, false, (6277/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [20, 12, 13, 15, 5, 16], ⟨479, true, (128719/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,1, true⟩, [20, 0, 9, 16, 8, 26], ⟨17, true, (17201/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,6, false⟩, [21, 1, 10, 17, 19, 5], ⟨67, true, (24419/100000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (24419/100000)⟩, ⟨17, true, (17201/62500)⟩, ⟨479, true, (128719/500000)⟩, ⟨679, false, (6277/40000)⟩, ⟨16, false, (633653/1000000)⟩, ⟨13, false, (589751/1000000)⟩, ⟨69, true, (162561/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨16, false, (633653/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨67, true, (24419/100000)⟩, ⟨17, true, (17201/62500)⟩, ⟨79, true, (5567/20000)⟩, ⟨179, true, (93/1000)⟩, ⟨679, false, (6277/40000)⟩]
def zeroTest : BaryTest := ⟨(0,6,1),7,7,9,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-82950549/25346120000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate32 (⟨16, false, (633653/1000000)⟩) (by decide +kernel), hstate32 (⟨167, true, (93/1000)⟩) (by decide +kernel), hstate32 (⟨67, true, (24419/100000)⟩) (by decide +kernel), hstate32 (⟨17, true, (17201/62500)⟩) (by decide +kernel), hstate32 (⟨79, true, (5567/20000)⟩) (by decide +kernel), hstate32 (⟨179, true, (93/1000)⟩) (by decide +kernel), hstate32 (⟨679, false, (6277/40000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmpmp
