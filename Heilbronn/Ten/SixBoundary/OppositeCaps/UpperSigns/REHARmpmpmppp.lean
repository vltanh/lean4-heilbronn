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

/-! The scalar contradiction of the RE/HA route Rmpmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmppp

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

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨159, false, (86784453/251000000)⟩, ⟨136, false, (1013386350526607/1575025000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (16414027662493/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨249, true, (898001379/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (86784453/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((86784453/251000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,1) true (5195070373/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5195070373/6300100000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (898001379/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-898001379/3150050000))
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
    floor_seed hs (2,4,5) true (1105029627/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1105029627/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (1,[156, 234]), (-1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (1,[469, 235]), (-1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 9 3 4 1 6
def clause : Clause := [[(1,[134, 569]), (-1,[146, 359]), (-1,[136, 459]), (-1,[346, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (1,[257, 16]), (-1,[57, 126]), (-1,[27, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (1,[679, 15]), (-1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (6,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,4,1,6⟩
def clause : Clause := [[(1,[45, 156]), (-1,[15, 456]), (-1,[56, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 2 3 5 6
def clause : Clause := [[(-1,[235, 167]), (-1,[356, 127]), (-1,[256, 137]), (1,[236, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 6 0 2 3 1
def clause : Clause := [[(-1,[23, 146]), (1,[123, 46]), (-1,[13, 246]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(-1,[235, 137]), (-1,[123, 357]), (1,[237, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.1
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 43, 38], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [4, 41, 39], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [5, 39, 28], ⟨357, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [73, 65, 70, 67, 21], ⟨13, true, (29201/250000)⟩⟩, ⟨.polynomial 4, [74, 48, 0, 59, 21], ⟨123, true, (14693/125000)⟩⟩, ⟨.polynomial 5, [69, 43, 1, 45, 8], ⟨36, true, (2891/15625)⟩⟩, ⟨.polynomial 6, [51, 44, 50, 46, 9], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [58, 0, 57, 51, 17], ⟨146, true, (47587/250000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (47587/250000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (2891/15625)⟩, ⟨123, true, (14693/125000)⟩, ⟨13, true, (29201/250000)⟩, ⟨357, false, (138099/200000)⟩, ⟨156, false, (100899/200000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 30, 45, 0, 9], ⟨147, true, (5113/40000)⟩⟩, ⟨.polynomial 9, [59, 47, 57, 2, 8], ⟨236, true, (14237/125000)⟩⟩, ⟨.polynomial 10, [3, 78, 60, 74, 0, 73, 20], ⟨56, true, (34087/250000)⟩⟩, ⟨.polynomial 11, [49, 72, 33, 75, 48, 0, 22], ⟨367, true, (134947/1000000)⟩⟩, ⟨.polynomial 12, [66, 71, 53, 77, 7, 73, 18], ⟨37, true, (122993/1000000)⟩⟩, ⟨.polynomial 13, [77, 63, 53, 82, 7, 65, 23], ⟨56, true, (75129/500000)⟩⟩, ⟨.polynomial 14, [55, 64, 52, 66, 54, 65, 24], ⟨156, true, (248147/1000000)⟩⟩, ⟨.polynomial 14, [56, 65, 53, 67, 55, 66, 13], ⟨234, true, (324631/1000000)⟩⟩]
def state1 : List Endpoint := [⟨234, true, (324631/1000000)⟩, ⟨156, true, (248147/1000000)⟩, ⟨56, true, (75129/500000)⟩, ⟨37, true, (122993/1000000)⟩, ⟨367, true, (134947/1000000)⟩, ⟨56, true, (34087/250000)⟩, ⟨236, true, (14237/125000)⟩, ⟨147, true, (5113/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 56, 64, 61, 66, 57, 25], ⟨146, true, (3098/15625)⟩⟩, ⟨.polynomial 16, [67, 56, 64, 62, 66, 57, 26], ⟨469, true, (115429/1000000)⟩⟩, ⟨.polynomial 17, [70, 56, 51, 13, 68, 59, 22], ⟨256, true, (7097/50000)⟩⟩, ⟨.polynomial 18, [87, 10, 80, 70, 84, 53, 32], ⟨257, true, (22353/200000)⟩⟩, ⟨.polynomial 19, [90, 53, 84, 70, 88, 13, 29], ⟨46, true, (4189/40000)⟩⟩, ⟨.polynomial 20, [4, 60, 59, 52, 14, 46, 25], ⟨569, true, (1047/10000)⟩⟩, ⟨.polynomial 21, [86, 44, 62, 81, 8, 59, 36], ⟨157, true, (25771/200000)⟩⟩, ⟨.polynomial 22, [68, 45, 57, 11, 64, 52, 27], ⟨567, true, (26439/250000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (26439/250000)⟩, ⟨157, true, (25771/200000)⟩, ⟨569, true, (1047/10000)⟩, ⟨46, true, (4189/40000)⟩, ⟨257, true, (22353/200000)⟩, ⟨256, true, (7097/50000)⟩, ⟨469, true, (115429/1000000)⟩, ⟨146, true, (3098/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [88, 44, 85, 60, 11, 48, 21], ⟨68, true, (20427/200000)⟩⟩, ⟨.polynomial 24, [4, 0, 53], ⟨48, true, (14993/50000)⟩⟩, ⟨.polynomial 25, [87, 85, 3], ⟨15, true, (62971/200000)⟩⟩, ⟨.polynomial 26, [17, 8, 67], ⟨235, true, (87209/250000)⟩⟩, ⟨.polynomial 27, [8, 74, 51], ⟨259, true, (59553/200000)⟩⟩, ⟨.polynomial 28, [22, 17, 58], ⟨347, true, (340897/1000000)⟩⟩, ⟨.polynomial 29, [23, 65, 12], ⟨349, true, (321379/1000000)⟩⟩, ⟨.polynomial 30, [34, 71, 16], ⟨136, false, (133837/250000)⟩⟩]
def state3 : List Endpoint := [⟨136, false, (133837/250000)⟩, ⟨349, true, (321379/1000000)⟩, ⟨347, true, (340897/1000000)⟩, ⟨259, true, (59553/200000)⟩, ⟨235, true, (87209/250000)⟩, ⟨15, true, (62971/200000)⟩, ⟨48, true, (14993/50000)⟩, ⟨68, true, (20427/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [72, 20, 8], ⟨357, true, (333703/1000000)⟩⟩, ⟨.polynomial 32, [73, 68, 11], ⟨359, true, (2907/10000)⟩⟩, ⟨.polynomial 33, [71, 22, 56], ⟨136, true, (320947/1000000)⟩⟩, ⟨.polynomial 34, [19], ⟨123, true, (324631/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨13, true, (62971/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [54, 30, 16, 31, 97, 3, 68], ⟨569, true, (143479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [54, 78, 24, 32, 53, 49], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 79, 25, 33, 13, 81, 71], ⟨468, true, (28737/250000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (28737/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨569, true, (143479/1000000)⟩, ⟨13, true, (62971/200000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨136, true, (320947/1000000)⟩, ⟨359, true, (2907/10000)⟩, ⟨357, true, (333703/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (28737/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨569, true, (143479/1000000)⟩, ⟨13, true, (62971/200000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨136, true, (320947/1000000)⟩, ⟨359, true, (2907/10000)⟩, ⟨357, true, (333703/1000000)⟩, ⟨136, false, (133837/250000)⟩, ⟨349, true, (321379/1000000)⟩, ⟨347, true, (340897/1000000)⟩, ⟨259, true, (59553/200000)⟩, ⟨235, true, (87209/250000)⟩, ⟨15, true, (62971/200000)⟩, ⟨68, true, (20427/200000)⟩, ⟨157, true, (25771/200000)⟩, ⟨46, true, (4189/40000)⟩, ⟨257, true, (22353/200000)⟩, ⟨256, true, (7097/50000)⟩, ⟨469, true, (115429/1000000)⟩, ⟨146, true, (3098/15625)⟩, ⟨234, true, (324631/1000000)⟩, ⟨156, true, (248147/1000000)⟩, ⟨367, true, (134947/1000000)⟩, ⟨147, true, (5113/40000)⟩, ⟨346, true, (2259/20000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 28, 31, 33, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 59, 60, 61, 62, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 84, 85, 86, 88, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [37, 0, 14, 16, 77, 21, 64], ⟨236, true, (62209/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [37, 16, 69, 71, 77, 64, 63], ⟨247, true, (113319/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 17, 70, 72, 75, 20, 62], ⟨267, true, (25221/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 18, 71, 73, 19, 53, 23], ⟨467, true, (110123/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [5, 48, 70, 72, 75, 55, 54], ⟨457, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [6, 49, 71, 73, 74, 50, 7], ⟨579, true, (130277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 31, 67, 5, 81, 78, 77], ⟨56, true, (112927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [42, 32, 68, 6, 24, 14, 2], ⟨567, true, (28437/200000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (28437/200000)⟩, ⟨56, true, (112927/500000)⟩, ⟨579, true, (130277/1000000)⟩, ⟨457, true, (4421/40000)⟩, ⟨467, true, (110123/1000000)⟩, ⟨267, true, (25221/200000)⟩, ⟨247, true, (113319/500000)⟩, ⟨236, true, (62209/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [43, 33, 69, 7, 19, 14, 56], ⟨569, true, (155901/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [39, 3, 68, 26, 83, 22, 76], ⟨17, true, (301/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [39, 30, 15, 35, 87, 86, 84], ⟨26, true, (123043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [40, 35, 65, 21, 88, 87, 85], ⟨27, true, (20341/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [41, 36, 66, 22, 70, 40], ⟨357, false, (128513/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 35, 18, 68, 85, 16], ⟨36, true, (231993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [42, 36, 19, 69, 26, 18], ⟨236, true, (81089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [43, 37, 20, 70, 73, 72], ⟨346, true, (5943/50000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (5943/50000)⟩, ⟨236, true, (81089/500000)⟩, ⟨36, true, (231993/1000000)⟩, ⟨357, false, (128513/200000)⟩, ⟨27, true, (20341/200000)⟩, ⟨26, true, (123043/1000000)⟩, ⟨17, true, (301/2500)⟩, ⟨569, true, (155901/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 8, 39, 71, 72, 65, 62], ⟨468, true, (1499/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [25, 61, 40, 71, 21, 77], ⟨127, true, (52431/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [26, 62, 41, 72, 75, 38], ⟨147, true, (38751/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [27, 63, 42, 73, 28, 66, 38], ⟨479, true, (13657/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [28, 64, 43, 74, 26, 65, 11], ⟨579, true, (138271/1000000)⟩⟩, ⟨.polynomial 36, [17, 65], ⟨134, true, (709973/1000000)⟩⟩, ⟨.polynomial 37, [14, 66], ⟨135, true, (148407/200000)⟩⟩, ⟨.polynomial 38, [9, 16, 78], ⟨35, true, (550847/1000000)⟩⟩]
def state7 : List Endpoint := [⟨35, true, (550847/1000000)⟩, ⟨135, true, (148407/200000)⟩, ⟨134, true, (709973/1000000)⟩, ⟨579, true, (138271/1000000)⟩, ⟨479, true, (13657/100000)⟩, ⟨147, true, (38751/250000)⟩, ⟨127, true, (52431/500000)⟩, ⟨468, true, (1499/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨35, true, (550847/1000000)⟩, ⟨135, true, (148407/200000)⟩, ⟨134, true, (709973/1000000)⟩, ⟨579, true, (138271/1000000)⟩, ⟨479, true, (13657/100000)⟩, ⟨147, true, (38751/250000)⟩, ⟨127, true, (52431/500000)⟩, ⟨468, true, (1499/12500)⟩, ⟨346, true, (5943/50000)⟩, ⟨236, true, (81089/500000)⟩, ⟨27, true, (20341/200000)⟩, ⟨26, true, (123043/1000000)⟩, ⟨17, true, (301/2500)⟩, ⟨569, true, (155901/1000000)⟩, ⟨567, true, (28437/200000)⟩, ⟨56, true, (112927/500000)⟩, ⟨457, true, (4421/40000)⟩, ⟨467, true, (110123/1000000)⟩, ⟨267, true, (25221/200000)⟩, ⟨247, true, (113319/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨13, true, (62971/200000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨136, true, (320947/1000000)⟩, ⟨136, false, (133837/250000)⟩, ⟨156, true, (248147/1000000)⟩, ⟨367, true, (134947/1000000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27, 28, 29, 32, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 89, 91, 94, 95, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [62, 60, 3], ⟨59, true, (324271/1000000)⟩⟩, ⟨.polynomial 40, [10, 58, 9], ⟨234, true, (187019/500000)⟩⟩, ⟨.polynomial 41, [21, 58, 6], ⟨249, true, (28513/62500)⟩⟩, ⟨.polynomial 42, [9, 21, 47], ⟨126, true, (323967/1000000)⟩⟩, ⟨.polynomial 43, [22, 60, 45], ⟨269, true, (62421/200000)⟩⟩, ⟨.polynomial 44, [58, 31, 19], ⟨357, true, (92533/250000)⟩⟩, ⟨.polynomial 45, [59, 56, 19], ⟨359, true, (341901/1000000)⟩⟩, ⟨.polynomial 46, [24, 14, 49], ⟨478, true, (323043/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (323043/1000000)⟩, ⟨359, true, (341901/1000000)⟩, ⟨357, true, (92533/250000)⟩, ⟨269, true, (62421/200000)⟩, ⟨126, true, (323967/1000000)⟩, ⟨249, true, (28513/62500)⟩, ⟨234, true, (187019/500000)⟩, ⟨59, true, (324271/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [8, 31, 29, 61, 37], ⟨36, true, (235111/1000000)⟩⟩, ⟨.polynomial 47, [9, 61, 30, 3, 38], ⟨37, true, (95703/500000)⟩⟩, ⟨.polynomial 48, [8, 33, 32, 18, 40], ⟨236, true, (22623/125000)⟩⟩, ⟨.polynomial 6, [66, 34, 13, 64, 40], ⟨346, true, (24111/200000)⟩⟩, ⟨.polynomial 49, [33, 57, 73, 13, 49], ⟨139, true, (148927/1000000)⟩⟩, ⟨.polynomial 50, [35, 18, 71, 65, 43], ⟨127, true, (114793/1000000)⟩⟩, ⟨.polynomial 51, [16, 59, 1, 63, 43], ⟨149, true, (24079/250000)⟩⟩, ⟨.polynomial 52, [16, 59, 67, 40, 39], ⟨157, true, (172013/1000000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (172013/1000000)⟩, ⟨149, true, (24079/250000)⟩, ⟨127, true, (114793/1000000)⟩, ⟨139, true, (148927/1000000)⟩, ⟨346, true, (24111/200000)⟩, ⟨236, true, (22623/125000)⟩, ⟨37, true, (95703/500000)⟩, ⟨36, true, (235111/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [39, 78, 60, 16, 68, 31, 53], ⟨367, true, (154671/1000000)⟩⟩, ⟨.polynomial 14, [18, 74, 40, 76, 70, 75, 53], ⟨156, true, (16629/62500)⟩⟩, ⟨.polynomial 53, [84, 71, 75, 18, 29, 73, 53], ⟨46, true, (21967/200000)⟩⟩, ⟨.polynomial 15, [77, 72, 15, 74, 76, 20, 54], ⟨146, true, (10579/50000)⟩⟩, ⟨.polynomial 16, [77, 13, 15, 75, 17, 73, 55], ⟨469, true, (37441/250000)⟩⟩, ⟨.polynomial 54, [84, 73, 37, 42, 83, 23, 50], ⟨47, true, (133461/1000000)⟩⟩, ⟨.polynomial 55, [37, 74, 36, 43, 84, 45, 51], ⟨67, true, (109093/1000000)⟩⟩, ⟨.polynomial 17, [82, 46, 71, 45, 80, 24, 53], ⟨256, true, (44351/250000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (44351/250000)⟩, ⟨67, true, (109093/1000000)⟩, ⟨47, true, (133461/1000000)⟩, ⟨469, true, (37441/250000)⟩, ⟨146, true, (10579/50000)⟩, ⟨46, true, (21967/200000)⟩, ⟨156, true, (16629/62500)⟩, ⟨367, true, (154671/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [81, 76, 41, 46, 43, 47, 54], ⟨267, true, (66821/500000)⟩⟩, ⟨.polynomial 57, [90, 69, 87, 21, 35, 7, 45], ⟨257, true, (12453/100000)⟩⟩, ⟨.polynomial 58, [17, 41, 79], ⟨35, true, (110793/200000)⟩⟩, ⟨.polynomial 25, [89, 39, 11], ⟨15, true, (385413/1000000)⟩⟩, ⟨.polynomial 59, [17, 85, 16], ⟨234, true, (394539/1000000)⟩⟩, ⟨.polynomial 26, [18, 5, 82], ⟨235, true, (112847/250000)⟩⟩, ⟨.polynomial 27, [4, 86, 33], ⟨259, true, (355801/1000000)⟩⟩, ⟨.polynomial 60, [17, 6, 75], ⟨126, true, (68287/200000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (68287/200000)⟩, ⟨259, true, (355801/1000000)⟩, ⟨235, true, (112847/250000)⟩, ⟨234, true, (394539/1000000)⟩, ⟨15, true, (385413/1000000)⟩, ⟨35, true, (110793/200000)⟩, ⟨257, true, (12453/100000)⟩, ⟨267, true, (66821/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [20, 82, 11], ⟨349, true, (363319/1000000)⟩⟩, ⟨.polynomial 61, [62, 85, 17], ⟨357, false, (305741/500000)⟩⟩, ⟨.polynomial 31, [87, 17, 48], ⟨357, true, (12183/31250)⟩⟩, ⟨.polynomial 33, [87, 18, 79], ⟨136, true, (340671/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (394539/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨13, true, (385413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [78, 26, 19, 29, 37, 31, 84], ⟨569, true, (9989/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 92, 54, 30, 100, 26, 84], ⟨169, true, (107411/1000000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (107411/1000000)⟩, ⟨569, true, (9989/62500)⟩, ⟨13, true, (385413/1000000)⟩, ⟨123, true, (394539/1000000)⟩, ⟨136, true, (340671/1000000)⟩, ⟨357, true, (12183/31250)⟩, ⟨357, false, (305741/500000)⟩, ⟨349, true, (363319/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨169, true, (107411/1000000)⟩, ⟨569, true, (9989/62500)⟩, ⟨13, true, (385413/1000000)⟩, ⟨123, true, (394539/1000000)⟩, ⟨136, true, (340671/1000000)⟩, ⟨357, true, (12183/31250)⟩, ⟨357, false, (305741/500000)⟩, ⟨349, true, (363319/1000000)⟩, ⟨126, true, (68287/200000)⟩, ⟨259, true, (355801/1000000)⟩, ⟨235, true, (112847/250000)⟩, ⟨15, true, (385413/1000000)⟩, ⟨35, true, (110793/200000)⟩, ⟨257, true, (12453/100000)⟩, ⟨256, true, (44351/250000)⟩, ⟨67, true, (109093/1000000)⟩, ⟨47, true, (133461/1000000)⟩, ⟨469, true, (37441/250000)⟩, ⟨146, true, (10579/50000)⟩, ⟨46, true, (21967/200000)⟩, ⟨156, true, (16629/62500)⟩, ⟨367, true, (154671/1000000)⟩, ⟨157, true, (172013/1000000)⟩, ⟨149, true, (24079/250000)⟩, ⟨127, true, (114793/1000000)⟩, ⟨346, true, (24111/200000)⟩, ⟨236, true, (22623/125000)⟩, ⟨37, true, (95703/500000)⟩, ⟨478, true, (323043/1000000)⟩, ⟨359, true, (341901/1000000)⟩, ⟨59, true, (324271/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨26, true, (123043/1000000)⟩, ⟨17, true, (301/2500)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 39, 50, 51, 52, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 22, 33, 69, 73, 66, 65], ⟨247, true, (226653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 23, 34, 70, 33, 15, 9], ⟨267, true, (163733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 24, 35, 71, 21, 57, 20], ⟨467, true, (7131/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [37, 54, 18, 36, 73, 59, 58], ⟨457, true, (111357/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [38, 55, 19, 37, 34, 56, 5], ⟨579, true, (71547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 30, 69, 31, 77, 17, 75], ⟨56, true, (227509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 31, 70, 32, 37, 33, 22], ⟨67, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 32, 71, 33, 20, 12, 3], ⟨567, true, (76503/500000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (76503/500000)⟩, ⟨67, true, (123053/1000000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨579, true, (71547/500000)⟩, ⟨457, true, (111357/1000000)⟩, ⟨467, true, (7131/62500)⟩, ⟨267, true, (163733/1000000)⟩, ⟨247, true, (226653/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [52, 33, 72, 34, 17, 37, 61], ⟨569, true, (44019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, false⟩, [52, 69, 23, 35, 51, 49], ⟨126, false, (341987/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [53, 70, 24, 36, 13, 47], ⟨136, false, (51301/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [50, 6, 74, 24, 82, 22, 79], ⟨17, true, (25823/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [2, 63, 10, 36, 78, 68, 67], ⟨457, true, (55753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 31, 17, 38, 87, 86, 84], ⟨26, true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 34, 18, 74, 26, 16], ⟨36, true, (128103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 35, 19, 75, 25, 18], ⟨236, true, (43461/200000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (43461/200000)⟩, ⟨36, true, (128103/500000)⟩, ⟨26, true, (124889/1000000)⟩, ⟨457, true, (55753/500000)⟩, ⟨17, true, (25823/200000)⟩, ⟨136, false, (51301/100000)⟩, ⟨126, false, (341987/500000)⟩, ⟨569, true, (44019/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [22, 8, 37, 76, 77, 70, 44], ⟨468, true, (127987/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 68, 38, 76, 20, 25], ⟨127, true, (133419/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [7, 69, 39, 77, 25, 41, 35], ⟨479, true, (19301/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 70, 40, 78, 48, 71, 10], ⟨579, true, (153181/1000000)⟩⟩, ⟨.polynomial 36, [17, 71], ⟨134, true, (356973/500000)⟩⟩, ⟨.polynomial 37, [13, 72], ⟨135, true, (94107/125000)⟩⟩, ⟨.polynomial 38, [7, 16, 82], ⟨35, true, (115343/200000)⟩⟩, ⟨.polynomial 39, [92, 90, 3], ⟨59, true, (339181/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (339181/1000000)⟩, ⟨35, true, (115343/200000)⟩, ⟨135, true, (94107/125000)⟩, ⟨134, true, (356973/500000)⟩, ⟨579, true, (153181/1000000)⟩, ⟨479, true, (19301/125000)⟩, ⟨127, true, (133419/1000000)⟩, ⟨468, true, (127987/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 62, [12, 17, 75], ⟨16, true, (21573/62500)⟩⟩, ⟨.polynomial 63, [9, 39, 85], ⟨235, true, (487709/1000000)⟩⟩, ⟨.polynomial 41, [25, 89, 7], ⟨249, true, (474061/1000000)⟩⟩, ⟨.polynomial 42, [9, 25, 78], ⟨126, true, (48769/125000)⟩⟩, ⟨.polynomial 43, [26, 91, 76], ⟨269, true, (349733/1000000)⟩⟩, ⟨.polynomial 44, [89, 50, 21], ⟨357, true, (400677/1000000)⟩⟩, ⟨.polynomial 45, [90, 87, 21], ⟨359, true, (90519/250000)⟩⟩, ⟨.polynomial 46, [28, 14, 80], ⟨478, true, (335083/1000000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (335083/1000000)⟩, ⟨359, true, (90519/250000)⟩, ⟨357, true, (400677/1000000)⟩, ⟨269, true, (349733/1000000)⟩, ⟨126, true, (48769/125000)⟩, ⟨249, true, (474061/1000000)⟩, ⟨235, true, (487709/1000000)⟩, ⟨16, true, (21573/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨478, true, (335083/1000000)⟩, ⟨359, true, (90519/250000)⟩, ⟨357, true, (400677/1000000)⟩, ⟨269, true, (349733/1000000)⟩, ⟨126, true, (48769/125000)⟩, ⟨249, true, (474061/1000000)⟩, ⟨235, true, (487709/1000000)⟩, ⟨16, true, (21573/62500)⟩, ⟨59, true, (339181/1000000)⟩, ⟨35, true, (115343/200000)⟩, ⟨135, true, (94107/125000)⟩, ⟨134, true, (356973/500000)⟩, ⟨579, true, (153181/1000000)⟩, ⟨26, true, (124889/1000000)⟩, ⟨457, true, (55753/500000)⟩, ⟨136, false, (51301/100000)⟩, ⟨567, true, (76503/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨267, true, (163733/1000000)⟩, ⟨169, true, (107411/1000000)⟩, ⟨13, true, (385413/1000000)⟩, ⟨123, true, (394539/1000000)⟩, ⟨136, true, (340671/1000000)⟩, ⟨156, true, (16629/62500)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 21, 24, 26, 30, 32, 34, 35, 36, 52, 63, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [9, 22, 20, 49, 28], ⟨36, true, (33131/125000)⟩⟩, ⟨.polynomial 47, [10, 49, 21, 3, 29], ⟨37, true, (118689/500000)⟩⟩, ⟨.polynomial 64, [8, 24, 23, 51, 30], ⟨236, true, (115711/500000)⟩⟩, ⟨.polynomial 6, [54, 25, 14, 52, 31], ⟨346, true, (30939/250000)⟩⟩, ⟨.polynomial 49, [24, 45, 61, 14, 39], ⟨139, true, (80197/500000)⟩⟩, ⟨.polynomial 65, [25, 45, 12, 53, 20], ⟨17, true, (132441/1000000)⟩⟩, ⟨.polynomial 66, [27, 46, 10, 54, 21], ⟨127, true, (142251/1000000)⟩⟩, ⟨.polynomial 51, [18, 48, 2, 52, 35], ⟨149, true, (98353/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (98353/1000000)⟩, ⟨127, true, (142251/1000000)⟩, ⟨17, true, (132441/1000000)⟩, ⟨139, true, (80197/500000)⟩, ⟨346, true, (30939/250000)⟩, ⟨236, true, (115711/500000)⟩, ⟨37, true, (118689/500000)⟩, ⟨36, true, (33131/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [18, 48, 56, 31, 23], ⟨157, true, (23089/125000)⟩⟩, ⟨.polynomial 11, [31, 67, 49, 18, 57, 26, 44], ⟨367, true, (10083/62500)⟩⟩, ⟨.polynomial 67, [50, 18, 49, 27, 29, 68, 45], ⟨679, true, (23747/250000)⟩⟩, ⟨.polynomial 53, [73, 60, 64, 20, 24, 62, 44], ⟨46, true, (113333/1000000)⟩⟩, ⟨.polynomial 15, [66, 61, 16, 63, 65, 22, 45], ⟨146, true, (55943/250000)⟩⟩, ⟨.polynomial 16, [66, 14, 16, 64, 18, 62, 46], ⟨469, true, (160633/1000000)⟩⟩, ⟨.polynomial 54, [73, 62, 28, 34, 72, 25, 42], ⟨47, true, (143211/1000000)⟩⟩, ⟨.polynomial 55, [32, 63, 31, 35, 73, 37, 43], ⟨67, true, (63783/500000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (63783/500000)⟩, ⟨47, true, (143211/1000000)⟩, ⟨469, true, (160633/1000000)⟩, ⟨146, true, (55943/250000)⟩, ⟨46, true, (113333/1000000)⟩, ⟨679, true, (23747/250000)⟩, ⟨367, true, (10083/62500)⟩, ⟨157, true, (23089/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 17, [71, 38, 60, 37, 69, 26, 45], ⟨256, true, (47479/250000)⟩⟩, ⟨.polynomial 68, [80, 8, 38, 75, 77, 19, 53], ⟨257, true, (69041/500000)⟩⟩, ⟨.polynomial 58, [17, 35, 67], ⟨35, true, (585557/1000000)⟩⟩, ⟨.polynomial 25, [77, 13, 10], ⟨15, true, (410153/1000000)⟩⟩, ⟨.polynomial 69, [14, 4, 60], ⟨16, true, (353007/1000000)⟩⟩, ⟨.polynomial 59, [18, 74, 17], ⟨234, true, (224089/500000)⟩⟩, ⟨.polynomial 26, [19, 5, 71], ⟨235, true, (257169/500000)⟩⟩, ⟨.polynomial 70, [5, 16, 14], ⟨125, true, (93009/200000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (93009/200000)⟩, ⟨235, true, (257169/500000)⟩, ⟨234, true, (224089/500000)⟩, ⟨16, true, (353007/1000000)⟩, ⟨15, true, (410153/1000000)⟩, ⟨35, true, (585557/1000000)⟩, ⟨257, true, (69041/500000)⟩, ⟨256, true, (47479/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [6, 76, 36], ⟨259, true, (384263/1000000)⟩⟩, ⟨.polynomial 60, [18, 43, 65], ⟨126, true, (49873/125000)⟩⟩, ⟨.polynomial 29, [22, 72, 12], ⟨349, true, (377389/1000000)⟩⟩, ⟨.polynomial 61, [55, 75, 18], ⟨357, false, (598783/1000000)⟩⟩, ⟨.polynomial 31, [77, 18, 44], ⟨357, true, (203667/500000)⟩⟩, ⟨.polynomial 33, [77, 19, 69], ⟨136, true, (5427/15625)⟩⟩, ⟨.polynomial 34, [8], ⟨123, true, (224089/500000)⟩⟩, ⟨.polynomial 35, [11], ⟨13, true, (410153/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (410153/1000000)⟩, ⟨123, true, (224089/500000)⟩, ⟨136, true, (5427/15625)⟩, ⟨357, true, (203667/500000)⟩, ⟨357, false, (598783/1000000)⟩, ⟨349, true, (377389/1000000)⟩, ⟨126, true, (49873/125000)⟩, ⟨259, true, (384263/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 23, 26, 90, 94, 87, 86], ⟨247, true, (226659/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 24, 27, 91, 46, 16, 7], ⟨267, true, (176561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 25, 28, 92, 22, 78, 21], ⟨467, true, (117117/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [60, 75, 19, 29, 94, 80, 79], ⟨457, true, (14039/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 32, 89, 33, 97, 17, 95], ⟨56, true, (231967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 33, 90, 34, 61, 35, 22], ⟨67, true, (8461/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 34, 91, 35, 14, 48, 83], ⟨156, true, (276231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 35, 92, 36, 21, 10, 3], ⟨567, true, (39679/250000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (39679/250000)⟩, ⟨156, true, (276231/1000000)⟩, ⟨67, true, (8461/62500)⟩, ⟨56, true, (231967/1000000)⟩, ⟨457, true, (14039/125000)⟩, ⟨467, true, (117117/1000000)⟩, ⟨267, true, (176561/1000000)⟩, ⟨247, true, (226659/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨567, true, (39679/250000)⟩, ⟨156, true, (276231/1000000)⟩, ⟨67, true, (8461/62500)⟩, ⟨56, true, (231967/1000000)⟩, ⟨457, true, (14039/125000)⟩, ⟨467, true, (117117/1000000)⟩, ⟨267, true, (176561/1000000)⟩, ⟨247, true, (226659/1000000)⟩, ⟨13, true, (410153/1000000)⟩, ⟨123, true, (224089/500000)⟩, ⟨136, true, (5427/15625)⟩, ⟨357, false, (598783/1000000)⟩, ⟨349, true, (377389/1000000)⟩, ⟨126, true, (49873/125000)⟩, ⟨259, true, (384263/1000000)⟩, ⟨235, true, (257169/500000)⟩, ⟨16, true, (353007/1000000)⟩, ⟨35, true, (585557/1000000)⟩, ⟨256, true, (47479/250000)⟩, ⟨469, true, (160633/1000000)⟩, ⟨146, true, (55943/250000)⟩, ⟨679, true, (23747/250000)⟩, ⟨367, true, (10083/62500)⟩, ⟨149, true, (98353/1000000)⟩, ⟨139, true, (80197/500000)⟩, ⟨346, true, (30939/250000)⟩, ⟨236, true, (115711/500000)⟩, ⟨478, true, (335083/1000000)⟩, ⟨359, true, (90519/250000)⟩, ⟨134, true, (356973/500000)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 21, 23, 26, 27, 29, 30, 32, 35, 36, 37, 40, 41, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [40, 25, 59, 26, 14, 28, 48], ⟨569, true, (185531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [40, 56, 19, 27, 10, 35], ⟨136, false, (491821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [37, 22, 12, 27, 70, 69, 67], ⟨26, true, (15689/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 4, 13, 58, 20, 11], ⟨36, true, (275557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [38, 5, 14, 59, 19, 13], ⟨236, true, (25137/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [16, 5, 27, 60, 61, 54, 32], ⟨468, true, (130599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [17, 6, 28, 61, 30, 53, 51], ⟨169, true, (110863/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [5, 53, 29, 61, 15, 23], ⟨17, true, (36077/250000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (36077/250000)⟩, ⟨169, true, (110863/1000000)⟩, ⟨468, true, (130599/1000000)⟩, ⟨236, true, (25137/100000)⟩, ⟨36, true, (275557/1000000)⟩, ⟨26, true, (15689/125000)⟩, ⟨136, false, (491821/1000000)⟩, ⟨569, true, (185531/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 54, 30, 62, 17, 21], ⟨127, true, (2503/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 55, 31, 63, 38, 29], ⟨147, true, (44329/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [8, 56, 32, 64, 22, 33, 29], ⟨479, true, (162893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 57, 33, 65, 39, 58, 10], ⟨579, true, (161377/1000000)⟩⟩, ⟨.polynomial 36, [17, 58], ⟨134, true, (716967/1000000)⟩⟩, ⟨.polynomial 37, [13, 59], ⟨135, true, (379283/500000)⟩⟩, ⟨.polynomial 38, [10, 17, 69], ⟨35, true, (150131/250000)⟩⟩, ⟨.polynomial 39, [78, 76, 3], ⟨59, true, (347377/1000000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (347377/1000000)⟩, ⟨35, true, (150131/250000)⟩, ⟨135, true, (379283/500000)⟩, ⟨134, true, (716967/1000000)⟩, ⟨579, true, (161377/1000000)⟩, ⟨479, true, (162893/1000000)⟩, ⟨147, true, (44329/250000)⟩, ⟨127, true, (2503/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [8, 18, 62], ⟨16, true, (93171/250000)⟩⟩, ⟨.polynomial 63, [12, 35, 72], ⟨235, true, (267143/500000)⟩⟩, ⟨.polynomial 71, [25, 9, 8], ⟨124, true, (564167/1000000)⟩⟩, ⟨.polynomial 41, [26, 77, 8], ⟨249, true, (60319/125000)⟩⟩, ⟨.polynomial 42, [11, 26, 66], ⟨126, true, (429753/1000000)⟩⟩, ⟨.polynomial 43, [27, 79, 42], ⟨269, true, (364549/1000000)⟩⟩, ⟨.polynomial 44, [77, 44, 22], ⟨357, true, (103261/250000)⟩⟩, ⟨.polynomial 45, [78, 75, 22], ⟨359, true, (371531/1000000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (371531/1000000)⟩, ⟨357, true, (103261/250000)⟩, ⟨269, true, (364549/1000000)⟩, ⟨126, true, (429753/1000000)⟩, ⟨249, true, (60319/125000)⟩, ⟨124, true, (564167/1000000)⟩, ⟨235, true, (267143/500000)⟩, ⟨16, true, (93171/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [29, 18, 68], ⟨478, true, (85179/250000)⟩⟩, ⟨.polynomial 5, [10, 35, 33, 80, 59], ⟨36, true, (17593/62500)⟩⟩, ⟨.polynomial 47, [11, 80, 34, 3, 60], ⟨37, true, (257001/1000000)⟩⟩, ⟨.polynomial 64, [9, 37, 36, 82, 61], ⟨236, true, (10371/40000)⟩⟩, ⟨.polynomial 6, [85, 38, 15, 83, 62], ⟨346, true, (25003/200000)⟩⟩, ⟨.polynomial 49, [37, 76, 91, 15, 70], ⟨139, true, (32937/200000)⟩⟩, ⟨.polynomial 65, [38, 76, 13, 84, 28], ⟨17, true, (148029/1000000)⟩⟩, ⟨.polynomial 66, [40, 77, 10, 85, 29], ⟨127, true, (16601/100000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (16601/100000)⟩, ⟨17, true, (148029/1000000)⟩, ⟨139, true, (32937/200000)⟩, ⟨346, true, (25003/200000)⟩, ⟨236, true, (10371/40000)⟩, ⟨37, true, (257001/1000000)⟩, ⟨36, true, (17593/62500)⟩, ⟨478, true, (85179/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [19, 79, 2, 83, 66], ⟨149, true, (99279/1000000)⟩⟩, ⟨.polynomial 8, [20, 79, 87, 53, 31], ⟨147, true, (177887/1000000)⟩⟩, ⟨.polynomial 52, [20, 80, 88, 35, 32], ⟨157, true, (195673/1000000)⟩⟩, ⟨.polynomial 11, [45, 98, 81, 20, 89, 38, 76], ⟨367, true, (166249/1000000)⟩⟩, ⟨.polynomial 67, [82, 20, 81, 39, 29, 99, 77], ⟨679, true, (97257/1000000)⟩⟩, ⟨.polynomial 53, [104, 92, 96, 22, 34, 94, 76], ⟨46, true, (931/8000)⟩⟩, ⟨.polynomial 15, [19, 93, 17, 95, 97, 24, 77], ⟨146, true, (3654/15625)⟩⟩, ⟨.polynomial 16, [98, 15, 17, 96, 19, 94, 78], ⟨469, true, (165279/1000000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (165279/1000000)⟩, ⟨146, true, (3654/15625)⟩, ⟨46, true, (931/8000)⟩, ⟨679, true, (97257/1000000)⟩, ⟨367, true, (166249/1000000)⟩, ⟨157, true, (195673/1000000)⟩, ⟨147, true, (177887/1000000)⟩, ⟨149, true, (99279/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨469, true, (165279/1000000)⟩, ⟨146, true, (3654/15625)⟩, ⟨46, true, (931/8000)⟩, ⟨679, true, (97257/1000000)⟩, ⟨367, true, (166249/1000000)⟩, ⟨157, true, (195673/1000000)⟩, ⟨147, true, (177887/1000000)⟩, ⟨149, true, (99279/1000000)⟩, ⟨127, true, (16601/100000)⟩, ⟨17, true, (148029/1000000)⟩, ⟨139, true, (32937/200000)⟩, ⟨346, true, (25003/200000)⟩, ⟨236, true, (10371/40000)⟩, ⟨37, true, (257001/1000000)⟩, ⟨36, true, (17593/62500)⟩, ⟨478, true, (85179/250000)⟩, ⟨359, true, (371531/1000000)⟩, ⟨357, true, (103261/250000)⟩, ⟨249, true, (60319/125000)⟩, ⟨135, true, (379283/500000)⟩, ⟨134, true, (716967/1000000)⟩, ⟨579, true, (161377/1000000)⟩, ⟨26, true, (15689/125000)⟩, ⟨567, true, (39679/250000)⟩, ⟨56, true, (231967/1000000)⟩, ⟨457, true, (14039/125000)⟩, ⟨267, true, (176561/1000000)⟩, ⟨247, true, (226659/1000000)⟩, ⟨13, true, (410153/1000000)⟩, ⟨123, true, (224089/500000)⟩, ⟨136, true, (5427/15625)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 26, 27, 28, 37, 40, 43, 44, 46, 47, 48, 49, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [65, 55, 25, 28, 64, 20, 35], ⟨47, true, (9191/62500)⟩⟩, ⟨.polynomial 55, [25, 56, 24, 29, 65, 31, 36], ⟨67, true, (16967/125000)⟩⟩, ⟨.polynomial 17, [63, 32, 53, 31, 62, 21, 38], ⟨256, true, (98773/500000)⟩⟩, ⟨.polynomial 68, [72, 8, 32, 67, 69, 20, 46], ⟨257, true, (2327/15625)⟩⟩, ⟨.polynomial 58, [18, 28, 60], ⟨35, true, (121291/200000)⟩⟩, ⟨.polynomial 25, [69, 14, 10], ⟨15, true, (218351/500000)⟩⟩, ⟨.polynomial 69, [15, 4, 53], ⟨16, true, (75353/200000)⟩⟩, ⟨.polynomial 59, [19, 67, 18], ⟨234, true, (47729/100000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (47729/100000)⟩, ⟨16, true, (75353/200000)⟩, ⟨15, true, (218351/500000)⟩, ⟨35, true, (121291/200000)⟩, ⟨257, true, (2327/15625)⟩, ⟨256, true, (98773/500000)⟩, ⟨67, true, (16967/125000)⟩, ⟨47, true, (9191/62500)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [20, 5, 64], ⟨235, true, (549821/1000000)⟩⟩, ⟨.polynomial 72, [36, 17, 15], ⟨124, true, (142639/250000)⟩⟩, ⟨.polynomial 70, [6, 18, 15], ⟨125, true, (510611/1000000)⟩⟩, ⟨.polynomial 27, [7, 70, 32], ⟨259, true, (80661/200000)⟩⟩, ⟨.polynomial 60, [20, 38, 59], ⟨126, true, (435571/1000000)⟩⟩, ⟨.polynomial 61, [48, 68, 18], ⟨357, false, (293911/500000)⟩⟩, ⟨.polynomial 31, [70, 18, 37], ⟨357, true, (83593/200000)⟩⟩, ⟨.polynomial 33, [70, 19, 62], ⟨136, true, (352249/1000000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (352249/1000000)⟩, ⟨357, true, (83593/200000)⟩, ⟨357, false, (293911/500000)⟩, ⟨126, true, (435571/1000000)⟩, ⟨259, true, (80661/200000)⟩, ⟨125, true, (510611/1000000)⟩, ⟨124, true, (142639/250000)⟩, ⟨235, true, (549821/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [8], ⟨123, true, (47729/100000)⟩⟩, ⟨.polynomial 35, [11], ⟨13, true, (218351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 23, 27, 82, 86, 79, 8], ⟨247, true, (230857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 24, 28, 83, 41, 16, 6], ⟨267, true, (185359/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 25, 29, 84, 22, 71, 21], ⟨467, true, (59889/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [53, 68, 19, 30, 86, 73, 72], ⟨457, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 33, 82, 34, 89, 17, 87], ⟨56, true, (46983/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 34, 83, 35, 54, 36, 22], ⟨67, true, (141403/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (141403/1000000)⟩, ⟨56, true, (46983/200000)⟩, ⟨457, true, (22547/200000)⟩, ⟨467, true, (59889/500000)⟩, ⟨267, true, (185359/1000000)⟩, ⟨247, true, (230857/1000000)⟩, ⟨13, true, (218351/500000)⟩, ⟨123, true, (47729/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [65, 35, 84, 36, 13, 43, 76], ⟨156, true, (143159/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 36, 85, 37, 21, 10, 3], ⟨567, true, (162601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 37, 86, 38, 14, 42, 75], ⟨569, true, (95513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, false⟩, [67, 83, 24, 39, 66, 64], ⟨126, false, (679571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [68, 84, 25, 40, 11, 63], ⟨136, false, (29959/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [1, 76, 9, 37, 47, 36, 29], ⟨479, true, (167853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 31, 14, 41, 99, 98, 96], ⟨26, true, (125973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [66, 6, 15, 87, 26, 13], ⟨36, true, (14503/50000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (14503/50000)⟩, ⟨26, true, (125973/1000000)⟩, ⟨479, true, (167853/1000000)⟩, ⟨136, false, (29959/62500)⟩, ⟨126, false, (679571/1000000)⟩, ⟨569, true, (95513/500000)⟩, ⟨567, true, (162601/1000000)⟩, ⟨156, true, (143159/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨36, true, (14503/50000)⟩, ⟨26, true, (125973/1000000)⟩, ⟨479, true, (167853/1000000)⟩, ⟨136, false, (29959/62500)⟩, ⟨569, true, (95513/500000)⟩, ⟨567, true, (162601/1000000)⟩, ⟨156, true, (143159/500000)⟩, ⟨67, true, (141403/1000000)⟩, ⟨56, true, (46983/200000)⟩, ⟨457, true, (22547/200000)⟩, ⟨467, true, (59889/500000)⟩, ⟨267, true, (185359/1000000)⟩, ⟨247, true, (230857/1000000)⟩, ⟨13, true, (218351/500000)⟩, ⟨123, true, (47729/100000)⟩, ⟨136, true, (352249/1000000)⟩, ⟨357, false, (293911/500000)⟩, ⟨126, true, (435571/1000000)⟩, ⟨235, true, (549821/1000000)⟩, ⟨16, true, (75353/200000)⟩, ⟨256, true, (98773/500000)⟩, ⟨146, true, (3654/15625)⟩, ⟨679, true, (97257/1000000)⟩, ⟨367, true, (166249/1000000)⟩, ⟨139, true, (32937/200000)⟩, ⟨478, true, (85179/250000)⟩, ⟨359, true, (371531/1000000)⟩, ⟨134, true, (716967/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 25, 29, 33, 35, 36, 42, 47, 48, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [32, 6, 15, 53, 18, 14], ⟨236, true, (135803/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [33, 7, 16, 54, 33], ⟨156, false, (215623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [18, 7, 25, 55, 56, 49, 27], ⟨468, true, (132191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [19, 8, 26, 56, 27, 48, 46], ⟨169, true, (112829/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 48, 27, 56, 17, 23], ⟨17, true, (2466/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 49, 28, 57, 19, 22], ⟨127, true, (44277/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 50, 29, 58, 33, 27], ⟨147, true, (92237/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 51, 30, 59, 33, 52, 11], ⟨579, true, (166057/1000000)⟩⟩]
def state31 : List Endpoint := [⟨579, true, (166057/1000000)⟩, ⟨147, true, (92237/500000)⟩, ⟨127, true, (44277/250000)⟩, ⟨17, true, (2466/15625)⟩, ⟨169, true, (112829/1000000)⟩, ⟨468, true, (132191/1000000)⟩, ⟨156, false, (215623/500000)⟩, ⟨236, true, (135803/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [18, 52], ⟨134, true, (179907/250000)⟩⟩, ⟨.polynomial 37, [14, 53], ⟨135, true, (762451/1000000)⟩⟩, ⟨.polynomial 38, [10, 18, 63], ⟨35, true, (24719/40000)⟩⟩, ⟨.polynomial 39, [72, 70, 3], ⟨59, true, (352057/1000000)⟩⟩, ⟨.polynomial 62, [7, 19, 56], ⟨16, true, (392227/1000000)⟩⟩, ⟨.polynomial 63, [12, 33, 66], ⟨235, true, (70269/125000)⟩⟩, ⟨.polynomial 71, [26, 8, 7], ⟨124, true, (592439/1000000)⟩⟩, ⟨.polynomial 41, [27, 71, 17], ⟨249, true, (49171/100000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (49171/100000)⟩, ⟨124, true, (592439/1000000)⟩, ⟨235, true, (70269/125000)⟩, ⟨16, true, (392227/1000000)⟩, ⟨59, true, (352057/1000000)⟩, ⟨35, true, (24719/40000)⟩, ⟨135, true, (762451/1000000)⟩, ⟨134, true, (179907/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [10, 27, 60], ⟨126, true, (455467/1000000)⟩⟩, ⟨.polynomial 43, [28, 73, 39], ⟨269, true, (5869/15625)⟩⟩, ⟨.polynomial 44, [71, 41, 23], ⟨357, true, (8437/20000)⟩⟩, ⟨.polynomial 45, [72, 69, 23], ⟨359, true, (188513/500000)⟩⟩, ⟨.polynomial 46, [30, 17, 62], ⟨478, true, (344969/1000000)⟩⟩, ⟨.polynomial 5, [10, 36, 34, 74, 53], ⟨36, true, (29469/100000)⟩⟩, ⟨.polynomial 47, [11, 74, 35, 3, 54], ⟨37, true, (275751/1000000)⟩⟩, ⟨.polynomial 64, [9, 38, 37, 76, 55], ⟨236, true, (138281/500000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (138281/500000)⟩, ⟨37, true, (275751/1000000)⟩, ⟨36, true, (29469/100000)⟩, ⟨478, true, (344969/1000000)⟩, ⟨359, true, (188513/500000)⟩, ⟨357, true, (8437/20000)⟩, ⟨269, true, (5869/15625)⟩, ⟨126, true, (455467/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [37, 69, 84, 14, 63], ⟨139, true, (84487/500000)⟩⟩, ⟨.polynomial 65, [38, 69, 12, 77, 28], ⟨17, true, (20103/125000)⟩⟩, ⟨.polynomial 66, [40, 70, 9, 78, 29], ⟨127, true, (22621/125000)⟩⟩, ⟨.polynomial 51, [18, 72, 2, 76, 59], ⟨149, true, (20033/200000)⟩⟩, ⟨.polynomial 8, [19, 72, 80, 49, 31], ⟨147, true, (18499/100000)⟩⟩, ⟨.polynomial 52, [19, 73, 81, 35, 32], ⟨157, true, (203477/1000000)⟩⟩, ⟨.polynomial 73, [83, 51, 45, 78, 28], ⟨346, true, (25279/200000)⟩⟩, ⟨.polynomial 11, [46, 92, 75, 20, 83, 39, 70], ⟨367, true, (169817/1000000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (169817/1000000)⟩, ⟨346, true, (25279/200000)⟩, ⟨157, true, (203477/1000000)⟩, ⟨147, true, (18499/100000)⟩, ⟨149, true, (20033/200000)⟩, ⟨127, true, (22621/125000)⟩, ⟨17, true, (20103/125000)⟩, ⟨139, true, (84487/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [76, 20, 75, 40, 28, 93, 71], ⟨679, true, (98609/1000000)⟩⟩, ⟨.polynomial 53, [98, 86, 90, 22, 34, 88, 70], ⟨46, true, (59303/500000)⟩⟩, ⟨.polynomial 15, [19, 87, 17, 89, 91, 24, 71], ⟨146, true, (48409/200000)⟩⟩, ⟨.polynomial 16, [92, 15, 17, 90, 19, 88, 72], ⟨469, true, (21113/125000)⟩⟩, ⟨.polynomial 54, [98, 88, 45, 49, 97, 27, 68], ⟨47, true, (150951/1000000)⟩⟩, ⟨.polynomial 55, [45, 89, 42, 50, 98, 52, 69], ⟨67, true, (71657/500000)⟩⟩, ⟨.polynomial 17, [96, 53, 86, 52, 95, 28, 71], ⟨256, true, (12627/62500)⟩⟩, ⟨.polynomial 68, [105, 9, 53, 100, 102, 20, 79], ⟨257, true, (155371/1000000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (155371/1000000)⟩, ⟨256, true, (12627/62500)⟩, ⟨67, true, (71657/500000)⟩, ⟨47, true, (150951/1000000)⟩, ⟨469, true, (21113/125000)⟩, ⟨146, true, (48409/200000)⟩, ⟨46, true, (59303/500000)⟩, ⟨679, true, (98609/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨257, true, (155371/1000000)⟩, ⟨256, true, (12627/62500)⟩, ⟨67, true, (71657/500000)⟩, ⟨47, true, (150951/1000000)⟩, ⟨469, true, (21113/125000)⟩, ⟨146, true, (48409/200000)⟩, ⟨46, true, (59303/500000)⟩, ⟨679, true, (98609/1000000)⟩, ⟨367, true, (169817/1000000)⟩, ⟨346, true, (25279/200000)⟩, ⟨157, true, (203477/1000000)⟩, ⟨147, true, (18499/100000)⟩, ⟨149, true, (20033/200000)⟩, ⟨127, true, (22621/125000)⟩, ⟨17, true, (20103/125000)⟩, ⟨236, true, (138281/500000)⟩, ⟨37, true, (275751/1000000)⟩, ⟨36, true, (29469/100000)⟩, ⟨478, true, (344969/1000000)⟩, ⟨359, true, (188513/500000)⟩, ⟨249, true, (49171/100000)⟩, ⟨135, true, (762451/1000000)⟩, ⟨579, true, (166057/1000000)⟩, ⟨26, true, (125973/1000000)⟩, ⟨567, true, (162601/1000000)⟩, ⟨56, true, (46983/200000)⟩, ⟨267, true, (185359/1000000)⟩, ⟨247, true, (230857/1000000)⟩, ⟨136, true, (352249/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 30, 32, 41, 45, 48, 51, 52, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [17, 25, 54], ⟨35, true, (124521/200000)⟩⟩, ⟨.polynomial 25, [62, 15, 11], ⟨15, true, (457301/1000000)⟩⟩, ⟨.polynomial 69, [16, 4, 47], ⟨16, true, (198569/500000)⟩⟩, ⟨.polynomial 59, [18, 61, 12], ⟨234, true, (495957/1000000)⟩⟩, ⟨.polynomial 26, [19, 5, 58], ⟨235, true, (285797/500000)⟩⟩, ⟨.polynomial 72, [32, 18, 16], ⟨124, true, (119363/200000)⟩⟩, ⟨.polynomial 70, [6, 19, 16], ⟨125, true, (67477/125000)⟩⟩, ⟨.polynomial 27, [7, 64, 29], ⟨259, true, (103607/250000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (103607/250000)⟩, ⟨125, true, (67477/125000)⟩, ⟨124, true, (119363/200000)⟩, ⟨235, true, (285797/500000)⟩, ⟨234, true, (495957/1000000)⟩, ⟨16, true, (198569/500000)⟩, ⟨15, true, (457301/1000000)⟩, ⟨35, true, (124521/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [21, 34, 53], ⟨126, true, (459327/1000000)⟩⟩, ⟨.polynomial 74, [18, 37, 14], ⟨134, true, (720689/1000000)⟩⟩, ⟨.polynomial 61, [43, 63, 20], ⟨357, false, (290009/500000)⟩⟩, ⟨.polynomial 31, [65, 19, 35], ⟨357, true, (212709/500000)⟩⟩, ⟨.polynomial 33, [65, 20, 57], ⟨136, true, (355817/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨123, true, (495957/1000000)⟩⟩, ⟨.polynomial 35, [12], ⟨13, true, (457301/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 25, 29, 76, 80, 74, 9], ⟨247, true, (58641/250000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (58641/250000)⟩, ⟨13, true, (457301/1000000)⟩, ⟨123, true, (495957/1000000)⟩, ⟨136, true, (355817/1000000)⟩, ⟨357, true, (212709/500000)⟩, ⟨357, false, (290009/500000)⟩, ⟨134, true, (720689/1000000)⟩, ⟨126, true, (459327/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 26, 30, 77, 39, 17, 7], ⟨267, true, (4787/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 27, 31, 78, 23, 66, 22], ⟨467, true, (15237/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [48, 63, 20, 32, 80, 68, 67], ⟨457, true, (113127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 28, 77, 34, 83, 18, 81], ⟨56, true, (237193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 29, 78, 35, 49, 36, 23], ⟨67, true, (73433/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [60, 30, 79, 36, 58, 57], ⟨126, false, (678129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 31, 80, 37, 15, 43, 72], ⟨156, true, (73317/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 32, 81, 38, 23, 11, 4], ⟨567, true, (82611/500000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (82611/500000)⟩, ⟨156, true, (73317/250000)⟩, ⟨126, false, (678129/1000000)⟩, ⟨67, true, (73433/500000)⟩, ⟨56, true, (237193/1000000)⟩, ⟨457, true, (113127/1000000)⟩, ⟨467, true, (15237/125000)⟩, ⟨267, true, (4787/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [63, 33, 82, 39, 16, 43, 71], ⟨569, true, (194579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [63, 79, 26, 40, 11, 58], ⟨136, false, (58977/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 71, 9, 39, 46, 38, 30], ⟨479, true, (86103/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 32, 14, 36, 93, 92, 90], ⟨26, true, (126307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 5, 15, 82, 27, 13], ⟨36, true, (301271/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [62, 6, 16, 83, 24, 15], ⟨236, true, (35583/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [63, 7, 17, 84, 68, 23], ⟨256, false, (310137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [64, 8, 18, 85, 87, 21], ⟨346, true, (63303/500000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (63303/500000)⟩, ⟨256, false, (310137/1000000)⟩, ⟨236, true, (35583/125000)⟩, ⟨36, true, (301271/1000000)⟩, ⟨26, true, (126307/1000000)⟩, ⟨479, true, (86103/500000)⟩, ⟨136, false, (58977/125000)⟩, ⟨569, true, (194579/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [65, 9, 19, 86, 66, 82], ⟨146, false, (18877/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [66, 10, 20, 87, 66], ⟨156, false, (213839/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [67, 11, 21, 88, 66, 65], ⟨569, false, (4041/10000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 11, 43, 89, 90, 83, 53], ⟨468, true, (667/5000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 81, 44, 89, 21, 33], ⟨17, true, (168419/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 82, 45, 90, 23, 28], ⟨127, true, (23537/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 83, 46, 91, 28, 43], ⟨147, true, (37953/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 84, 47, 92, 60, 16], ⟨157, true, (208093/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (208093/1000000)⟩, ⟨147, true, (37953/200000)⟩, ⟨127, true, (23537/125000)⟩, ⟨17, true, (168419/1000000)⟩, ⟨468, true, (667/5000)⟩, ⟨569, false, (4041/10000)⟩, ⟨156, false, (213839/500000)⟩, ⟨146, false, (18877/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨157, true, (208093/1000000)⟩, ⟨147, true, (37953/200000)⟩, ⟨127, true, (23537/125000)⟩, ⟨17, true, (168419/1000000)⟩, ⟨468, true, (667/5000)⟩, ⟨569, false, (4041/10000)⟩, ⟨156, false, (213839/500000)⟩, ⟨146, false, (18877/50000)⟩, ⟨346, true, (63303/500000)⟩, ⟨256, false, (310137/1000000)⟩, ⟨236, true, (35583/125000)⟩, ⟨36, true, (301271/1000000)⟩, ⟨26, true, (126307/1000000)⟩, ⟨479, true, (86103/500000)⟩, ⟨136, false, (58977/125000)⟩, ⟨569, true, (194579/1000000)⟩, ⟨567, true, (82611/500000)⟩, ⟨156, true, (73317/250000)⟩, ⟨67, true, (73433/500000)⟩, ⟨56, true, (237193/1000000)⟩, ⟨457, true, (113127/1000000)⟩, ⟨467, true, (15237/125000)⟩, ⟨267, true, (4787/25000)⟩, ⟨247, true, (58641/250000)⟩, ⟨13, true, (457301/1000000)⟩, ⟨123, true, (495957/1000000)⟩, ⟨136, true, (355817/1000000)⟩, ⟨257, true, (155371/1000000)⟩, ⟨256, true, (12627/62500)⟩, ⟨146, true, (48409/200000)⟩, ⟨679, true, (98609/1000000)⟩, ⟨367, true, (169817/1000000)⟩, ⟨359, true, (188513/500000)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 40, 41, 45, 47, 48, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 49, 31, 57, 32, 50, 15], ⟨579, true, (84503/500000)⟩⟩, ⟨.polynomial 37, [17, 50], ⟨135, true, (47817/62500)⟩⟩, ⟨.polynomial 38, [13, 21, 60], ⟨35, true, (78933/125000)⟩⟩, ⟨.polynomial 62, [6, 21, 52], ⟨16, true, (81657/200000)⟩⟩, ⟨.polynomial 63, [14, 32, 62], ⟨235, true, (36231/62500)⟩⟩, ⟨.polynomial 71, [28, 7, 6], ⟨124, true, (4901/8000)⟩⟩, ⟨.polynomial 41, [29, 67, 19], ⟨249, true, (49977/100000)⟩⟩, ⟨.polynomial 75, [34, 9, 7], ⟨125, true, (6897/12500)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (6897/12500)⟩, ⟨249, true, (49977/100000)⟩, ⟨124, true, (4901/8000)⟩, ⟨235, true, (36231/62500)⟩, ⟨16, true, (81657/200000)⟩, ⟨35, true, (78933/125000)⟩, ⟨135, true, (47817/62500)⟩, ⟨579, true, (84503/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [10, 30, 57], ⟨126, true, (59097/125000)⟩⟩, ⟨.polynomial 43, [31, 70, 39], ⟨269, true, (383089/1000000)⟩⟩, ⟨.polynomial 0, [18, 36, 39], ⟨134, true, (181117/250000)⟩⟩, ⟨.polynomial 44, [69, 42, 27], ⟨357, true, (428039/1000000)⟩⟩, ⟨.polynomial 45, [70, 67, 27], ⟨359, true, (380579/1000000)⟩⟩, ⟨.polynomial 46, [34, 17, 60], ⟨478, true, (43537/125000)⟩⟩, ⟨.polynomial 5, [11, 40, 38, 72, 51], ⟨36, true, (304867/1000000)⟩⟩, ⟨.polynomial 47, [12, 72, 39, 3, 52], ⟨37, true, (11613/40000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (11613/40000)⟩, ⟨36, true, (304867/1000000)⟩, ⟨478, true, (43537/125000)⟩, ⟨359, true, (380579/1000000)⟩, ⟨357, true, (428039/1000000)⟩, ⟨134, true, (181117/250000)⟩, ⟨269, true, (383089/1000000)⟩, ⟨126, true, (59097/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [11, 42, 41, 74, 53], ⟨236, true, (287953/1000000)⟩⟩, ⟨.polynomial 76, [11, 70, 79, 71, 24], ⟨245, true, (45333/250000)⟩⟩, ⟨.polynomial 49, [42, 68, 81, 16, 62], ⟨139, true, (86123/500000)⟩⟩, ⟨.polynomial 65, [43, 68, 15, 76, 33], ⟨17, true, (21327/125000)⟩⟩, ⟨.polynomial 66, [45, 69, 11, 77, 34], ⟨127, true, (190947/1000000)⟩⟩, ⟨.polynomial 51, [10, 71, 2, 75, 58], ⟨149, true, (5057/50000)⟩⟩, ⟨.polynomial 8, [11, 71, 79, 51, 36], ⟨147, true, (19051/100000)⟩⟩, ⟨.polynomial 52, [21, 72, 80, 40, 37], ⟨157, true, (20861/100000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (20861/100000)⟩, ⟨147, true, (19051/100000)⟩, ⟨149, true, (5057/50000)⟩, ⟨127, true, (190947/1000000)⟩, ⟨17, true, (21327/125000)⟩, ⟨139, true, (86123/500000)⟩, ⟨245, true, (45333/250000)⟩, ⟨236, true, (287953/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [86, 39, 14, 77, 33], ⟨469, true, (173223/1000000)⟩⟩, ⟨.polynomial 73, [83, 54, 51, 78, 31], ⟨346, true, (130007/1000000)⟩⟩, ⟨.polynomial 11, [52, 90, 75, 23, 83, 45, 70], ⟨367, true, (86271/500000)⟩⟩, ⟨.polynomial 53, [95, 85, 89, 24, 39, 87, 69], ⟨46, true, (120327/1000000)⟩⟩, ⟨.polynomial 54, [93, 85, 48, 52, 92, 17, 65], ⟨47, true, (154319/1000000)⟩⟩, ⟨.polynomial 55, [48, 86, 45, 53, 93, 55, 66], ⟨67, true, (149123/1000000)⟩⟩, ⟨.polynomial 17, [12, 56, 83, 55, 92, 28, 68], ⟨256, true, (207413/1000000)⟩⟩, ⟨.polynomial 78, [29, 93, 23, 5, 56, 84, 73], ⟨146, true, (251011/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (251011/1000000)⟩, ⟨256, true, (207413/1000000)⟩, ⟨67, true, (149123/1000000)⟩, ⟨47, true, (154319/1000000)⟩, ⟨46, true, (120327/1000000)⟩, ⟨367, true, (86271/500000)⟩, ⟨346, true, (130007/1000000)⟩, ⟨469, true, (173223/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨146, true, (251011/1000000)⟩, ⟨256, true, (207413/1000000)⟩, ⟨67, true, (149123/1000000)⟩, ⟨47, true, (154319/1000000)⟩, ⟨46, true, (120327/1000000)⟩, ⟨367, true, (86271/500000)⟩, ⟨346, true, (130007/1000000)⟩, ⟨469, true, (173223/1000000)⟩, ⟨157, true, (20861/100000)⟩, ⟨147, true, (19051/100000)⟩, ⟨149, true, (5057/50000)⟩, ⟨127, true, (190947/1000000)⟩, ⟨17, true, (21327/125000)⟩, ⟨245, true, (45333/250000)⟩, ⟨236, true, (287953/1000000)⟩, ⟨37, true, (11613/40000)⟩, ⟨36, true, (304867/1000000)⟩, ⟨478, true, (43537/125000)⟩, ⟨359, true, (380579/1000000)⟩, ⟨357, true, (428039/1000000)⟩, ⟨249, true, (49977/100000)⟩, ⟨135, true, (47817/62500)⟩, ⟨579, true, (84503/500000)⟩, ⟨569, false, (4041/10000)⟩, ⟨26, true, (126307/1000000)⟩, ⟨567, true, (82611/500000)⟩, ⟨56, true, (237193/1000000)⟩, ⟨267, true, (4787/25000)⟩, ⟨247, true, (58641/250000)⟩, ⟨123, true, (495957/1000000)⟩, ⟨136, true, (355817/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 25, 30, 31, 37, 44, 48, 51, 54, 55, 57, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [67, 8, 29, 62, 64, 19, 43], ⟨257, true, (159597/1000000)⟩⟩, ⟨.polynomial 58, [17, 27, 57], ⟨35, true, (31753/50000)⟩⟩, ⟨.polynomial 25, [64, 14, 10], ⟨15, true, (236113/500000)⟩⟩, ⟨.polynomial 69, [15, 5, 50], ⟨16, true, (412739/1000000)⟩⟩, ⟨.polynomial 59, [18, 64, 10], ⟨234, true, (6387/12500)⟩⟩, ⟨.polynomial 59, [46, 65, 11], ⟨236, false, (436983/1000000)⟩⟩, ⟨.polynomial 26, [20, 7, 62], ⟨235, true, (294183/500000)⟩⟩, ⟨.polynomial 72, [35, 18, 16], ⟨124, true, (616021/1000000)⟩⟩]
def state45 : List Endpoint := [⟨124, true, (616021/1000000)⟩, ⟨235, true, (294183/500000)⟩, ⟨236, false, (436983/1000000)⟩, ⟨234, true, (6387/12500)⟩, ⟨16, true, (412739/1000000)⟩, ⟨15, true, (236113/500000)⟩, ⟨35, true, (31753/50000)⟩, ⟨257, true, (159597/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 70, [7, 19, 16], ⟨125, true, (279577/500000)⟩⟩, ⟨.polynomial 27, [8, 68, 31], ⟨259, true, (421603/1000000)⟩⟩, ⟨.polynomial 60, [21, 37, 57], ⟨126, true, (475427/1000000)⟩⟩, ⟨.polynomial 74, [17, 41, 11], ⟨134, true, (147367/200000)⟩⟩, ⟨.polynomial 61, [47, 67, 20], ⟨357, false, (114977/200000)⟩⟩, ⟨.polynomial 31, [69, 18, 38], ⟨357, true, (107691/250000)⟩⟩, ⟨.polynomial 33, [69, 19, 61], ⟨136, true, (179271/500000)⟩⟩, ⟨.polynomial 79, [40, 38], ⟨679, true, (24989/250000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (24989/250000)⟩, ⟨136, true, (179271/500000)⟩, ⟨357, true, (107691/250000)⟩, ⟨357, false, (114977/200000)⟩, ⟨134, true, (147367/200000)⟩, ⟨126, true, (475427/1000000)⟩, ⟨259, true, (421603/1000000)⟩, ⟨125, true, (279577/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [11], ⟨123, true, (6387/12500)⟩⟩, ⟨.polynomial 35, [14], ⟨13, true, (236113/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 26, 30, 80, 84, 31, 10], ⟨247, true, (23881/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 27, 31, 81, 43, 20, 8], ⟨267, true, (49117/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 28, 32, 82, 24, 71, 20], ⟨467, true, (123903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [53, 68, 23, 33, 84, 73, 72], ⟨457, true, (113427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 28, 82, 36, 87, 20, 85], ⟨56, true, (59739/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 29, 83, 37, 54, 38, 26], ⟨67, true, (151239/1000000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (151239/1000000)⟩, ⟨56, true, (59739/250000)⟩, ⟨457, true, (113427/1000000)⟩, ⟨467, true, (123903/1000000)⟩, ⟨267, true, (49117/250000)⟩, ⟨247, true, (23881/100000)⟩, ⟨13, true, (236113/500000)⟩, ⟨123, true, (6387/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [65, 30, 84, 38, 63, 62], ⟨126, false, (168333/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 31, 85, 39, 16, 46, 77], ⟨156, true, (11989/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 32, 86, 40, 25, 12, 4], ⟨567, true, (83619/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [68, 33, 87, 41, 17, 45, 76], ⟨569, true, (49563/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [68, 84, 29, 42, 11, 63], ⟨136, false, (4637/10000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [4, 76, 9, 40, 42, 81, 80], ⟨457, true, (114101/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [5, 77, 10, 41, 50, 40, 37], ⟨479, true, (552/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [67, 31, 16, 37, 98, 97, 95], ⟨26, true, (63281/500000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (63281/500000)⟩, ⟨479, true, (552/3125)⟩, ⟨457, true, (114101/1000000)⟩, ⟨136, false, (4637/10000)⟩, ⟨569, true, (49563/250000)⟩, ⟨567, true, (83619/500000)⟩, ⟨156, true, (11989/40000)⟩, ⟨126, false, (168333/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨26, true, (63281/500000)⟩, ⟨479, true, (552/3125)⟩, ⟨457, true, (114101/1000000)⟩, ⟨136, false, (4637/10000)⟩, ⟨569, true, (49563/250000)⟩, ⟨567, true, (83619/500000)⟩, ⟨156, true, (11989/40000)⟩, ⟨67, true, (151239/1000000)⟩, ⟨56, true, (59739/250000)⟩, ⟨467, true, (123903/1000000)⟩, ⟨267, true, (49117/250000)⟩, ⟨247, true, (23881/100000)⟩, ⟨13, true, (236113/500000)⟩, ⟨123, true, (6387/12500)⟩, ⟨679, true, (24989/250000)⟩, ⟨136, true, (179271/500000)⟩, ⟨357, false, (114977/200000)⟩, ⟨134, true, (147367/200000)⟩, ⟨126, true, (475427/1000000)⟩, ⟨125, true, (279577/500000)⟩, ⟨235, true, (294183/500000)⟩, ⟨236, false, (436983/1000000)⟩, ⟨16, true, (412739/1000000)⟩, ⟨35, true, (31753/50000)⟩, ⟨257, true, (159597/1000000)⟩, ⟨146, true, (251011/1000000)⟩, ⟨256, true, (207413/1000000)⟩, ⟨367, true, (86271/500000)⟩, ⟨346, true, (130007/1000000)⟩, ⟨478, true, (43537/125000)⟩, ⟨359, true, (380579/1000000)⟩, ⟨135, true, (47817/62500)⟩, ⟨27, true, (20341/200000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 28, 30, 31, 32, 33, 37, 38, 49, 50, 53, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [36, 25, 15, 28, 58, 35], ⟨356, false, (10821/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 7, 16, 57, 24, 13], ⟨36, true, (61977/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 8, 17, 58, 22, 15], ⟨236, true, (147447/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [38, 9, 18, 59, 43, 22], ⟨256, false, (19109/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [39, 10, 19, 60, 40, 56], ⟨146, false, (374431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [40, 11, 20, 61, 40], ⟨156, false, (424953/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [41, 12, 21, 62, 40, 39], ⟨569, false, (401759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [23, 12, 34, 63, 64, 57, 36], ⟨468, true, (134299/1000000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (134299/1000000)⟩, ⟨569, false, (401759/1000000)⟩, ⟨156, false, (424953/1000000)⟩, ⟨146, false, (374431/1000000)⟩, ⟨256, false, (19109/62500)⟩, ⟨236, true, (147447/500000)⟩, ⟨36, true, (61977/200000)⟩, ⟨356, false, (10821/50000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 55, 35, 63, 20, 30], ⟨17, true, (177489/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 56, 36, 64, 22, 27], ⟨127, true, (19783/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [13, 57, 37, 65, 45, 9], ⟨357, false, (568319/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 58, 38, 66, 28, 36], ⟨147, true, (198123/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 59, 39, 67, 43, 18], ⟨157, true, (53389/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 60, 40, 68, 43, 61, 17], ⟨579, true, (85893/500000)⟩⟩, ⟨.polynomial 37, [19, 61], ⟨135, true, (47943/62500)⟩⟩, ⟨.polynomial 38, [13, 23, 71], ⟨35, true, (641841/1000000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (641841/1000000)⟩, ⟨135, true, (47943/62500)⟩, ⟨579, true, (85893/500000)⟩, ⟨157, true, (53389/250000)⟩, ⟨147, true, (198123/1000000)⟩, ⟨357, false, (568319/1000000)⟩, ⟨127, true, (19783/100000)⟩, ⟨17, true, (177489/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 80, [78, 7, 3], ⟨15, true, (96809/200000)⟩⟩, ⟨.polynomial 62, [8, 24, 64], ⟨16, true, (13179/31250)⟩⟩, ⟨.polynomial 63, [15, 44, 74], ⟨235, true, (595307/1000000)⟩⟩, ⟨.polynomial 71, [30, 9, 7], ⟨124, true, (634763/1000000)⟩⟩, ⟨.polynomial 41, [31, 79, 21], ⟨249, true, (10169/20000)⟩⟩, ⟨.polynomial 75, [45, 11, 8], ⟨125, true, (570983/1000000)⟩⟩, ⟨.polynomial 42, [12, 32, 69], ⟨126, true, (243649/500000)⟩⟩, ⟨.polynomial 43, [33, 82, 37], ⟨269, true, (24339/62500)⟩⟩]
def state51 : List Endpoint := [⟨269, true, (24339/62500)⟩, ⟨126, true, (243649/500000)⟩, ⟨125, true, (570983/1000000)⟩, ⟨249, true, (10169/20000)⟩, ⟨124, true, (634763/1000000)⟩, ⟨235, true, (595307/1000000)⟩, ⟨16, true, (13179/31250)⟩, ⟨15, true, (96809/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 0, [52, 39, 49], ⟨134, true, (18489/25000)⟩⟩, ⟨.polynomial 44, [81, 52, 30], ⟨357, true, (21639/50000)⟩⟩, ⟨.polynomial 45, [82, 79, 30], ⟨359, true, (96063/250000)⟩⟩, ⟨.polynomial 46, [36, 19, 72], ⟨478, true, (175601/500000)⟩⟩, ⟨.polynomial 5, [12, 43, 40, 84, 63], ⟨36, true, (312659/1000000)⟩⟩, ⟨.polynomial 47, [13, 84, 41, 3, 64], ⟨37, true, (301269/1000000)⟩⟩, ⟨.polynomial 64, [11, 45, 43, 86, 65], ⟨236, true, (297733/1000000)⟩⟩, ⟨.polynomial 76, [11, 82, 91, 83, 26], ⟨245, true, (11771/62500)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (11771/62500)⟩, ⟨236, true, (297733/1000000)⟩, ⟨37, true, (301269/1000000)⟩, ⟨36, true, (312659/1000000)⟩, ⟨478, true, (175601/500000)⟩, ⟨359, true, (96063/250000)⟩, ⟨357, true, (21639/50000)⟩, ⟨134, true, (18489/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [15, 83, 40, 84, 26], ⟨45, true, (8769/50000)⟩⟩, ⟨.polynomial 49, [45, 81, 94, 18, 75], ⟨139, true, (174633/1000000)⟩⟩, ⟨.polynomial 65, [46, 81, 16, 89, 37], ⟨17, true, (44823/250000)⟩⟩, ⟨.polynomial 66, [48, 82, 12, 90, 38], ⟨127, true, (200211/1000000)⟩⟩, ⟨.polynomial 51, [11, 84, 2, 88, 71], ⟨149, true, (51539/500000)⟩⟩, ⟨.polynomial 8, [12, 84, 92, 62, 40], ⟨147, true, (198669/1000000)⟩⟩, ⟨.polynomial 52, [23, 85, 93, 44, 41], ⟨157, true, (5349/25000)⟩⟩, ⟨.polynomial 77, [99, 43, 15, 90, 35], ⟨469, true, (44689/250000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (44689/250000)⟩, ⟨157, true, (5349/25000)⟩, ⟨147, true, (198669/1000000)⟩, ⟨149, true, (51539/500000)⟩, ⟨127, true, (200211/1000000)⟩, ⟨17, true, (44823/250000)⟩, ⟨139, true, (174633/1000000)⟩, ⟨45, true, (8769/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨469, true, (44689/250000)⟩, ⟨157, true, (5349/25000)⟩, ⟨147, true, (198669/1000000)⟩, ⟨149, true, (51539/500000)⟩, ⟨127, true, (200211/1000000)⟩, ⟨17, true, (44823/250000)⟩, ⟨45, true, (8769/50000)⟩, ⟨245, true, (11771/62500)⟩, ⟨236, true, (297733/1000000)⟩, ⟨37, true, (301269/1000000)⟩, ⟨36, true, (312659/1000000)⟩, ⟨478, true, (175601/500000)⟩, ⟨359, true, (96063/250000)⟩, ⟨357, true, (21639/50000)⟩, ⟨134, true, (18489/25000)⟩, ⟨125, true, (570983/1000000)⟩, ⟨249, true, (10169/20000)⟩, ⟨235, true, (595307/1000000)⟩, ⟨35, true, (641841/1000000)⟩, ⟨135, true, (47943/62500)⟩, ⟨579, true, (85893/500000)⟩, ⟨357, false, (568319/1000000)⟩, ⟨569, false, (401759/1000000)⟩, ⟨156, false, (424953/1000000)⟩, ⟨26, true, (63281/500000)⟩, ⟨457, true, (114101/1000000)⟩, ⟨567, true, (83619/500000)⟩, ⟨56, true, (59739/250000)⟩, ⟨267, true, (49117/250000)⟩, ⟨247, true, (23881/100000)⟩, ⟨13, true, (236113/500000)⟩, ⟨123, true, (6387/12500)⟩, ⟨136, true, (179271/500000)⟩, ⟨236, false, (436983/1000000)⟩, ⟨146, true, (251011/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 24, 25, 26, 29, 33, 34, 40, 42, 45, 48, 50, 51, 52, 53, 55, 61, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [59, 34, 32, 54, 23], ⟨346, true, (133399/1000000)⟩⟩, ⟨.polynomial 11, [33, 66, 51, 19, 59, 28, 46], ⟨367, true, (43659/250000)⟩⟩, ⟨.polynomial 54, [8, 60, 27, 32, 67, 16, 40], ⟨47, true, (158553/1000000)⟩⟩, ⟨.polynomial 55, [30, 61, 29, 33, 68, 35, 41], ⟨67, true, (153499/1000000)⟩⟩, ⟨.polynomial 17, [11, 36, 58, 35, 67, 23, 43], ⟨256, true, (26581/125000)⟩⟩, ⟨.polynomial 78, [24, 68, 20, 4, 36, 59, 48], ⟨146, true, (64751/250000)⟩⟩, ⟨.polynomial 68, [75, 7, 37, 71, 72, 19, 52], ⟨257, true, (163133/1000000)⟩⟩, ⟨.polynomial 82, [24, 57, 66, 11, 2, 65, 40], ⟨157, true, (1341/6250)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (1341/6250)⟩, ⟨257, true, (163133/1000000)⟩, ⟨146, true, (64751/250000)⟩, ⟨256, true, (26581/125000)⟩, ⟨67, true, (153499/1000000)⟩, ⟨47, true, (158553/1000000)⟩, ⟨367, true, (43659/250000)⟩, ⟨346, true, (133399/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 58, [18, 35, 67], ⟨35, true, (128923/200000)⟩⟩, ⟨.polynomial 25, [74, 14, 1], ⟨15, true, (121713/250000)⟩⟩, ⟨.polynomial 69, [15, 6, 60], ⟨16, true, (425791/1000000)⟩⟩, ⟨.polynomial 59, [19, 74, 10], ⟨234, true, (131033/250000)⟩⟩, ⟨.polynomial 59, [56, 75, 11], ⟨236, false, (433591/1000000)⟩⟩, ⟨.polynomial 26, [21, 8, 72], ⟨235, true, (603381/1000000)⟩⟩, ⟨.polynomial 72, [43, 18, 16], ⟨124, true, (63769/100000)⟩⟩, ⟨.polynomial 70, [8, 19, 7], ⟨125, true, (36119/62500)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (36119/62500)⟩, ⟨124, true, (63769/100000)⟩, ⟨235, true, (603381/1000000)⟩, ⟨236, false, (433591/1000000)⟩, ⟨234, true, (131033/250000)⟩, ⟨16, true, (425791/1000000)⟩, ⟨15, true, (121713/250000)⟩, ⟨35, true, (128923/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [9, 78, 36], ⟨259, true, (427919/1000000)⟩⟩, ⟨.polynomial 60, [21, 45, 67], ⟨126, true, (489679/1000000)⟩⟩, ⟨.polynomial 74, [17, 50, 12], ⟨134, true, (150189/200000)⟩⟩, ⟨.polynomial 31, [78, 17, 45], ⟨357, true, (217437/500000)⟩⟩, ⟨.polynomial 33, [78, 18, 70], ⟨136, true, (90159/250000)⟩⟩, ⟨.polynomial 79, [47, 43], ⟨679, true, (101559/1000000)⟩⟩, ⟨.polynomial 34, [10], ⟨123, true, (131033/250000)⟩⟩, ⟨.polynomial 35, [13], ⟨13, true, (121713/250000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (121713/250000)⟩, ⟨123, true, (131033/250000)⟩, ⟨679, true, (101559/1000000)⟩, ⟨136, true, (90159/250000)⟩, ⟨357, true, (217437/500000)⟩, ⟨134, true, (150189/200000)⟩, ⟨126, true, (489679/1000000)⟩, ⟨259, true, (427919/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 16, 29, 89, 92, 31, 9], ⟨247, true, (30481/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 17, 30, 90, 49, 20, 7], ⟨267, true, (40223/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 25, 89, 34, 93, 17, 32], ⟨56, true, (60341/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 26, 90, 35, 62, 36, 24], ⟨67, true, (15547/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [72, 27, 91, 36, 70, 69], ⟨126, false, (668827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [73, 28, 92, 37, 13, 48, 84], ⟨156, true, (153019/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 29, 93, 38, 23, 10, 55], ⟨567, true, (42303/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [75, 30, 94, 39, 14, 43, 83], ⟨569, true, (40347/200000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (40347/200000)⟩, ⟨567, true, (42303/250000)⟩, ⟨156, true, (153019/500000)⟩, ⟨126, false, (668827/1000000)⟩, ⟨67, true, (15547/100000)⟩, ⟨56, true, (60341/250000)⟩, ⟨267, true, (40223/200000)⟩, ⟨247, true, (30481/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨569, true, (40347/200000)⟩, ⟨567, true, (42303/250000)⟩, ⟨156, true, (153019/500000)⟩, ⟨126, false, (668827/1000000)⟩, ⟨67, true, (15547/100000)⟩, ⟨56, true, (60341/250000)⟩, ⟨267, true, (40223/200000)⟩, ⟨247, true, (30481/125000)⟩, ⟨13, true, (121713/250000)⟩, ⟨123, true, (131033/250000)⟩, ⟨679, true, (101559/1000000)⟩, ⟨136, true, (90159/250000)⟩, ⟨134, true, (150189/200000)⟩, ⟨126, true, (489679/1000000)⟩, ⟨125, true, (36119/62500)⟩, ⟨235, true, (603381/1000000)⟩, ⟨236, false, (433591/1000000)⟩, ⟨16, true, (425791/1000000)⟩, ⟨35, true, (128923/200000)⟩, ⟨157, true, (1341/6250)⟩, ⟨257, true, (163133/1000000)⟩, ⟨146, true, (64751/250000)⟩, ⟨256, true, (26581/125000)⟩, ⟨367, true, (43659/250000)⟩, ⟨346, true, (133399/1000000)⟩, ⟨469, true, (44689/250000)⟩, ⟨149, true, (51539/500000)⟩, ⟨127, true, (200211/1000000)⟩, ⟨245, true, (11771/62500)⟩, ⟨236, true, (297733/1000000)⟩, ⟨478, true, (175601/500000)⟩, ⟨359, true, (96063/250000)⟩, ⟨249, true, (10169/20000)⟩, ⟨135, true, (47943/62500)⟩, ⟨357, false, (568319/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨159, false, (86784453/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 25, 26, 27, 30, 31, 32, 35, 36, 39, 40, 43, 44, 48, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [43, 59, 22, 29, 9, 38], ⟨136, false, (455979/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [41, 20, 28, 21, 64, 55, 22], ⟨467, true, (125841/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [5, 52, 8, 29, 30, 57, 56], ⟨457, true, (115429/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [6, 53, 9, 30, 35, 29, 28], ⟨479, true, (91049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 25, 15, 28, 73, 72, 70], ⟨26, true, (63379/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [44, 26, 16, 29, 66, 43], ⟨356, false, (103019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 8, 17, 65, 24, 14], ⟨36, true, (63377/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [45, 9, 18, 66, 22, 16], ⟨236, true, (2431/8000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (2431/8000)⟩, ⟨36, true, (63377/200000)⟩, ⟨356, false, (103019/500000)⟩, ⟨26, true, (63379/500000)⟩, ⟨479, true, (91049/500000)⟩, ⟨457, true, (115429/1000000)⟩, ⟨467, true, (125841/1000000)⟩, ⟨136, false, (455979/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [46, 10, 19, 67, 51, 22], ⟨256, false, (75489/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [47, 11, 20, 68, 48, 64], ⟨146, false, (186021/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [48, 12, 21, 69, 48], ⟨156, false, (422859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [49, 13, 22, 70, 48, 47], ⟨569, false, (9999/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [46, 13, 35, 71, 72, 65, 42], ⟨468, true, (33813/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 63, 36, 71, 21, 30], ⟨17, true, (186139/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [13, 64, 37, 72, 23, 27], ⟨127, true, (206773/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 65, 38, 73, 53, 9], ⟨357, false, (70123/125000)⟩⟩]
def state59 : List Endpoint := [⟨357, false, (70123/125000)⟩, ⟨127, true, (206773/1000000)⟩, ⟨17, true, (186139/1000000)⟩, ⟨468, true, (33813/250000)⟩, ⟨569, false, (9999/25000)⟩, ⟨156, false, (422859/1000000)⟩, ⟨146, false, (186021/500000)⟩, ⟨256, false, (75489/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 66, 39, 74, 28, 37], ⟨147, true, (41197/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 67, 40, 75, 50, 19], ⟨157, true, (218871/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 68, 41, 76, 49, 69, 18], ⟨579, true, (8729/50000)⟩⟩, ⟨.polynomial 37, [20, 69], ⟨135, true, (384531/500000)⟩⟩, ⟨.polynomial 38, [13, 25, 79], ⟨35, true, (651249/1000000)⟩⟩, ⟨.polynomial 80, [86, 7, 3], ⟨15, true, (49801/100000)⟩⟩, ⟨.polynomial 62, [8, 26, 72], ⟨16, true, (434609/1000000)⟩⟩, ⟨.polynomial 63, [15, 45, 82], ⟨235, true, (609523/1000000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (609523/1000000)⟩, ⟨16, true, (434609/1000000)⟩, ⟨15, true, (49801/100000)⟩, ⟨35, true, (651249/1000000)⟩, ⟨135, true, (384531/500000)⟩, ⟨579, true, (8729/50000)⟩, ⟨157, true, (218871/1000000)⟩, ⟨147, true, (41197/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [31, 9, 7], ⟨124, true, (328303/500000)⟩⟩, ⟨.polynomial 41, [32, 87, 21], ⟨249, true, (259473/500000)⟩⟩, ⟨.polynomial 75, [46, 11, 8], ⟨125, true, (588777/1000000)⟩⟩, ⟨.polynomial 42, [12, 33, 77], ⟨126, true, (62611/125000)⟩⟩, ⟨.polynomial 43, [34, 90, 38], ⟨269, true, (197837/500000)⟩⟩, ⟨.polynomial 0, [53, 40, 50], ⟨134, true, (753039/1000000)⟩⟩, ⟨.polynomial 44, [89, 53, 31], ⟨357, true, (27303/62500)⟩⟩, ⟨.polynomial 45, [90, 87, 31], ⟨359, true, (77547/200000)⟩⟩]
def state61 : List Endpoint := [⟨359, true, (77547/200000)⟩, ⟨357, true, (27303/62500)⟩, ⟨134, true, (753039/1000000)⟩, ⟨269, true, (197837/500000)⟩, ⟨126, true, (62611/125000)⟩, ⟨125, true, (588777/1000000)⟩, ⟨249, true, (259473/500000)⟩, ⟨124, true, (328303/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨359, true, (77547/200000)⟩, ⟨357, true, (27303/62500)⟩, ⟨134, true, (753039/1000000)⟩, ⟨269, true, (197837/500000)⟩, ⟨126, true, (62611/125000)⟩, ⟨125, true, (588777/1000000)⟩, ⟨249, true, (259473/500000)⟩, ⟨124, true, (328303/500000)⟩, ⟨235, true, (609523/1000000)⟩, ⟨16, true, (434609/1000000)⟩, ⟨15, true, (49801/100000)⟩, ⟨35, true, (651249/1000000)⟩, ⟨135, true, (384531/500000)⟩, ⟨579, true, (8729/50000)⟩, ⟨357, false, (70123/125000)⟩, ⟨468, true, (33813/250000)⟩, ⟨569, false, (9999/25000)⟩, ⟨156, false, (422859/1000000)⟩, ⟨146, false, (186021/500000)⟩, ⟨256, false, (75489/250000)⟩, ⟨26, true, (63379/500000)⟩, ⟨457, true, (115429/1000000)⟩, ⟨467, true, (125841/1000000)⟩, ⟨136, false, (455979/1000000)⟩, ⟨569, true, (40347/200000)⟩, ⟨567, true, (42303/250000)⟩, ⟨156, true, (153019/500000)⟩, ⟨56, true, (60341/250000)⟩, ⟨267, true, (40223/200000)⟩, ⟨247, true, (30481/125000)⟩, ⟨13, true, (121713/250000)⟩, ⟨123, true, (131033/250000)⟩, ⟨136, true, (90159/250000)⟩, ⟨236, false, (433591/1000000)⟩, ⟨146, true, (64751/250000)⟩, ⟨27, true, (20341/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 21, 22, 23, 27, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 43, 48, 53, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 46, [22, 15, 46], ⟨478, true, (354093/1000000)⟩⟩, ⟨.polynomial 5, [12, 33, 31, 58, 37], ⟨36, true, (63923/200000)⟩⟩, ⟨.polynomial 47, [13, 58, 32, 3, 38], ⟨37, true, (311749/1000000)⟩⟩, ⟨.polynomial 64, [11, 35, 34, 60, 39], ⟨236, true, (153201/500000)⟩⟩, ⟨.polynomial 76, [11, 56, 65, 57, 22], ⟨245, true, (39001/200000)⟩⟩, ⟨.polynomial 81, [15, 57, 32, 58, 22], ⟨45, true, (22503/125000)⟩⟩, ⟨.polynomial 49, [36, 55, 68, 18, 49], ⟨139, true, (44243/250000)⟩⟩, ⟨.polynomial 65, [37, 55, 16, 63, 30], ⟨17, true, (93969/500000)⟩⟩]
def state62 : List Endpoint := [⟨17, true, (93969/500000)⟩, ⟨139, true, (44243/250000)⟩, ⟨45, true, (22503/125000)⟩, ⟨245, true, (39001/200000)⟩, ⟨236, true, (153201/500000)⟩, ⟨37, true, (311749/1000000)⟩, ⟨36, true, (63923/200000)⟩, ⟨478, true, (354093/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [39, 56, 12, 64, 31], ⟨127, true, (209059/1000000)⟩⟩, ⟨.polynomial 51, [11, 58, 2, 62, 45], ⟨149, true, (104837/1000000)⟩⟩, ⟨.polynomial 8, [12, 58, 66, 44, 33], ⟨147, true, (206413/1000000)⟩⟩, ⟨.polynomial 52, [23, 59, 67, 37, 34], ⟨157, true, (219273/1000000)⟩⟩, ⟨.polynomial 77, [73, 36, 15, 64, 31], ⟨469, true, (183997/1000000)⟩⟩, ⟨.polynomial 73, [70, 47, 45, 65, 30], ⟨346, true, (68139/500000)⟩⟩, ⟨.polynomial 11, [46, 77, 62, 25, 70, 41, 57], ⟨367, true, (44149/250000)⟩⟩, ⟨.polynomial 54, [9, 71, 36, 45, 78, 17, 51], ⟨47, true, (163117/1000000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (163117/1000000)⟩, ⟨367, true, (44149/250000)⟩, ⟨346, true, (68139/500000)⟩, ⟨469, true, (183997/1000000)⟩, ⟨157, true, (219273/1000000)⟩, ⟨147, true, (206413/1000000)⟩, ⟨149, true, (104837/1000000)⟩, ⟨127, true, (209059/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [43, 72, 41, 46, 79, 48, 52], ⟨67, true, (19733/125000)⟩⟩, ⟨.polynomial 17, [12, 49, 69, 48, 78, 29, 54], ⟨256, true, (217449/1000000)⟩⟩, ⟨.polynomial 83, [85, 52, 48, 79, 82, 4, 58], ⟨46, true, (62151/500000)⟩⟩, ⟨.polynomial 78, [31, 80, 24, 5, 50, 71, 60], ⟨146, true, (133139/500000)⟩⟩, ⟨.polynomial 68, [87, 8, 51, 83, 84, 21, 64], ⟨257, true, (166311/1000000)⟩⟩, ⟨.polynomial 82, [29, 69, 78, 12, 3, 77, 54], ⟨157, true, (27777/125000)⟩⟩, ⟨.polynomial 58, [20, 49, 79], ⟨35, true, (653979/1000000)⟩⟩, ⟨.polynomial 25, [86, 15, 1], ⟨15, true, (251577/500000)⟩⟩]
def state64 : List Endpoint := [⟨15, true, (251577/500000)⟩, ⟨35, true, (653979/1000000)⟩, ⟨157, true, (27777/125000)⟩, ⟨257, true, (166311/1000000)⟩, ⟨146, true, (133139/500000)⟩, ⟨46, true, (62151/500000)⟩, ⟨256, true, (217449/1000000)⟩, ⟨67, true, (19733/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [16, 7, 72], ⟨16, true, (219401/500000)⟩⟩, ⟨.polynomial 59, [21, 86, 11], ⟨234, true, (1674/3125)⟩⟩, ⟨.polynomial 59, [68, 87, 12], ⟨236, false, (53839/125000)⟩⟩, ⟨.polynomial 26, [23, 9, 84], ⟨235, true, (616851/1000000)⟩⟩, ⟨.polynomial 72, [57, 19, 17], ⟨124, true, (16483/25000)⟩⟩, ⟨.polynomial 70, [8, 20, 7], ⟨125, true, (298793/500000)⟩⟩, ⟨.polynomial 27, [9, 90, 43], ⟨259, true, (433891/1000000)⟩⟩, ⟨.polynomial 60, [22, 59, 79], ⟨126, true, (251587/500000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (251587/500000)⟩, ⟨259, true, (433891/1000000)⟩, ⟨125, true, (298793/500000)⟩, ⟨124, true, (16483/25000)⟩, ⟨235, true, (616851/1000000)⟩, ⟨236, false, (53839/125000)⟩, ⟨234, true, (1674/3125)⟩, ⟨16, true, (219401/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [18, 64, 12], ⟨134, true, (95399/125000)⟩⟩, ⟨.polynomial 31, [90, 18, 58], ⟨357, true, (54851/125000)⟩⟩, ⟨.polynomial 33, [90, 19, 82], ⟨136, true, (90649/250000)⟩⟩, ⟨.polynomial 79, [60, 51], ⟨679, true, (20611/200000)⟩⟩, ⟨.polynomial 34, [10], ⟨123, true, (1674/3125)⟩⟩, ⟨.polynomial 35, [13], ⟨13, true, (251577/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [81, 16, 30, 101, 104, 33, 9], ⟨247, true, (248969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 17, 31, 102, 59, 21, 7], ⟨267, true, (25703/125000)⟩⟩]
def state66 : List Endpoint := [⟨267, true, (25703/125000)⟩, ⟨247, true, (248969/1000000)⟩, ⟨13, true, (251577/500000)⟩, ⟨123, true, (1674/3125)⟩, ⟨679, true, (20611/200000)⟩, ⟨136, true, (90649/250000)⟩, ⟨357, true, (54851/125000)⟩, ⟨134, true, (95399/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨267, true, (25703/125000)⟩, ⟨247, true, (248969/1000000)⟩, ⟨13, true, (251577/500000)⟩, ⟨123, true, (1674/3125)⟩, ⟨679, true, (20611/200000)⟩, ⟨136, true, (90649/250000)⟩, ⟨357, true, (54851/125000)⟩, ⟨134, true, (95399/125000)⟩, ⟨126, true, (251587/500000)⟩, ⟨259, true, (433891/1000000)⟩, ⟨125, true, (298793/500000)⟩, ⟨235, true, (616851/1000000)⟩, ⟨236, false, (53839/125000)⟩, ⟨16, true, (219401/500000)⟩, ⟨35, true, (653979/1000000)⟩, ⟨157, true, (27777/125000)⟩, ⟨257, true, (166311/1000000)⟩, ⟨146, true, (133139/500000)⟩, ⟨46, true, (62151/500000)⟩, ⟨256, true, (217449/1000000)⟩, ⟨47, true, (163117/1000000)⟩, ⟨367, true, (44149/250000)⟩, ⟨346, true, (68139/500000)⟩, ⟨469, true, (183997/1000000)⟩, ⟨149, true, (104837/1000000)⟩, ⟨127, true, (209059/1000000)⟩, ⟨17, true, (93969/500000)⟩, ⟨45, true, (22503/125000)⟩, ⟨245, true, (39001/200000)⟩, ⟨236, true, (153201/500000)⟩, ⟨37, true, (311749/1000000)⟩, ⟨478, true, (354093/1000000)⟩, ⟨359, true, (77547/200000)⟩, ⟨249, true, (259473/500000)⟩, ⟨135, true, (384531/500000)⟩, ⟨357, false, (70123/125000)⟩, ⟨457, true, (115429/1000000)⟩, ⟨27, true, (20341/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 37, 39, 40, 46, 52, 54, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 15, 26, 65, 18, 54, 17], ⟨467, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 23, 64, 30, 68, 15, 28], ⟨56, true, (61211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 24, 65, 31, 39, 32, 22], ⟨67, true, (159813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [47, 25, 66, 32, 45, 44], ⟨126, false, (166251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 26, 67, 33, 14, 38, 59], ⟨156, true, (156181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 27, 68, 34, 21, 11, 41], ⟨567, true, (171503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [50, 28, 69, 35, 15, 38, 58], ⟨569, true, (5123/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [50, 66, 26, 36, 10, 45], ⟨136, false, (89793/200000)⟩⟩]
def state67 : List Endpoint := [⟨136, false, (89793/200000)⟩, ⟨569, true, (5123/25000)⟩, ⟨567, true, (171503/1000000)⟩, ⟨156, true, (156181/500000)⟩, ⟨126, false, (166251/250000)⟩, ⟨67, true, (159813/1000000)⟩, ⟨56, true, (61211/250000)⟩, ⟨467, true, (31989/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [4, 58, 8, 33, 36, 63, 62], ⟨457, true, (116697/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [5, 59, 9, 34, 42, 33, 32], ⟨479, true, (37527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 27, 15, 32, 79, 78, 76], ⟨26, true, (126941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [50, 28, 16, 33, 72, 49], ⟨356, false, (196527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 7, 17, 71, 26, 14], ⟨36, true, (32393/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [51, 8, 18, 72, 24, 16], ⟨236, true, (156011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [52, 9, 19, 73, 57, 24], ⟨256, false, (37273/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [53, 10, 20, 74, 54, 70], ⟨146, false, (73961/200000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (73961/200000)⟩, ⟨256, false, (37273/125000)⟩, ⟨236, true, (156011/500000)⟩, ⟨36, true, (32393/100000)⟩, ⟨356, false, (196527/1000000)⟩, ⟨26, true, (126941/1000000)⟩, ⟨479, true, (37527/200000)⟩, ⟨457, true, (116697/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [54, 11, 21, 75, 54], ⟨156, false, (420899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [52, 11, 38, 76, 77, 70, 48], ⟨468, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 68, 39, 76, 20, 31], ⟨17, true, (195119/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 69, 40, 77, 22, 27], ⟨127, true, (215191/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 70, 41, 78, 58, 8], ⟨357, false, (138521/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 71, 42, 79, 28, 38], ⟨147, true, (213247/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 72, 43, 80, 56, 17], ⟨157, true, (224009/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 73, 44, 81, 55, 74, 16], ⟨579, true, (35447/200000)⟩⟩]
def state69 : List Endpoint := [⟨579, true, (35447/200000)⟩, ⟨157, true, (224009/1000000)⟩, ⟨147, true, (213247/1000000)⟩, ⟨357, false, (138521/250000)⟩, ⟨127, true, (215191/1000000)⟩, ⟨17, true, (195119/1000000)⟩, ⟨468, true, (34071/250000)⟩, ⟨156, false, (420899/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 37, [18, 74], ⟨135, true, (771353/1000000)⟩⟩, ⟨.polynomial 38, [12, 23, 84], ⟨35, true, (330887/500000)⟩⟩, ⟨.polynomial 84, [46, 7, 4], ⟨14, true, (571483/1000000)⟩⟩, ⟨.polynomial 62, [8, 24, 77], ⟨16, true, (111983/250000)⟩⟩, ⟨.polynomial 63, [14, 47, 87], ⟨235, true, (622471/1000000)⟩⟩, ⟨.polynomial 71, [30, 9, 7], ⟨124, true, (677407/1000000)⟩⟩, ⟨.polynomial 41, [31, 92, 20], ⟨249, true, (132401/250000)⟩⟩, ⟨.polynomial 75, [47, 11, 8], ⟨125, true, (605511/1000000)⟩⟩]
def state70 : List Endpoint := [⟨125, true, (605511/1000000)⟩, ⟨249, true, (132401/250000)⟩, ⟨124, true, (677407/1000000)⟩, ⟨235, true, (622471/1000000)⟩, ⟨16, true, (111983/250000)⟩, ⟨14, true, (571483/1000000)⟩, ⟨35, true, (330887/500000)⟩, ⟨135, true, (771353/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨125, true, (605511/1000000)⟩, ⟨249, true, (132401/250000)⟩, ⟨124, true, (677407/1000000)⟩, ⟨235, true, (622471/1000000)⟩, ⟨16, true, (111983/250000)⟩, ⟨14, true, (571483/1000000)⟩, ⟨35, true, (330887/500000)⟩, ⟨135, true, (771353/1000000)⟩, ⟨579, true, (35447/200000)⟩, ⟨357, false, (138521/250000)⟩, ⟨127, true, (215191/1000000)⟩, ⟨468, true, (34071/250000)⟩, ⟨156, false, (420899/1000000)⟩, ⟨146, false, (73961/200000)⟩, ⟨256, false, (37273/125000)⟩, ⟨26, true, (126941/1000000)⟩, ⟨457, true, (116697/1000000)⟩, ⟨136, false, (89793/200000)⟩, ⟨569, true, (5123/25000)⟩, ⟨567, true, (171503/1000000)⟩, ⟨156, true, (156181/500000)⟩, ⟨56, true, (61211/250000)⟩, ⟨467, true, (31989/250000)⟩, ⟨267, true, (25703/125000)⟩, ⟨247, true, (248969/1000000)⟩, ⟨13, true, (251577/500000)⟩, ⟨123, true, (1674/3125)⟩, ⟨679, true, (20611/200000)⟩, ⟨136, true, (90649/250000)⟩, ⟨236, false, (53839/125000)⟩, ⟨146, true, (133139/500000)⟩, ⟨46, true, (62151/500000)⟩, ⟨367, true, (44149/250000)⟩, ⟨346, true, (68139/500000)⟩, ⟨27, true, (20341/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 44, 49, 50, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 42, [10, 23, 47], ⟨126, true, (102763/200000)⟩⟩, ⟨.polynomial 43, [24, 59, 28], ⟨269, true, (401679/1000000)⟩⟩, ⟨.polynomial 0, [35, 30, 32], ⟨134, true, (23911/31250)⟩⟩, ⟨.polynomial 44, [59, 35, 22], ⟨357, true, (441099/1000000)⟩⟩, ⟨.polynomial 45, [60, 57, 22], ⟨359, true, (9773/25000)⟩⟩, ⟨.polynomial 46, [27, 16, 50], ⟨478, true, (8931/25000)⟩⟩, ⟨.polynomial 5, [12, 34, 31, 62, 41], ⟨36, true, (65431/200000)⟩⟩, ⟨.polynomial 47, [13, 62, 32, 3, 42], ⟨37, true, (323431/1000000)⟩⟩]
def state71 : List Endpoint := [⟨37, true, (323431/1000000)⟩, ⟨36, true, (65431/200000)⟩, ⟨478, true, (8931/25000)⟩, ⟨359, true, (9773/25000)⟩, ⟨357, true, (441099/1000000)⟩, ⟨134, true, (23911/31250)⟩, ⟨269, true, (401679/1000000)⟩, ⟨126, true, (102763/200000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [11, 36, 34, 64, 43], ⟨236, true, (314347/1000000)⟩⟩, ⟨.polynomial 85, [14, 60, 40, 61, 22], ⟨45, true, (11577/62500)⟩⟩, ⟨.polynomial 76, [12, 61, 69, 62, 23], ⟨245, true, (25177/125000)⟩⟩, ⟨.polynomial 49, [36, 59, 71, 18, 53], ⟨139, true, (22449/125000)⟩⟩, ⟨.polynomial 65, [37, 59, 16, 67, 29], ⟨17, true, (19701/100000)⟩⟩, ⟨.polynomial 66, [39, 60, 12, 68, 30], ⟨127, true, (43479/200000)⟩⟩, ⟨.polynomial 51, [11, 62, 2, 66, 49], ⟨149, true, (26623/250000)⟩⟩, ⟨.polynomial 8, [12, 62, 70, 45, 32], ⟨147, true, (213653/1000000)⟩⟩]
def state72 : List Endpoint := [⟨147, true, (213653/1000000)⟩, ⟨149, true, (26623/250000)⟩, ⟨127, true, (43479/200000)⟩, ⟨17, true, (19701/100000)⟩, ⟨139, true, (22449/125000)⟩, ⟨245, true, (25177/125000)⟩, ⟨45, true, (11577/62500)⟩, ⟨236, true, (314347/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 52, [23, 63, 71, 36, 33], ⟨157, true, (56121/250000)⟩⟩, ⟨.polynomial 77, [76, 35, 15, 68, 31], ⟨469, true, (18919/100000)⟩⟩, ⟨.polynomial 73, [74, 48, 46, 69, 30], ⟨346, true, (138953/1000000)⟩⟩, ⟨.polynomial 11, [47, 80, 66, 25, 74, 40, 61], ⟨367, true, (89423/500000)⟩⟩, ⟨.polynomial 54, [10, 75, 36, 45, 81, 17, 55], ⟨47, true, (16783/100000)⟩⟩, ⟨.polynomial 55, [42, 76, 40, 46, 82, 49, 56], ⟨67, true, (162903/1000000)⟩⟩, ⟨.polynomial 17, [11, 50, 73, 48, 81, 29, 58], ⟨256, true, (44401/200000)⟩⟩, ⟨.polynomial 83, [88, 53, 48, 82, 85, 4, 62], ⟨46, true, (128001/1000000)⟩⟩]
def state73 : List Endpoint := [⟨46, true, (128001/1000000)⟩, ⟨256, true, (44401/200000)⟩, ⟨67, true, (162903/1000000)⟩, ⟨47, true, (16783/100000)⟩, ⟨367, true, (89423/500000)⟩, ⟨346, true, (138953/1000000)⟩, ⟨469, true, (18919/100000)⟩, ⟨157, true, (56121/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 78, [31, 83, 24, 5, 50, 75, 64], ⟨146, true, (273167/1000000)⟩⟩, ⟨.polynomial 68, [90, 8, 51, 86, 87, 21, 68], ⟨257, true, (169271/1000000)⟩⟩, ⟨.polynomial 82, [29, 73, 82, 12, 3, 81, 55], ⟨157, true, (1433/6250)⟩⟩, ⟨.polynomial 58, [20, 48, 83], ⟨35, true, (664999/1000000)⟩⟩, ⟨.polynomial 25, [89, 15, 1], ⟨15, true, (51929/100000)⟩⟩, ⟨.polynomial 69, [16, 7, 76], ⟨16, true, (452913/1000000)⟩⟩, ⟨.polynomial 59, [21, 89, 11], ⟨234, true, (5463/10000)⟩⟩, ⟨.polynomial 59, [72, 90, 12], ⟨236, false, (428037/1000000)⟩⟩]
def state74 : List Endpoint := [⟨236, false, (428037/1000000)⟩, ⟨234, true, (5463/10000)⟩, ⟨16, true, (452913/1000000)⟩, ⟨15, true, (51929/100000)⟩, ⟨35, true, (664999/1000000)⟩, ⟨157, true, (1433/6250)⟩, ⟨257, true, (169271/1000000)⟩, ⟨146, true, (273167/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨236, false, (428037/1000000)⟩, ⟨234, true, (5463/10000)⟩, ⟨16, true, (452913/1000000)⟩, ⟨15, true, (51929/100000)⟩, ⟨35, true, (664999/1000000)⟩, ⟨157, true, (1433/6250)⟩, ⟨257, true, (169271/1000000)⟩, ⟨146, true, (273167/1000000)⟩, ⟨46, true, (128001/1000000)⟩, ⟨256, true, (44401/200000)⟩, ⟨47, true, (16783/100000)⟩, ⟨367, true, (89423/500000)⟩, ⟨346, true, (138953/1000000)⟩, ⟨469, true, (18919/100000)⟩, ⟨147, true, (213653/1000000)⟩, ⟨149, true, (26623/250000)⟩, ⟨127, true, (43479/200000)⟩, ⟨17, true, (19701/100000)⟩, ⟨245, true, (25177/125000)⟩, ⟨45, true, (11577/62500)⟩, ⟨236, true, (314347/1000000)⟩, ⟨37, true, (323431/1000000)⟩, ⟨478, true, (8931/25000)⟩, ⟨359, true, (9773/25000)⟩, ⟨249, true, (132401/250000)⟩, ⟨135, true, (771353/1000000)⟩, ⟨579, true, (35447/200000)⟩, ⟨357, false, (138521/250000)⟩, ⟨26, true, (126941/1000000)⟩, ⟨457, true, (116697/1000000)⟩, ⟨567, true, (171503/1000000)⟩, ⟨267, true, (25703/125000)⟩, ⟨247, true, (248969/1000000)⟩, ⟨136, true, (90649/250000)⟩, ⟨27, true, (20341/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 33, 39, 40, 41, 47, 48, 51, 55, 56, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 26, [20, 9, 55], ⟨235, true, (78669/125000)⟩⟩, ⟨.polynomial 72, [33, 17, 15], ⟨124, true, (680017/1000000)⟩⟩, ⟨.polynomial 70, [8, 18, 7], ⟨125, true, (307973/500000)⟩⟩, ⟨.polynomial 27, [9, 60, 29], ⟨259, true, (219753/500000)⟩⟩, ⟨.polynomial 60, [20, 35, 51], ⟨126, true, (516019/1000000)⟩⟩, ⟨.polynomial 74, [17, 38, 12], ⟨134, true, (193679/250000)⟩⟩, ⟨.polynomial 31, [61, 17, 36], ⟨357, true, (443349/1000000)⟩⟩, ⟨.polynomial 33, [61, 18, 54], ⟨136, true, (182423/500000)⟩⟩]
def state75 : List Endpoint := [⟨136, true, (182423/500000)⟩, ⟨357, true, (443349/1000000)⟩, ⟨134, true, (193679/250000)⟩, ⟨126, true, (516019/1000000)⟩, ⟨259, true, (219753/500000)⟩, ⟨125, true, (307973/500000)⟩, ⟨124, true, (680017/1000000)⟩, ⟨235, true, (78669/125000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 34, [9], ⟨123, true, (5463/10000)⟩⟩, ⟨.polynomial 35, [12], ⟨13, true, (51929/100000)⟩⟩, ⟨.polynomial 86, [4], ⟨145, false, (56321/250000)⟩⟩, ⟨.polynomial 87, [36], ⟨345, false, (228647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 17, 29, 72, 75, 30, 10], ⟨247, true, (127037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 18, 30, 73, 41, 22, 8], ⟨267, true, (210143/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 19, 31, 74, 22, 65, 21], ⟨467, true, (65273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 27, 73, 35, 77, 19, 34], ⟨56, true, (248937/1000000)⟩⟩]
def state76 : List Endpoint := [⟨56, true, (248937/1000000)⟩, ⟨467, true, (65273/500000)⟩, ⟨267, true, (210143/1000000)⟩, ⟨247, true, (127037/500000)⟩, ⟨345, false, (228647/1000000)⟩, ⟨145, false, (56321/250000)⟩, ⟨13, true, (51929/100000)⟩, ⟨123, true, (5463/10000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 28, 74, 36, 50, 37, 26], ⟨67, true, (164443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [58, 29, 75, 37, 56, 55], ⟨126, false, (661451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 30, 76, 38, 15, 43, 70], ⟨156, true, (39809/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 31, 77, 39, 25, 12, 48], ⟨567, true, (86897/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 32, 78, 40, 16, 43, 69], ⟨569, true, (207933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,3, true⟩, [61, 76, 30, 41, 85, 65], ⟨36, false, (15573/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [62, 77, 31, 42, 13, 57], ⟨136, false, (8847/20000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [5, 70, 9, 39, 41, 75, 74], ⟨457, true, (23587/200000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (23587/200000)⟩, ⟨136, false, (8847/20000)⟩, ⟨36, false, (15573/31250)⟩, ⟨569, true, (207933/1000000)⟩, ⟨567, true, (86897/500000)⟩, ⟨156, true, (39809/125000)⟩, ⟨126, false, (661451/1000000)⟩, ⟨67, true, (164443/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [6, 71, 10, 40, 48, 39, 37], ⟨479, true, (193161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [61, 32, 17, 37, 61], ⟨346, false, (119241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [62, 33, 18, 38, 14, 15], ⟨456, false, (132939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 8, 19, 82, 31, 17], ⟨36, true, (82977/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [63, 9, 20, 83, 72, 31], ⟨56, false, (363549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [64, 10, 21, 84, 28, 20], ⟨236, true, (4999/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [65, 11, 22, 85, 70, 27], ⟨256, false, (294303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [66, 12, 23, 86, 67, 83], ⟨146, false, (183619/500000)⟩⟩]
def state78 : List Endpoint := [⟨146, false, (183619/500000)⟩, ⟨256, false, (294303/1000000)⟩, ⟨236, true, (4999/15625)⟩, ⟨56, false, (363549/1000000)⟩, ⟨36, true, (82977/250000)⟩, ⟨456, false, (132939/1000000)⟩, ⟨346, false, (119241/500000)⟩, ⟨479, true, (193161/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [67, 13, 24, 87, 67], ⟨156, false, (418649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [60, 13, 44, 88, 89, 83, 55], ⟨468, true, (137351/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [11, 81, 45, 88, 77, 12], ⟨37, false, (487247/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 82, 46, 89, 25, 37], ⟨17, true, (51099/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [13, 83, 47, 90, 37, 74, 94], ⟨247, false, (186769/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [14, 84, 48, 91, 36, 74, 46], ⟨257, false, (149441/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [15, 85, 49, 92, 29, 33], ⟨127, true, (111671/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [16, 86, 50, 93, 75, 13], ⟨347, false, (139521/250000)⟩⟩]
def state79 : List Endpoint := [⟨347, false, (139521/250000)⟩, ⟨127, true, (111671/500000)⟩, ⟨257, false, (149441/500000)⟩, ⟨247, false, (186769/500000)⟩, ⟨17, true, (51099/250000)⟩, ⟨37, false, (487247/1000000)⟩, ⟨468, true, (137351/1000000)⟩, ⟨156, false, (418649/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨347, false, (139521/250000)⟩, ⟨127, true, (111671/500000)⟩, ⟨257, false, (149441/500000)⟩, ⟨247, false, (186769/500000)⟩, ⟨17, true, (51099/250000)⟩, ⟨37, false, (487247/1000000)⟩, ⟨468, true, (137351/1000000)⟩, ⟨156, false, (418649/1000000)⟩, ⟨146, false, (183619/500000)⟩, ⟨256, false, (294303/1000000)⟩, ⟨236, true, (4999/15625)⟩, ⟨56, false, (363549/1000000)⟩, ⟨36, true, (82977/250000)⟩, ⟨456, false, (132939/1000000)⟩, ⟨479, true, (193161/1000000)⟩, ⟨457, true, (23587/200000)⟩, ⟨136, false, (8847/20000)⟩, ⟨569, true, (207933/1000000)⟩, ⟨567, true, (86897/500000)⟩, ⟨156, true, (39809/125000)⟩, ⟨67, true, (164443/1000000)⟩, ⟨56, true, (248937/1000000)⟩, ⟨467, true, (65273/500000)⟩, ⟨267, true, (210143/1000000)⟩, ⟨247, true, (127037/500000)⟩, ⟨13, true, (51929/100000)⟩, ⟨123, true, (5463/10000)⟩, ⟨136, true, (182423/500000)⟩, ⟨134, true, (193679/250000)⟩, ⟨236, false, (428037/1000000)⟩, ⟨157, true, (1433/6250)⟩, ⟨257, true, (169271/1000000)⟩, ⟨146, true, (273167/1000000)⟩, ⟨46, true, (128001/1000000)⟩, ⟨256, true, (44401/200000)⟩, ⟨47, true, (16783/100000)⟩, ⟨367, true, (89423/500000)⟩, ⟨346, true, (138953/1000000)⟩, ⟨359, true, (9773/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 34, 40, 45, 46, 47, 48, 49, 50, 51, 52, 63, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 50, 36, 56, 28, 32], ⟨147, true, (220307/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 51, 37, 57, 39, 52, 18], ⟨579, true, (89899/500000)⟩⟩, ⟨.polynomial 88, [14, 35, 39], ⟨34, true, (299431/500000)⟩⟩, ⟨.polynomial 38, [15, 24, 60], ⟨35, true, (134769/200000)⟩⟩, ⟨.polynomial 84, [39, 8, 3], ⟨14, true, (592533/1000000)⟩⟩, ⟨.polynomial 62, [9, 25, 55], ⟨16, true, (461839/1000000)⟩⟩, ⟨.polynomial 40, [16, 66, 43], ⟨234, true, (551889/1000000)⟩⟩, ⟨.polynomial 63, [17, 41, 64], ⟨235, true, (634941/1000000)⟩⟩]
def state80 : List Endpoint := [⟨235, true, (634941/1000000)⟩, ⟨234, true, (551889/1000000)⟩, ⟨16, true, (461839/1000000)⟩, ⟨14, true, (592533/1000000)⟩, ⟨35, true, (134769/200000)⟩, ⟨34, true, (299431/500000)⟩, ⟨579, true, (89899/500000)⟩, ⟨147, true, (220307/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 71, [32, 9, 7], ⟨124, true, (697723/1000000)⟩⟩, ⟨.polynomial 75, [40, 10, 39], ⟨125, true, (621893/1000000)⟩⟩, ⟨.polynomial 42, [11, 33, 60], ⟨126, true, (105297/200000)⟩⟩, ⟨.polynomial 0, [48, 38, 43], ⟨134, true, (388483/500000)⟩⟩, ⟨.polynomial 1, [69, 39, 31], ⟨135, true, (388159/500000)⟩⟩, ⟨.polynomial 44, [70, 49, 31], ⟨357, true, (11141/25000)⟩⟩, ⟨.polynomial 46, [36, 20, 62], ⟨478, true, (360897/1000000)⟩⟩, ⟨.polynomial 89, [79, 6, 78, 8, 57], ⟨24, true, (44021/250000)⟩⟩]
def state81 : List Endpoint := [⟨24, true, (44021/250000)⟩, ⟨478, true, (360897/1000000)⟩, ⟨357, true, (11141/25000)⟩, ⟨135, true, (388159/500000)⟩, ⟨134, true, (388483/500000)⟩, ⟨126, true, (105297/200000)⟩, ⟨125, true, (621893/1000000)⟩, ⟨124, true, (697723/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 5, [12, 43, 41, 73, 55], ⟨36, true, (335591/1000000)⟩⟩, ⟨.polynomial 47, [13, 73, 42, 3, 56], ⟨37, true, (335523/1000000)⟩⟩, ⟨.polynomial 64, [10, 45, 44, 75, 57], ⟨236, true, (161131/500000)⟩⟩, ⟨.polynomial 90, [11, 75, 45, 5, 58], ⟨237, true, (43141/125000)⟩⟩, ⟨.polynomial 85, [15, 73, 53, 74, 28], ⟨45, true, (96551/500000)⟩⟩, ⟨.polynomial 76, [12, 74, 81, 75, 29], ⟨245, true, (207969/1000000)⟩⟩, ⟨.polynomial 91, [69, 24, 84, 14, 8], ⟨25, false, (455343/1000000)⟩⟩, ⟨.polynomial 49, [48, 74, 84, 10, 68], ⟨139, true, (36513/200000)⟩⟩]
def state82 : List Endpoint := [⟨139, true, (36513/200000)⟩, ⟨25, false, (455343/1000000)⟩, ⟨245, true, (207969/1000000)⟩, ⟨45, true, (96551/500000)⟩, ⟨237, true, (43141/125000)⟩, ⟨236, true, (161131/500000)⟩, ⟨37, true, (335523/1000000)⟩, ⟨36, true, (335591/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 65, [49, 74, 18, 80, 40], ⟨17, true, (206273/1000000)⟩⟩, ⟨.polynomial 66, [51, 75, 14, 81, 41], ⟨127, true, (225543/1000000)⟩⟩, ⟨.polynomial 51, [14, 77, 2, 80, 65], ⟨149, true, (27041/250000)⟩⟩, ⟨.polynomial 52, [14, 77, 83, 46, 43], ⟨157, true, (230169/1000000)⟩⟩, ⟨.polynomial 73, [85, 60, 55, 81, 35], ⟨346, true, (14173/100000)⟩⟩, ⟨.polynomial 92, [34, 31, 91, 9, 15], ⟨27, false, (254763/1000000)⟩⟩, ⟨.polynomial 11, [57, 92, 80, 26, 86, 51, 75], ⟨367, true, (181441/1000000)⟩⟩, ⟨.polynomial 14, [18, 91, 58, 9, 88, 22, 75], ⟨156, true, (12907/40000)⟩⟩]
def state83 : List Endpoint := [⟨156, true, (12907/40000)⟩, ⟨367, true, (181441/1000000)⟩, ⟨27, false, (254763/1000000)⟩, ⟨346, true, (14173/100000)⟩, ⟨157, true, (230169/1000000)⟩, ⟨149, true, (27041/250000)⟩, ⟨127, true, (225543/1000000)⟩, ⟨17, true, (206273/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 54, [11, 88, 47, 57, 94, 20, 71], ⟨47, true, (108/625)⟩⟩, ⟨.polynomial 55, [54, 89, 51, 58, 95, 60, 72], ⟨67, true, (168091/1000000)⟩⟩, ⟨.polynomial 17, [12, 61, 87, 60, 94, 21, 74], ⟨256, true, (28363/125000)⟩⟩, ⟨.polynomial 83, [99, 67, 60, 95, 98, 6, 77], ⟨46, true, (131637/1000000)⟩⟩, ⟨.polynomial 78, [23, 96, 26, 7, 62, 89, 79], ⟨146, true, (35051/125000)⟩⟩, ⟨.polynomial 68, [101, 9, 63, 99, 100, 23, 83], ⟨257, true, (172209/1000000)⟩⟩, ⟨.polynomial 82, [30, 88, 95, 12, 3, 94, 67], ⟨157, true, (236257/1000000)⟩⟩, ⟨.polynomial 93, [36, 87, 6, 94, 21, 45, 39], ⟨68, true, (211167/1000000)⟩⟩]
def state84 : List Endpoint := [⟨68, true, (211167/1000000)⟩, ⟨157, true, (236257/1000000)⟩, ⟨257, true, (172209/1000000)⟩, ⟨146, true, (35051/125000)⟩, ⟨46, true, (131637/1000000)⟩, ⟨256, true, (28363/125000)⟩, ⟨67, true, (168091/1000000)⟩, ⟨47, true, (108/625)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨68, true, (211167/1000000)⟩, ⟨157, true, (236257/1000000)⟩, ⟨257, true, (172209/1000000)⟩, ⟨146, true, (35051/125000)⟩, ⟨46, true, (131637/1000000)⟩, ⟨256, true, (28363/125000)⟩, ⟨67, true, (168091/1000000)⟩, ⟨47, true, (108/625)⟩, ⟨156, true, (12907/40000)⟩, ⟨367, true, (181441/1000000)⟩, ⟨27, false, (254763/1000000)⟩, ⟨346, true, (14173/100000)⟩, ⟨149, true, (27041/250000)⟩, ⟨127, true, (225543/1000000)⟩, ⟨17, true, (206273/1000000)⟩, ⟨25, false, (455343/1000000)⟩, ⟨237, true, (43141/125000)⟩, ⟨236, true, (161131/500000)⟩, ⟨36, true, (335591/1000000)⟩, ⟨24, true, (44021/250000)⟩, ⟨478, true, (360897/1000000)⟩, ⟨234, true, (551889/1000000)⟩, ⟨14, true, (592533/1000000)⟩, ⟨579, true, (89899/500000)⟩, ⟨347, false, (139521/250000)⟩, ⟨247, false, (186769/500000)⟩, ⟨468, true, (137351/1000000)⟩, ⟨256, false, (294303/1000000)⟩, ⟨56, false, (363549/1000000)⟩, ⟨456, false, (132939/1000000)⟩, ⟨479, true, (193161/1000000)⟩, ⟨457, true, (23587/200000)⟩, ⟨567, true, (86897/500000)⟩, ⟨467, true, (65273/500000)⟩, ⟨267, true, (210143/1000000)⟩, ⟨247, true, (127037/500000)⟩, ⟨136, true, (182423/500000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 21, 23, 24, 25, 33, 35, 38, 40, 43, 46, 49, 51, 53, 54, 55, 58, 62, 63, 64, 67, 79, 81, 83, 84, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 94, [21, 41, 35, 47, 16, 26, 24], ⟨268, true, (109623/500000)⟩⟩, ⟨.polynomial 95, [20, 43, 23, 52, 55, 31, 39], ⟨79, true, (102049/1000000)⟩⟩, ⟨.polynomial 96, [12, 9, 27], ⟨24, false, (455501/1000000)⟩⟩, ⟨.polynomial 97, [21, 7, 14], ⟨34, true, (304479/500000)⟩⟩, ⟨.polynomial 98, [8, 32, 33], ⟨45, false, (364851/1000000)⟩⟩, ⟨.polynomial 24, [9, 5, 31], ⟨48, true, (96031/200000)⟩⟩, ⟨.polynomial 25, [59, 20, 7], ⟨15, true, (53553/100000)⟩⟩, ⟨.polynomial 99, [60, 5, 30], ⟨59, true, (374847/1000000)⟩⟩]
def state85 : List Endpoint := [⟨59, true, (374847/1000000)⟩, ⟨15, true, (53553/100000)⟩, ⟨48, true, (96031/200000)⟩, ⟨45, false, (364851/1000000)⟩, ⟨34, true, (304479/500000)⟩, ⟨24, false, (455501/1000000)⟩, ⟨79, true, (102049/1000000)⟩, ⟨268, true, (109623/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [22, 14, 51], ⟨16, true, (116841/250000)⟩⟩, ⟨.polynomial 59, [26, 61, 20], ⟨234, true, (8703/15625)⟩⟩, ⟨.polynomial 26, [27, 15, 59], ⟨235, true, (321083/500000)⟩⟩, ⟨.polynomial 100, [63, 38, 40], ⟨245, false, (167121/500000)⟩⟩, ⟨.polynomial 101, [64, 11, 38], ⟨248, true, (449597/1000000)⟩⟩, ⟨.polynomial 70, [15, 26, 14], ⟨125, true, (634009/1000000)⟩⟩, ⟨.polynomial 27, [16, 65, 37], ⟨259, true, (445007/1000000)⟩⟩, ⟨.polynomial 60, [28, 49, 58], ⟨126, true, (264343/500000)⟩⟩]
def state86 : List Endpoint := [⟨126, true, (264343/500000)⟩, ⟨259, true, (445007/1000000)⟩, ⟨125, true, (634009/1000000)⟩, ⟨248, true, (449597/1000000)⟩, ⟨245, false, (167121/500000)⟩, ⟨235, true, (321083/500000)⟩, ⟨234, true, (8703/15625)⟩, ⟨16, true, (116841/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 74, [27, 52, 19], ⟨134, true, (98373/125000)⟩⟩, ⟨.polynomial 28, [28, 26, 50], ⟨347, true, (453717/1000000)⟩⟩, ⟨.polynomial 30, [67, 54, 26], ⟨135, true, (780521/1000000)⟩⟩, ⟨.polynomial 61, [56, 67, 20], ⟨357, false, (273619/500000)⟩⟩, ⟨.polynomial 31, [69, 29, 52], ⟨357, true, (89647/200000)⟩⟩, ⟨.polynomial 33, [69, 30, 64], ⟨136, true, (367441/1000000)⟩⟩, ⟨.polynomial 34, [12], ⟨123, true, (8703/15625)⟩⟩, ⟨.polynomial 35, [16], ⟨13, true, (53553/100000)⟩⟩]
def state87 : List Endpoint := [⟨13, true, (53553/100000)⟩, ⟨123, true, (8703/15625)⟩, ⟨136, true, (367441/1000000)⟩, ⟨357, true, (89647/200000)⟩, ⟨357, false, (273619/500000)⟩, ⟨135, true, (780521/1000000)⟩, ⟨347, true, (453717/1000000)⟩, ⟨134, true, (98373/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨13, true, (53553/100000)⟩, ⟨123, true, (8703/15625)⟩, ⟨136, true, (367441/1000000)⟩, ⟨357, true, (89647/200000)⟩, ⟨357, false, (273619/500000)⟩, ⟨135, true, (780521/1000000)⟩, ⟨347, true, (453717/1000000)⟩, ⟨134, true, (98373/125000)⟩, ⟨126, true, (264343/500000)⟩, ⟨259, true, (445007/1000000)⟩, ⟨125, true, (634009/1000000)⟩, ⟨248, true, (449597/1000000)⟩, ⟨245, false, (167121/500000)⟩, ⟨235, true, (321083/500000)⟩, ⟨234, true, (8703/15625)⟩, ⟨16, true, (116841/250000)⟩, ⟨59, true, (374847/1000000)⟩, ⟨15, true, (53553/100000)⟩, ⟨48, true, (96031/200000)⟩, ⟨45, false, (364851/1000000)⟩, ⟨34, true, (304479/500000)⟩, ⟨24, false, (455501/1000000)⟩, ⟨157, true, (236257/1000000)⟩, ⟨257, true, (172209/1000000)⟩, ⟨146, true, (35051/125000)⟩, ⟨256, true, (28363/125000)⟩, ⟨367, true, (181441/1000000)⟩, ⟨346, true, (14173/100000)⟩, ⟨149, true, (27041/250000)⟩, ⟨25, false, (455343/1000000)⟩, ⟨236, true, (161131/500000)⟩, ⟨478, true, (360897/1000000)⟩, ⟨457, true, (23587/200000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 33, 35, 36, 39, 41, 44, 55, 61, 63, 64, 67, 68, 69, 70, 72, 73, 74, 76, 77] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 87, [5], ⟨345, false, (219479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 28, 44, 31, 11, 6, 40], ⟨156, true, (65143/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 29, 45, 32, 25, 5, 34], ⟨567, true, (176133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [37, 44, 28, 33, 4, 36], ⟨136, false, (435327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 2, 6, 45, 17, 5], ⟨236, true, (164153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [38, 27, 45, 8, 18, 6], ⟨237, true, (352979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 3, 32, 47, 48, 44, 37], ⟨468, true, (138527/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 43, 33, 47, 7, 22], ⟨17, true, (857/4000)⟩⟩]
def state88 : List Endpoint := [⟨17, true, (857/4000)⟩, ⟨468, true, (138527/1000000)⟩, ⟨237, true, (352979/1000000)⟩, ⟨236, true, (164153/500000)⟩, ⟨136, false, (435327/1000000)⟩, ⟨567, true, (176133/1000000)⟩, ⟨156, true, (65143/200000)⟩, ⟨345, false, (219479/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [4, 44, 34, 48, 9, 16], ⟨127, true, (3624/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 45, 35, 49, 16, 33], ⟨147, true, (228029/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 46, 36, 50, 15, 8], ⟨157, true, (236327/1000000)⟩⟩]
def state89 : List Endpoint := [⟨157, true, (236327/1000000)⟩, ⟨147, true, (228029/1000000)⟩, ⟨127, true, (3624/15625)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((455501/1000000),[])]
def factor1 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((455343/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-304479/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-53553/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-96031/200000),[])]
def factor5 : Polynomial := [((-635149/1000000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-374847/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-53553/100000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-8703/15625),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-321083/500000),[])]
def factor10 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-8703/15625),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-449597/1000000),[])]
def factor12 : Polynomial := [((-332879/500000),[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-445007/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [((-780521/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor16 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-98373/125000),[])]
def factor17 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-27041/250000),[])]
def factor18 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-164153/500000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-138527/1000000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-116841/250000),[])]
def factor22 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-14173/100000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-65143/200000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-352979/1000000),[])]
def factor25 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-857/4000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-453717/1000000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-236327/1000000),[])]
def factor28 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35051/125000),[])]
def factor30 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-228029/1000000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-3624/15625),[])]
def factor35 : Polynomial := [(1,[5]),(-1,[3])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
def factor37 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-367441/1000000),[])]
def factor38 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-360897/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, false, (455501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((455501/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, false, (455343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((455343/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (304479/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((304479/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (53553/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((53553/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (96031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((96031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (364851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((364851/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (374847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((374847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (53553/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((53553/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (8703/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((8703/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (321083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((321083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (8703/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((8703/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (449597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((449597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, false, (167121/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((167121/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (445007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((445007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (219479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((219479/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (98373/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((98373/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (27041/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((27041/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (164153/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((164153/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (138527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((138527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (116841/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((116841/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (14173/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((14173/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (65143/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((65143/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (352979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((352979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (857/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((857/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (453717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((453717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (236327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((236327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (35051/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35051/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (228029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((228029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (3624/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((3624/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (367441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((367441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (360897/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((360897/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((691087/1000000),(156699/200000)), ((45949/100000),(110777/200000)), ((74649/250000),(81149/200000)), ((131743/250000),(127071/200000)), ((452397/500000),1), ((31/251),(362863/1000000)), ((31/251),(6742/15625)), ((899569/1000000),1)]

def box0 : Box := [((31/251),(265503/1000000)), ((31/251),(443299/1000000)), ((355603/500000),(220/251)), ((137447/200000),(220/251)), ((540823/1000000),(220/251)), ((734497/1000000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((28563/40000),1), ((31/251),(19817/50000)), ((31/251),(50989/100000)), ((711629/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(443479/1000000)⟩, ⟨1,1,false,(443299/1000000)⟩, ⟨2,3,true,(25291/40000)⟩, ⟨3,0,false,(265503/1000000)⟩, ⟨3,2,true,(355603/500000)⟩, ⟨3,5,true,(734497/1000000)⟩, ⟨4,11,false,(19817/50000)⟩, ⟨5,3,true,(137447/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((184927/250000),(220/251)), ((355603/500000),(220/251)), ((734497/1000000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((28563/40000),1), ((31/251),(19817/50000)), ((31/251),(112207/250000)), ((711629/1000000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(302497/500000)⟩, ⟨6,12,false,(112207/250000)⟩, ⟨7,4,true,(355603/500000)⟩, ⟨8,1,false,(241017/1000000)⟩, ⟨8,2,true,(758983/1000000)⟩, ⟨8,3,true,(184927/250000)⟩, ⟨9,1,false,(234329/1000000)⟩, ⟨9,2,true,(765671/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((746749/1000000),(220/251)), ((184927/250000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((452397/500000),1), ((31/251),(72709/200000)), ((31/251),(6742/15625)), ((711629/1000000),1)]
def cutGroup2 : List Cut := [⟨10,5,true,(184927/250000)⟩, ⟨11,10,true,(759961/1000000)⟩, ⟨11,11,false,(72709/200000)⟩, ⟨12,4,true,(14531/20000)⟩, ⟨13,12,false,(6742/15625)⟩, ⟨14,10,true,(452397/500000)⟩, ⟨15,4,true,(746749/1000000)⟩, ⟨16,3,true,(759589/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((746749/1000000),(220/251)), ((184927/250000),(220/251)), ((620679/1000000),(161189/200000)), ((109001/250000),(38653/62500)), ((67351/500000),(505493/1000000)), ((468771/1000000),(735103/1000000)), ((452397/500000),1), ((31/251),(72709/200000)), ((31/251),(6742/15625)), ((88249/100000),1)]
def cutGroup3 : List Cut := [⟨17,13,true,(850327/1000000)⟩, ⟨18,13,true,(88249/100000)⟩, ⟨19,7,true,(109001/250000)⟩, ⟨20,6,false,(816031/1000000)⟩, ⟨21,6,true,(620679/1000000)⟩, ⟨22,6,false,(161189/200000)⟩, ⟨23,7,false,(38653/62500)⟩, ⟨24,9,true,(468771/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((746749/1000000),(220/251)), ((184927/250000),(220/251)), ((620679/1000000),(161189/200000)), ((109001/250000),(596087/1000000)), ((284533/1000000),(52357/125000)), ((514143/1000000),(324233/500000)), ((452397/500000),1), ((31/251),(72709/200000)), ((31/251),(6742/15625)), ((88249/100000),1)]
def cutGroup4 : List Cut := [⟨25,8,true,(284533/1000000)⟩, ⟨26,8,false,(462427/1000000)⟩, ⟨27,9,false,(672027/1000000)⟩, ⟨28,9,false,(670001/1000000)⟩, ⟨29,7,false,(596087/1000000)⟩, ⟨30,9,false,(324233/500000)⟩, ⟨31,8,false,(52357/125000)⟩, ⟨31,9,true,(514143/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((668457/1000000),(156699/200000)), ((109001/250000),(115267/200000)), ((296749/1000000),(52357/125000)), ((514143/1000000),(324233/500000)), ((452397/500000),1), ((31/251),(72709/200000)), ((31/251),(6742/15625)), ((899569/1000000),1)]
def cutGroup5 : List Cut := [⟨32,6,true,(332807/500000)⟩, ⟨32,7,false,(115267/200000)⟩, ⟨33,6,false,(156699/200000)⟩, ⟨34,8,true,(296749/1000000)⟩, ⟨35,5,true,(759589/1000000)⟩, ⟨36,4,true,(759589/1000000)⟩, ⟨18,13,true,(899569/1000000)⟩, ⟨37,6,true,(668457/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(265503/1000000)), ((31/251),(234329/1000000)), ((765671/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((759589/1000000),(220/251)), ((6891/10000),(156699/200000)), ((45949/100000),(110777/200000)), ((148681/500000),(829/2000)), ((526359/1000000),(64411/100000)), ((452397/500000),1), ((31/251),(363311/1000000)), ((31/251),(6742/15625)), ((899569/1000000),1)]
def cutGroup6 : List Cut := [⟨37,7,true,(45949/100000)⟩, ⟨38,11,false,(363311/1000000)⟩, ⟨28,9,false,(64411/100000)⟩, ⟨31,8,false,(829/2000)⟩, ⟨31,9,true,(526359/1000000)⟩, ⟨32,6,true,(6891/10000)⟩, ⟨32,7,false,(110777/200000)⟩, ⟨34,8,true,(148681/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨37,6,true,(691087/1000000)⟩, ⟨38,11,false,(362863/1000000)⟩, ⟨28,9,false,(127071/200000)⟩, ⟨31,8,false,(81149/200000)⟩, ⟨31,9,true,(131743/250000)⟩, ⟨34,8,true,(74649/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCPS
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-166007946019/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-279477364487/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-680834839697/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-156880698663/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-675707747/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-5073835771883/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-3323172190377/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-14206880771/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-172301328051/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6799996287/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-301681924587/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-72778939493/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-35606177089/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((21140346204061/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-36812890587/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-7570303003617/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-439999610893/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-278395381853/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((15572115422331/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((794318901688989/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨136, false, (22073758828117/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (8150874617/12600200000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5972380859/12600200000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (322395412413/1000000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (4944960503917/50200000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (190845381/251000000)⟩, ⟨134, true, (759589/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (14206880771/31250000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (759589/1000000)⟩, ⟨245, true, (12777686051/63001000000)⟩, ⟨236, true, (12207316779/50000000000)⟩, ⟨123, true, (201800769219/500000000000)⟩, ⟨235, true, (265671/500000)⟩, ⟨16, true, (170728205741/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (359907361/1575025000)⟩, ⟨45, true, (12535121157/63001000000)⟩, ⟨37, true, (279477364487/1000000000000)⟩, ⟨13, true, (189153660853/500000000000)⟩, ⟨35, true, (382028105377/500000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (7991639637/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (12730362009/63001000000)⟩, ⟨24, true, (12730362009/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (22073758828117/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((22073758828117/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (322395412413/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-322395412413/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,7) true (4944960503917/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-4944960503917/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (190845381/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-190845381/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (759589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-759589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (14206880771/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-14206880771/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (759589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-759589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12777686051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12777686051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (12207316779/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-12207316779/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (201800769219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-201800769219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (265671/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-265671/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (170728205741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-170728205741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (359907361/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-359907361/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12535121157/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12535121157/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (279477364487/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-279477364487/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (189153660853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-189153660853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (382028105377/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-382028105377/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (7991639637/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-7991639637/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (12730362009/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-12730362009/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (12730362009/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-12730362009/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (1,[156, 234]), (-1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C13.terms (by simpa [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 13, 9], ⟨136, true, (56901/200000)⟩⟩, ⟨.polynomial 1, [19, 0, 18, 16, 2], ⟨346, true, (24137/200000)⟩⟩, ⟨.polynomial 2, [33, 11, 28, 16, 2], ⟨17, true, (15223/100000)⟩⟩, ⟨.polynomial 3, [27, 12, 22, 17, 3], ⟨127, true, (181513/1000000)⟩⟩, ⟨.polynomial 4, [20, 13, 18, 14, 4], ⟨157, true, (114499/500000)⟩⟩, ⟨.polynomial 5, [4, 32, 14, 37, 19, 33, 11], ⟨367, true, (179953/1000000)⟩⟩, ⟨.polynomial 6, [43, 21, 26, 38, 40, 24, 10], ⟨46, true, (140129/1000000)⟩⟩, ⟨.polynomial 7, [28, 22, 26, 25, 27, 23, 11], ⟨146, true, (26229/100000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (26229/100000)⟩, ⟨46, true, (140129/1000000)⟩, ⟨367, true, (179953/1000000)⟩, ⟨157, true, (114499/500000)⟩, ⟨127, true, (181513/1000000)⟩, ⟨17, true, (15223/100000)⟩, ⟨346, true, (24137/200000)⟩, ⟨136, true, (56901/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 7, 19, 32, 28, 24, 10], ⟨256, true, (47333/250000)⟩⟩, ⟨.polynomial 9, [36, 6, 4], ⟨15, true, (118557/250000)⟩⟩, ⟨.polynomial 10, [33, 30, 8], ⟨234, true, (457831/1000000)⟩⟩, ⟨.polynomial 11, [25, 5, 20], ⟨136, true, (365953/1000000)⟩⟩, ⟨.polynomial 12, [1], ⟨123, true, (457831/1000000)⟩⟩, ⟨.polynomial 13, [3], ⟨13, true, (118557/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [20, 9, 11, 41, 51, 36, 35], ⟨247, true, (351/1250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [21, 10, 12, 42, 49, 6, 34], ⟨267, true, (187447/1000000)⟩⟩]
def state1 : List Endpoint := [⟨267, true, (187447/1000000)⟩, ⟨247, true, (351/1250)⟩, ⟨13, true, (118557/250000)⟩, ⟨123, true, (457831/1000000)⟩, ⟨136, true, (365953/1000000)⟩, ⟨234, true, (457831/1000000)⟩, ⟨15, true, (118557/250000)⟩, ⟨256, true, (47333/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [22, 11, 13, 43, 9, 27, 8], ⟨467, true, (133207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [22, 15, 37, 40, 53, 49, 46], ⟨56, true, (279161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [22, 33, 9, 41, 51, 48, 45], ⟨67, true, (8743/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [22, 28, 3, 15, 41, 31, 30], ⟨457, true, (117627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [22, 12, 8, 18, 58, 57, 55], ⟨26, true, (138537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [22, 31, 9, 36, 7, 11], ⟨16, true, (372431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [23, 32, 10, 37, 47, 9], ⟨236, true, (270423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [24, 33, 11, 38, 25, 35], ⟨146, false, (14639/40000)⟩⟩]
def state2 : List Endpoint := [⟨146, false, (14639/40000)⟩, ⟨236, true, (270423/1000000)⟩, ⟨16, true, (372431/1000000)⟩, ⟨26, true, (138537/1000000)⟩, ⟨457, true, (117627/1000000)⟩, ⟨67, true, (8743/62500)⟩, ⟨56, true, (279161/1000000)⟩, ⟨467, true, (133207/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [25, 34, 12, 39, 25], ⟨156, false, (208771/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [25, 34, 19, 39, 11, 3], ⟨17, true, (44767/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [26, 35, 20, 40, 13, 45], ⟨127, true, (192983/1000000)⟩⟩, ⟨.polynomial 14, [1, 8, 36], ⟨16, true, (102989/250000)⟩⟩, ⟨.polynomial 15, [5, 19, 43], ⟨235, true, (110551/200000)⟩⟩, ⟨.polynomial 16, [2, 13, 38], ⟨126, true, (47343/100000)⟩⟩, ⟨.polynomial 17, [45, 18, 40], ⟨135, true, (195337/250000)⟩⟩, ⟨.polynomial 18, [2, 19, 18, 46, 32], ⟨236, true, (279363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (279363/1000000)⟩, ⟨135, true, (195337/250000)⟩, ⟨126, true, (47343/100000)⟩, ⟨235, true, (110551/200000)⟩, ⟨16, true, (102989/250000)⟩, ⟨127, true, (192983/1000000)⟩, ⟨17, true, (44767/250000)⟩, ⟨156, false, (208771/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨236, true, (279363/1000000)⟩, ⟨135, true, (195337/250000)⟩, ⟨126, true, (47343/100000)⟩, ⟨16, true, (102989/250000)⟩, ⟨156, false, (208771/500000)⟩, ⟨146, false, (14639/40000)⟩, ⟨26, true, (138537/1000000)⟩, ⟨457, true, (117627/1000000)⟩, ⟨56, true, (279161/1000000)⟩, ⟨467, true, (133207/1000000)⟩, ⟨247, true, (351/1250)⟩, ⟨13, true, (118557/250000)⟩, ⟨123, true, (457831/1000000)⟩, ⟨136, true, (365953/1000000)⟩, ⟨146, true, (26229/100000)⟩, ⟨136, false, (22073758828117/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5972380859/12600200000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (322395412413/1000000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (759589/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (12535121157/63001000000)⟩, ⟨35, true, (382028105377/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (12730362009/63001000000)⟩, ⟨24, true, (12730362009/63001000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20, 24, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 50, 52, 53, 59, 61, 64, 67, 68, 69] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [31, 25, 30, 26, 5], ⟨245, true, (28051/125000)⟩⟩, ⟨.polynomial 2, [12, 24, 4, 28, 16], ⟨17, true, (187427/1000000)⟩⟩, ⟨.polynomial 3, [14, 25, 4, 29, 17], ⟨127, true, (196961/1000000)⟩⟩, ⟨.polynomial 4, [4, 26, 30, 27, 18], ⟨157, true, (233441/1000000)⟩⟩, ⟨.polynomial 20, [32, 18, 17, 29, 8], ⟨346, true, (139929/1000000)⟩⟩, ⟨.polynomial 5, [18, 37, 28, 39, 32, 13, 25], ⟨367, true, (24821/125000)⟩⟩, ⟨.polynomial 21, [7, 36, 19, 5, 34, 37, 25], ⟨156, true, (68313/200000)⟩⟩, ⟨.polynomial 21, [8, 37, 20, 6, 35, 38, 11], ⟨234, true, (539897/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (539897/1000000)⟩, ⟨156, true, (68313/200000)⟩, ⟨367, true, (24821/125000)⟩, ⟨346, true, (139929/1000000)⟩, ⟨157, true, (233441/1000000)⟩, ⟨127, true, (196961/1000000)⟩, ⟨17, true, (187427/1000000)⟩, ⟨245, true, (28051/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 7, [39, 36, 10, 37, 38, 9, 26], ⟨146, true, (26797/100000)⟩⟩, ⟨.polynomial 8, [8, 22, 34, 21, 39, 10, 26], ⟨256, true, (225177/1000000)⟩⟩, ⟨.polynomial 22, [40, 37, 19, 22, 20, 23, 27], ⟨267, true, (98343/500000)⟩⟩, ⟨.polynomial 23, [48, 7, 42, 43, 46, 18, 32], ⟨257, true, (170987/1000000)⟩⟩, ⟨.polynomial 24, [46, 35, 40, 10, 20, 39, 34], ⟨157, true, (12073/50000)⟩⟩, ⟨.polynomial 25, [1, 10, 0], ⟨125, true, (9522/15625)⟩⟩, ⟨.polynomial 26, [11, 3, 37], ⟨126, true, (486647/1000000)⟩⟩, ⟨.polynomial 27, [10, 28, 6], ⟨134, true, (193463/250000)⟩⟩]
def state5 : List Endpoint := [⟨134, true, (193463/250000)⟩, ⟨126, true, (486647/1000000)⟩, ⟨125, true, (9522/15625)⟩, ⟨157, true, (12073/50000)⟩, ⟨257, true, (170987/1000000)⟩, ⟨267, true, (98343/500000)⟩, ⟨256, true, (225177/1000000)⟩, ⟨146, true, (26797/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [44, 29, 9], ⟨135, true, (400259/500000)⟩⟩, ⟨.polynomial 11, [44, 11, 40], ⟨136, true, (48071/125000)⟩⟩, ⟨.polynomial 12, [10], ⟨123, true, (539897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 6, 17, 51, 25, 9, 4], ⟨267, true, (106097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [39, 15, 50, 20, 56, 54, 53], ⟨56, true, (279251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [40, 16, 51, 21, 52, 5], ⟨146, true, (27009/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [40, 50, 12, 22, 3, 38], ⟨136, false, (54931/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 1, 5, 18, 4, 54], ⟨126, true, (499643/1000000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (499643/1000000)⟩, ⟨136, false, (54931/125000)⟩, ⟨146, true, (27009/100000)⟩, ⟨56, true, (279251/1000000)⟩, ⟨267, true, (106097/500000)⟩, ⟨123, true, (539897/1000000)⟩, ⟨136, true, (48071/125000)⟩, ⟨135, true, (400259/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨126, true, (499643/1000000)⟩, ⟨136, false, (54931/125000)⟩, ⟨56, true, (279251/1000000)⟩, ⟨267, true, (106097/500000)⟩, ⟨123, true, (539897/1000000)⟩, ⟨136, true, (48071/125000)⟩, ⟨135, true, (400259/500000)⟩, ⟨125, true, (9522/15625)⟩, ⟨257, true, (170987/1000000)⟩, ⟨156, true, (68313/200000)⟩, ⟨367, true, (24821/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (759589/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (382028105377/500000000000)⟩]
theorem retainChecked7 : references state6 [0, 1, 3, 4, 5, 6, 7, 10, 12, 17, 18, 40, 41, 42, 43, 44, 47, 49, 50, 51, 52, 54, 55, 56, 58] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [11, 9, 5, 20, 13, 7], ⟨256, false, (278053/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 10, 6, 21, 13, 19], ⟨146, false, (344737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 11, 7, 22, 13], ⟨156, false, (398927/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [4, 19, 13, 22, 7, 3], ⟨127, true, (54999/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 20, 14, 23, 10, 13], ⟨157, true, (120849/500000)⟩⟩, ⟨.polynomial 29, [13, 1, 0], ⟨125, true, (632681/1000000)⟩⟩, ⟨.polynomial 16, [2, 9, 22], ⟨126, true, (52519/100000)⟩⟩, ⟨.polynomial 17, [27, 12, 16], ⟨135, true, (819133/1000000)⟩⟩]
def state7 : List Endpoint := [⟨135, true, (819133/1000000)⟩, ⟨126, true, (52519/100000)⟩, ⟨125, true, (632681/1000000)⟩, ⟨157, true, (120849/500000)⟩, ⟨127, true, (54999/250000)⟩, ⟨156, false, (398927/1000000)⟩, ⟨146, false, (344737/1000000)⟩, ⟨256, false, (278053/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [30, 25, 29, 26, 6], ⟨245, true, (238233/1000000)⟩⟩, ⟨.polynomial 30, [30, 18, 2, 26, 8], ⟨146, true, (144951/500000)⟩⟩, ⟨.polynomial 20, [30, 0, 15, 27, 7], ⟨346, true, (39309/250000)⟩⟩, ⟨.polynomial 5, [16, 34, 27, 35, 30, 13, 26], ⟨367, true, (201203/1000000)⟩⟩, ⟨.polynomial 21, [4, 33, 17, 3, 32, 34, 26], ⟨156, true, (14451/40000)⟩⟩, ⟨.polynomial 31, [5, 34, 7, 2, 17, 30, 26], ⟨146, true, (74991/250000)⟩⟩, ⟨.polynomial 27, [3, 19, 0], ⟨134, true, (105221/125000)⟩⟩, ⟨.polynomial 28, [35, 20, 2], ⟨135, true, (838843/1000000)⟩⟩]
def state8 : List Endpoint := [⟨135, true, (838843/1000000)⟩, ⟨134, true, (105221/125000)⟩, ⟨146, true, (74991/250000)⟩, ⟨156, true, (14451/40000)⟩, ⟨367, true, (201203/1000000)⟩, ⟨346, true, (39309/250000)⟩, ⟨146, true, (144951/500000)⟩, ⟨245, true, (238233/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨135, true, (838843/1000000)⟩, ⟨134, true, (105221/125000)⟩, ⟨146, true, (74991/250000)⟩, ⟨367, true, (201203/1000000)⟩, ⟨346, true, (39309/250000)⟩, ⟨134, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 28, 32, 33, 35] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [8, 3, 6], ⟨136, true, (387203/1000000)⟩⟩, ⟨.polynomial 32, [2], ⟨145, false, (19779/125000)⟩⟩, ⟨.polynomial 33, [2], ⟨345, false, (161157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 5, 2, 7, 0, 1], ⟨456, false, (559/6250)⟩⟩]
def state9 : List Endpoint := [⟨456, false, (559/6250)⟩, ⟨345, false, (161157/1000000)⟩, ⟨145, false, (19779/125000)⟩, ⟨136, true, (387203/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCPS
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  exact false_of_endpoints (index := areaIndex (4,5,6))
    (l := 11) (u := 0) (low := (93/1000)) (high := (559/6250))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCPS
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmppp
