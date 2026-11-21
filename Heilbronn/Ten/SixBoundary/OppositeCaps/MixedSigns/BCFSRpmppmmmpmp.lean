module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmmpm

/-! The scalar contradiction of the BC/FS route Rpmppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-239544097157/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5929269627/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2744519504331/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-62769113/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44118000951/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-151167829831/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-28403211447/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-53002670841/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1053309369859/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14139572433/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (24191251547867/50200000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨269, false, (21605027/50200000)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (68999931/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25534387033/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10318967939/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨489, true, (6882717947/40000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (23269418781/200000000000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (44118000951/250000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨249, true, (1447755133/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨239, true, (23671053901/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (1999599148437/10040000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (24191251547867/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((24191251547867/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (122808756178559/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((122808756178559/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (9898046652133/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((9898046652133/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (294505337203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((294505337203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51240679699/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51240679699/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (68999931/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((68999931/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10318967939/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10318967939/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,8,9) false (6882717947/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-6882717947/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (23269418781/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-23269418781/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97100463/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97100463/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,7) true (131492161127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-131492161127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (44118000951/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44118000951/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1447755133/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1447755133/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (23671053901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-23671053901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (553438527201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553438527201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (1,[157, 49]), (-1,[147, 59]), (-1,[457, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (1,[69, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (8,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,7,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(1,[24, 267]), (-1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (-1,[268, 389]), (1,[289, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 2 3 7 8
def clause : Clause := [[(-1,[237, 68]), (-1,[378, 26]), (1,[278, 36]), (-1,[238, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 6 3 7 8 9
def clause : Clause := [[(1,[378, 269]), (-1,[789, 236]), (-1,[389, 267]), (-1,[379, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (1,[67]), (-1,[57]), (1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (1,[78]), (-1,[58]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,8,9)
def clause : Clause := [[(-1,[58]), (1,[89]), (-1,[59]), (1,[589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,3,8,9)
def clause : Clause := [[(1,[238]), (1,[289]), (-1,[239]), (-1,[389])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (1,[267]), (-1,[247]), (1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,8,9)
def clause : Clause := [[(-1,[248]), (1,[289]), (-1,[249]), (1,[489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (-1,[379, 189]), (1,[389, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 9 2 6 7 8
def clause : Clause := [[(-1,[267, 89]), (-1,[678, 29]), (1,[278, 69]), (-1,[268, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 4 0 6 7 9
def clause : Clause := [[(1,[67, 249]), (-1,[679, 24]), (-1,[79, 246]), (-1,[69, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 82, 58], ⟨13, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [92, 80, 57], ⟨39, true, (385163/1000000)⟩⟩, ⟨.polynomial 2, [84, 82, 41], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [78, 71, 61], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [64, 59, 47], ⟨349, true, (56123/125000)⟩⟩, ⟨.polynomial 5, [9, 60, 38], ⟨378, false, (151639/500000)⟩⟩, ⟨.polynomial 6, [53, 50, 44], ⟨148, true, (302347/1000000)⟩⟩, ⟨.polynomial 7, [99, 87, 96, 93, 31], ⟨36, true, (50653/500000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (50653/500000)⟩, ⟨148, true, (302347/1000000)⟩, ⟨378, false, (151639/500000)⟩, ⟨349, true, (56123/125000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨39, true, (385163/1000000)⟩, ⟨13, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 85, 91, 88, 32], ⟨69, true, (199873/1000000)⟩⟩, ⟨.polynomial 9, [104, 43, 89, 73, 29], ⟨268, true, (27029/250000)⟩⟩, ⟨.polynomial 10, [84, 46, 76, 64, 21], ⟨138, true, (33549/200000)⟩⟩, ⟨.polynomial 11, [105, 47, 92, 75, 31], ⟨129, true, (105537/1000000)⟩⟩, ⟨.polynomial 12, [10, 45, 89, 67, 16], ⟨79, true, (205123/1000000)⟩⟩, ⟨.polynomial 13, [86, 49, 1, 67, 24], ⟨139, true, (3083/20000)⟩⟩, ⟨.polynomial 14, [87, 47, 78, 69, 18], ⟨279, true, (203901/1000000)⟩⟩, ⟨.polynomial 15, [10, 48, 70, 57, 19], ⟨479, true, (118047/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (118047/1000000)⟩, ⟨279, true, (203901/1000000)⟩, ⟨139, true, (3083/20000)⟩, ⟨79, true, (205123/1000000)⟩, ⟨129, true, (105537/1000000)⟩, ⟨138, true, (33549/200000)⟩, ⟨268, true, (27029/250000)⟩, ⟨69, true, (199873/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 8, 68, 117, 86, 108, 48], ⟨256, true, (119117/1000000)⟩⟩, ⟨.polynomial 17, [88, 102, 64, 116, 84, 105, 42], ⟨247, true, (42167/250000)⟩⟩, ⟨.polynomial 18, [55, 110, 73, 105, 4, 103, 41], ⟨137, true, (4007/25000)⟩⟩, ⟨.polynomial 19, [52, 111, 73, 104, 74, 103, 42], ⟨378, true, (43309/200000)⟩⟩, ⟨.polynomial 19, [53, 112, 74, 105, 75, 104, 14], ⟨59, true, (235621/500000)⟩⟩, ⟨.polynomial 20, [54, 107, 55, 106, 56, 105, 44], ⟨678, true, (73801/500000)⟩⟩, ⟨.polynomial 21, [2, 103, 55, 21, 77, 19, 26], ⟨17, true, (31749/200000)⟩⟩, ⟨.polynomial 22, [93, 100, 68, 118, 92, 103, 50], ⟨269, true, (182613/1000000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (182613/1000000)⟩, ⟨17, true, (31749/200000)⟩, ⟨678, true, (73801/500000)⟩, ⟨59, true, (235621/500000)⟩, ⟨378, true, (43309/200000)⟩, ⟨137, true, (4007/25000)⟩, ⟨247, true, (42167/250000)⟩, ⟨256, true, (119117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [94, 101, 69, 119, 93, 104, 36], ⟨48, true, (319499/1000000)⟩⟩, ⟨.polynomial 23, [84, 105, 66, 114, 83, 109, 47], ⟨356, true, (1633/8000)⟩⟩, ⟨.polynomial 23, [85, 106, 67, 115, 84, 110, 34], ⟨18, true, (71427/200000)⟩⟩, ⟨.polynomial 24, [85, 104, 84, 108, 16, 18, 56], ⟨168, true, (130311/1000000)⟩⟩, ⟨.polynomial 25, [81, 15, 75, 7, 79, 109, 54], ⟨157, true, (23997/250000)⟩⟩, ⟨.polynomial 26, [1, 129, 109, 100, 2, 99, 44], ⟨16, true, (1803/10000)⟩⟩, ⟨.polynomial 27, [8, 130, 108, 100, 110, 12, 45], ⟨67, true, (52719/500000)⟩⟩, ⟨.polynomial 28, [111, 100, 65, 131, 108, 101, 46], ⟨69, true, (242619/1000000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (242619/1000000)⟩, ⟨67, true, (52719/500000)⟩, ⟨16, true, (1803/10000)⟩, ⟨157, true, (23997/250000)⟩, ⟨168, true, (130311/1000000)⟩, ⟨18, true, (71427/200000)⟩, ⟨356, true, (1633/8000)⟩, ⟨48, true, (319499/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [112, 101, 66, 132, 109, 102, 53], ⟨248, true, (13513/40000)⟩⟩, ⟨.polynomial 29, [91, 0, 90, 104, 22, 103, 52], ⟨168, true, (163821/1000000)⟩⟩, ⟨.polynomial 30, [134, 92, 104, 33, 131, 96, 52], ⟨46, true, (81427/500000)⟩⟩, ⟨.polynomial 31, [123, 16, 86, 34, 120, 97, 44], ⟨47, true, (34079/250000)⟩⟩, ⟨.polynomial 32, [1, 25, 116, 98, 11, 94, 66], ⟨468, true, (178993/1000000)⟩⟩, ⟨.polynomial 33, [123, 26, 117, 96, 121, 95, 67], ⟨568, true, (226551/1000000)⟩⟩, ⟨.polynomial 34, [74, 30, 115, 96, 119, 95, 60], ⟨369, true, (134737/1000000)⟩⟩, ⟨.polynomial 35, [138, 86, 124, 110, 135, 92, 67], ⟨257, true, (7487/62500)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (7487/62500)⟩, ⟨369, true, (134737/1000000)⟩, ⟨568, true, (226551/1000000)⟩, ⟨468, true, (178993/1000000)⟩, ⟨47, true, (34079/250000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (163821/1000000)⟩, ⟨248, true, (13513/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨257, true, (7487/62500)⟩, ⟨369, true, (134737/1000000)⟩, ⟨568, true, (226551/1000000)⟩, ⟨468, true, (178993/1000000)⟩, ⟨47, true, (34079/250000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (163821/1000000)⟩, ⟨69, true, (242619/1000000)⟩, ⟨67, true, (52719/500000)⟩, ⟨16, true, (1803/10000)⟩, ⟨157, true, (23997/250000)⟩, ⟨356, true, (1633/8000)⟩, ⟨269, true, (182613/1000000)⟩, ⟨17, true, (31749/200000)⟩, ⟨678, true, (73801/500000)⟩, ⟨59, true, (235621/500000)⟩, ⟨378, true, (43309/200000)⟩, ⟨247, true, (42167/250000)⟩, ⟨256, true, (119117/1000000)⟩, ⟨479, true, (118047/1000000)⟩, ⟨279, true, (203901/1000000)⟩, ⟨79, true, (205123/1000000)⟩, ⟨268, true, (27029/250000)⟩, ⟨36, true, (50653/500000)⟩, ⟨148, true, (302347/1000000)⟩, ⟨378, false, (151639/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (68999931/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25534387033/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨489, true, (6882717947/40000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 76, 77, 78, 80, 81, 82, 86, 87, 88, 89, 90, 93, 95, 98, 100, 101, 102, 103, 104, 105, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 124, 125, 126, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [93, 64, 88, 73, 92, 68, 52], ⟨357, true, (26737/125000)⟩⟩, ⟨.polynomial 37, [89, 25, 85, 69, 88, 65, 53], ⟨578, true, (75729/500000)⟩⟩, ⟨.polynomial 38, [90, 65, 23, 70, 17, 66, 54], ⟨579, true, (25833/250000)⟩⟩, ⟨.polynomial 39, [26, 12, 73], ⟨13, true, (187303/500000)⟩⟩, ⟨.polynomial 40, [8, 17, 68], ⟨14, true, (388061/1000000)⟩⟩, ⟨.polynomial 41, [10, 90, 8], ⟨48, true, (434847/1000000)⟩⟩, ⟨.polynomial 42, [10, 27, 25], ⟨49, true, (229743/500000)⟩⟩, ⟨.polynomial 43, [16, 92, 13], ⟨18, true, (437121/1000000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (437121/1000000)⟩, ⟨49, true, (229743/500000)⟩, ⟨48, true, (434847/1000000)⟩, ⟨14, true, (388061/1000000)⟩, ⟨13, true, (187303/500000)⟩, ⟨579, true, (25833/250000)⟩, ⟨578, true, (75729/500000)⟩, ⟨357, true, (26737/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [16, 93, 22], ⟨78, true, (8651/25000)⟩⟩, ⟨.polynomial 45, [30, 54, 65], ⟨78, false, (144593/250000)⟩⟩, ⟨.polynomial 46, [91, 22, 11], ⟨239, true, (418401/1000000)⟩⟩, ⟨.polynomial 47, [28, 31, 30], ⟨249, true, (61327/125000)⟩⟩, ⟨.polynomial 48, [12, 32, 9], ⟨259, true, (17081/40000)⟩⟩, ⟨.polynomial 49, [89, 35, 27], ⟨278, true, (174359/500000)⟩⟩, ⟨.polynomial 50, [85, 83, 33], ⟨349, true, (474031/1000000)⟩⟩, ⟨.polynomial 51, [14, 84, 12], ⟨359, true, (102557/250000)⟩⟩]
def state6 : List Endpoint := [⟨359, true, (102557/250000)⟩, ⟨349, true, (474031/1000000)⟩, ⟨278, true, (174359/500000)⟩, ⟨259, true, (17081/40000)⟩, ⟨249, true, (61327/125000)⟩, ⟨239, true, (418401/1000000)⟩, ⟨78, false, (144593/250000)⟩, ⟨78, true, (8651/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [32, 85, 72], ⟨389, true, (80509/200000)⟩⟩, ⟨.polynomial 53, [11, 7], ⟨478, true, (94499/500000)⟩⟩, ⟨.polynomial 54, [1, 51], ⟨358, true, (13281/125000)⟩⟩, ⟨.polynomial 55, [3, 50], ⟨589, true, (8561/40000)⟩⟩, ⟨.polynomial 56, [36, 52], ⟨678, true, (21851/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 91, 30, 44, 111, 95, 89], ⟨456, true, (16517/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 92, 31, 45, 43, 91, 80], ⟨679, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 93, 32, 46, 106, 6, 80], ⟨689, true, (92807/250000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (92807/250000)⟩, ⟨679, true, (108799/1000000)⟩, ⟨456, true, (16517/125000)⟩, ⟨678, true, (21851/125000)⟩, ⟨589, true, (8561/40000)⟩, ⟨358, true, (13281/125000)⟩, ⟨478, true, (94499/500000)⟩, ⟨389, true, (80509/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 88, 37, 28, 39, 90, 84], ⟨579, true, (27943/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 35, 38, 113, 126, 104, 103], ⟨247, true, (128779/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 36, 39, 114, 31, 4, 91], ⟨467, true, (16487/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 29, 112, 116, 129, 109, 107], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [76, 30, 113, 117, 114, 88, 85], ⟨169, true, (69317/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [76, 4, 50, 117, 127, 47, 41], ⟨267, true, (7109/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [75, 6, 37, 115, 78, 45], ⟨56, false, (181133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [76, 7, 38, 116, 76], ⟨69, false, (412267/1000000)⟩⟩]
def state8 : List Endpoint := [⟨69, false, (412267/1000000)⟩, ⟨56, false, (181133/500000)⟩, ⟨267, true, (7109/62500)⟩, ⟨169, true, (69317/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (16487/100000)⟩, ⟨247, true, (128779/500000)⟩, ⟨579, true, (27943/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,5, false⟩, [77, 8, 39, 117, 132, 71, 19], ⟨256, false, (63937/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [78, 9, 40, 118, 129, 108], ⟨268, true, (59757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [79, 10, 41, 119, 129, 71], ⟨269, false, (18491/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [80, 11, 42, 120, 29, 97], ⟨468, true, (202431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [81, 12, 43, 121, 123, 16], ⟨568, true, (25711/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [82, 93, 58, 28, 127, 104, 103], ⟨457, true, (20547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [82, 110, 115, 10, 138, 131, 128], ⟨56, true, (259199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [83, 111, 116, 11, 65, 117], ⟨126, true, (23019/125000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (23019/125000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨457, true, (20547/200000)⟩, ⟨568, true, (25711/100000)⟩, ⟨468, true, (202431/1000000)⟩, ⟨269, false, (18491/50000)⟩, ⟨268, true, (59757/500000)⟩, ⟨256, false, (63937/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨126, true, (23019/125000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨457, true, (20547/200000)⟩, ⟨568, true, (25711/100000)⟩, ⟨468, true, (202431/1000000)⟩, ⟨269, false, (18491/50000)⟩, ⟨268, true, (59757/500000)⟩, ⟨256, false, (63937/250000)⟩, ⟨69, false, (412267/1000000)⟩, ⟨56, false, (181133/500000)⟩, ⟨267, true, (7109/62500)⟩, ⟨169, true, (69317/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (16487/100000)⟩, ⟨247, true, (128779/500000)⟩, ⟨579, true, (27943/200000)⟩, ⟨679, true, (108799/1000000)⟩, ⟨678, true, (21851/125000)⟩, ⟨589, true, (8561/40000)⟩, ⟨358, true, (13281/125000)⟩, ⟨478, true, (94499/500000)⟩, ⟨389, true, (80509/200000)⟩, ⟨349, true, (474031/1000000)⟩, ⟨278, true, (174359/500000)⟩, ⟨249, true, (61327/125000)⟩, ⟨239, true, (418401/1000000)⟩, ⟨78, true, (8651/25000)⟩, ⟨18, true, (437121/1000000)⟩, ⟨49, true, (229743/500000)⟩, ⟨48, true, (434847/1000000)⟩, ⟨14, true, (388061/1000000)⟩, ⟨13, true, (187303/500000)⟩, ⟨578, true, (75729/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩, ⟨369, true, (134737/1000000)⟩, ⟨47, true, (34079/250000)⟩, ⟨168, true, (163821/1000000)⟩, ⟨157, true, (23997/250000)⟩, ⟨356, true, (1633/8000)⟩, ⟨59, true, (235621/500000)⟩, ⟨378, true, (43309/200000)⟩, ⟨279, true, (203901/1000000)⟩, ⟨36, true, (50653/500000)⟩, ⟨378, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (68999931/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25534387033/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨489, true, (6882717947/40000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 44, 46, 50, 51, 55, 56, 60, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 123, 125, 126, 128, 131, 133, 134, 135, 136, 137, 138, 139, 140, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 87, 91, 12, 34, 33, 2], ⟨567, true, (61469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 86, 1, 13, 91, 22, 75], ⟨689, true, (7439/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 6, 8, 93, 108, 32, 29], ⟨16, true, (194921/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [60, 7, 9, 94, 107, 39, 29], ⟨67, true, (273/2000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [61, 8, 10, 95, 106, 32, 99], ⟨69, true, (248947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [62, 9, 11, 96, 29, 95], ⟨269, true, (37327/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 3,8, false⟩, [61, 4, 0, 12, 100, 27], ⟨368, true, (47177/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 5, 1, 13, 100, 89, 88], ⟨456, true, (137909/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (137909/1000000)⟩, ⟨368, true, (47177/500000)⟩, ⟨269, true, (37327/200000)⟩, ⟨69, true, (248947/1000000)⟩, ⟨67, true, (273/2000)⟩, ⟨16, true, (194921/1000000)⟩, ⟨689, true, (7439/20000)⟩, ⟨567, true, (61469/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 81, 50, 31, 101, 90, 89], ⟨457, true, (26057/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [60, 24, 93, 42, 94, 87, 20], ⟨167, true, (1123/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,4, true⟩, [59, 83, 94, 51, 111, 39, 77], ⟨47, false, (10061/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [60, 84, 95, 52, 42, 38, 108], ⟨17, true, (42387/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,6, true⟩, [61, 85, 96, 53, 55, 108, 20], ⟨67, false, (21861/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [62, 86, 97, 54, 112, 75], ⟨78, false, (32669/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [63, 87, 98, 55, 26, 20, 19], ⟨267, false, (181301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [64, 88, 99, 56, 109, 70], ⟨278, false, (32851/62500)⟩⟩]
def state11 : List Endpoint := [⟨278, false, (32851/62500)⟩, ⟨267, false, (181301/1000000)⟩, ⟨78, false, (32669/62500)⟩, ⟨67, false, (21861/100000)⟩, ⟨17, true, (42387/200000)⟩, ⟨47, false, (10061/31250)⟩, ⟨167, true, (1123/8000)⟩, ⟨457, true, (26057/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 89, 100, 57, 41, 106], ⟨279, true, (2643/12500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,5, true⟩, [66, 90, 101, 58, 36, 68], ⟨357, false, (446543/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,9, false⟩, [67, 91, 102, 59, 40, 97], ⟨479, true, (122807/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [67, 9, 18, 57, 126, 125, 124], ⟨27, true, (56959/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 96, 52, 58, 59, 105, 13], ⟨367, true, (105909/1000000)⟩⟩, ⟨.polynomial 57, [17, 37], ⟨89, true, (752149/1000000)⟩⟩, ⟨.polynomial 58, [32, 38], ⟨289, true, (729393/1000000)⟩⟩, ⟨.polynomial 0, [66, 20, 108], ⟨13, true, (389227/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (389227/1000000)⟩, ⟨289, true, (729393/1000000)⟩, ⟨89, true, (752149/1000000)⟩, ⟨367, true, (105909/1000000)⟩, ⟨27, true, (56959/500000)⟩, ⟨479, true, (122807/1000000)⟩, ⟨357, false, (446543/1000000)⟩, ⟨279, true, (2643/12500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (389227/1000000)⟩, ⟨289, true, (729393/1000000)⟩, ⟨89, true, (752149/1000000)⟩, ⟨367, true, (105909/1000000)⟩, ⟨27, true, (56959/500000)⟩, ⟨479, true, (122807/1000000)⟩, ⟨357, false, (446543/1000000)⟩, ⟨279, true, (2643/12500)⟩, ⟨278, false, (32851/62500)⟩, ⟨267, false, (181301/1000000)⟩, ⟨78, false, (32669/62500)⟩, ⟨67, false, (21861/100000)⟩, ⟨17, true, (42387/200000)⟩, ⟨47, false, (10061/31250)⟩, ⟨167, true, (1123/8000)⟩, ⟨457, true, (26057/250000)⟩, ⟨456, true, (137909/1000000)⟩, ⟨69, true, (248947/1000000)⟩, ⟨67, true, (273/2000)⟩, ⟨16, true, (194921/1000000)⟩, ⟨689, true, (7439/20000)⟩, ⟨567, true, (61469/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨568, true, (25711/100000)⟩, ⟨269, false, (18491/50000)⟩, ⟨268, true, (59757/500000)⟩, ⟨256, false, (63937/250000)⟩, ⟨56, false, (181133/500000)⟩, ⟨267, true, (7109/62500)⟩, ⟨169, true, (69317/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (16487/100000)⟩, ⟨247, true, (128779/500000)⟩, ⟨579, true, (27943/200000)⟩, ⟨679, true, (108799/1000000)⟩, ⟨678, true, (21851/125000)⟩, ⟨589, true, (8561/40000)⟩, ⟨478, true, (94499/500000)⟩, ⟨389, true, (80509/200000)⟩, ⟨369, true, (134737/1000000)⟩, ⟨168, true, (163821/1000000)⟩, ⟨157, true, (23997/250000)⟩, ⟨59, true, (235621/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨378, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (68999931/251000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25534387033/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 59, 61, 62, 64, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 132] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [43, 18, 3], ⟨37, true, (68743/200000)⟩⟩, ⟨.polynomial 1, [44, 18, 40], ⟨39, true, (48499/100000)⟩⟩, ⟨.polynomial 60, [93, 14, 43], ⟨15, true, (400923/1000000)⟩⟩, ⟨.polynomial 61, [25, 92, 26], ⟨58, true, (609309/1000000)⟩⟩, ⟨.polynomial 2, [23, 93, 44], ⟨18, true, (225871/500000)⟩⟩, ⟨.polynomial 62, [23, 94, 40], ⟨78, true, (101077/250000)⟩⟩, ⟨.polynomial 63, [66, 95, 26], ⟨69, false, (82309/200000)⟩⟩, ⟨.polynomial 64, [37, 35, 10], ⟨237, true, (88077/250000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (88077/250000)⟩, ⟨69, false, (82309/200000)⟩, ⟨78, true, (101077/250000)⟩, ⟨18, true, (225871/500000)⟩, ⟨58, true, (609309/1000000)⟩, ⟨15, true, (400923/1000000)⟩, ⟨39, true, (48499/100000)⟩, ⟨37, true, (68743/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [40, 15, 13], ⟨249, true, (118361/200000)⟩⟩, ⟨.polynomial 66, [37, 34, 44], ⟨278, true, (204033/500000)⟩⟩, ⟨.polynomial 67, [86, 41, 24], ⟨146, true, (79649/200000)⟩⟩, ⟨.polynomial 68, [42, 16, 45], ⟨469, true, (99119/250000)⟩⟩, ⟨.polynomial 69, [33, 45, 46], ⟨569, true, (92863/250000)⟩⟩, ⟨.polynomial 70, [48, 47, 84], ⟨689, true, (376607/1000000)⟩⟩, ⟨.polynomial 8, [36, 16, 56, 103, 77], ⟨69, true, (68107/250000)⟩⟩, ⟨.polynomial 71, [109, 47, 19, 100, 24], ⟨24, true, (190551/1000000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (190551/1000000)⟩, ⟨69, true, (68107/250000)⟩, ⟨689, true, (376607/1000000)⟩, ⟨569, true, (92863/250000)⟩, ⟨469, true, (99119/250000)⟩, ⟨146, true, (79649/200000)⟩, ⟨278, true, (204033/500000)⟩, ⟨249, true, (118361/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [101, 17, 7, 41, 72], ⟨269, true, (104973/500000)⟩⟩, ⟨.polynomial 73, [109, 32, 108, 101, 23], ⟨45, true, (38023/200000)⟩⟩, ⟨.polynomial 74, [112, 6, 3, 103, 42], ⟨46, true, (168211/1000000)⟩⟩, ⟨.polynomial 75, [113, 5, 108, 2, 12], ⟨268, true, (132547/1000000)⟩⟩, ⟨.polynomial 76, [1, 6, 109, 8, 13], ⟨468, true, (9741/40000)⟩⟩, ⟨.polynomial 77, [43, 7, 110, 8, 67], ⟨69, true, (139413/500000)⟩⟩, ⟨.polynomial 77, [44, 8, 111, 9, 15], ⟨568, true, (160567/500000)⟩⟩, ⟨.polynomial 78, [15, 94, 13, 103, 67], ⟨279, true, (14573/62500)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (14573/62500)⟩, ⟨568, true, (160567/500000)⟩, ⟨69, true, (139413/500000)⟩, ⟨468, true, (9741/40000)⟩, ⟨268, true, (132547/1000000)⟩, ⟨46, true, (168211/1000000)⟩, ⟨45, true, (38023/200000)⟩, ⟨269, true, (104973/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [106, 95, 104, 61, 68], ⟨479, true, (693/5000)⟩⟩, ⟨.polynomial 80, [118, 63, 27, 113, 79], ⟨38, true, (64777/500000)⟩⟩, ⟨.polynomial 81, [114, 12, 6, 64, 80], ⟨368, true, (50417/500000)⟩⟩, ⟨.polynomial 82, [25, 99, 117, 65, 87], ⟨139, true, (19709/100000)⟩⟩, ⟨.polynomial 12, [26, 99, 30, 108, 76], ⟨79, true, (4703/20000)⟩⟩, ⟨.polynomial 18, [102, 121, 109, 26, 1, 120, 91], ⟨137, true, (183511/1000000)⟩⟩, ⟨.polynomial 19, [101, 122, 68, 121, 110, 26, 92], ⟨378, true, (120913/500000)⟩⟩, ⟨.polynomial 19, [102, 123, 69, 122, 111, 27, 75], ⟨59, true, (26313/50000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (26313/50000)⟩, ⟨378, true, (120913/500000)⟩, ⟨137, true, (183511/1000000)⟩, ⟨79, true, (4703/20000)⟩, ⟨139, true, (19709/100000)⟩, ⟨368, true, (50417/500000)⟩, ⟨38, true, (64777/500000)⟩, ⟨479, true, (693/5000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [103, 54, 18, 123, 66, 28, 94], ⟨678, true, (47509/250000)⟩⟩, ⟨.polynomial 83, [25, 122, 2, 127, 121, 51, 41], ⟨36, true, (64637/500000)⟩⟩, ⟨.polynomial 84, [112, 12, 70, 15, 111, 123, 61], ⟨489, true, (12177/62500)⟩⟩, ⟨.polynomial 85, [113, 6, 0, 126, 112, 29, 48], ⟨589, true, (48199/200000)⟩⟩, ⟨.polynomial 86, [122, 125, 25, 129, 121, 31, 102], ⟨126, true, (194229/1000000)⟩⟩, ⟨.polynomial 25, [116, 8, 113, 5, 52, 127, 102], ⟨157, true, (108163/1000000)⟩⟩, ⟨.polynomial 87, [38, 123, 119, 22, 4, 124, 97], ⟨16, true, (52597/250000)⟩⟩, ⟨.polynomial 27, [6, 23, 33, 124, 128, 71, 95], ⟨67, true, (148131/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (148131/1000000)⟩, ⟨16, true, (52597/250000)⟩, ⟨157, true, (108163/1000000)⟩, ⟨126, true, (194229/1000000)⟩, ⟨589, true, (48199/200000)⟩, ⟨489, true, (12177/62500)⟩, ⟨36, true, (64637/500000)⟩, ⟨678, true, (47509/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (148131/1000000)⟩, ⟨16, true, (52597/250000)⟩, ⟨157, true, (108163/1000000)⟩, ⟨126, true, (194229/1000000)⟩, ⟨589, true, (48199/200000)⟩, ⟨36, true, (64637/500000)⟩, ⟨678, true, (47509/250000)⟩, ⟨59, true, (26313/50000)⟩, ⟨378, true, (120913/500000)⟩, ⟨137, true, (183511/1000000)⟩, ⟨79, true, (4703/20000)⟩, ⟨368, true, (50417/500000)⟩, ⟨38, true, (64777/500000)⟩, ⟨479, true, (693/5000)⟩, ⟨279, true, (14573/62500)⟩, ⟨568, true, (160567/500000)⟩, ⟨468, true, (9741/40000)⟩, ⟨268, true, (132547/1000000)⟩, ⟨45, true, (38023/200000)⟩, ⟨24, true, (190551/1000000)⟩, ⟨689, true, (376607/1000000)⟩, ⟨146, true, (79649/200000)⟩, ⟨249, true, (118361/200000)⟩, ⟨237, true, (88077/250000)⟩, ⟨69, false, (82309/200000)⟩, ⟨37, true, (68743/200000)⟩, ⟨13, true, (389227/1000000)⟩, ⟨289, true, (729393/1000000)⟩, ⟨89, true, (752149/1000000)⟩, ⟨27, true, (56959/500000)⟩, ⟨357, false, (446543/1000000)⟩, ⟨278, false, (32851/62500)⟩, ⟨267, false, (181301/1000000)⟩, ⟨78, false, (32669/62500)⟩, ⟨67, false, (21861/100000)⟩, ⟨17, true, (42387/200000)⟩, ⟨167, true, (1123/8000)⟩, ⟨457, true, (26057/250000)⟩, ⟨456, true, (137909/1000000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨256, false, (63937/250000)⟩, ⟨267, true, (7109/62500)⟩, ⟨169, true, (69317/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨247, true, (128779/500000)⟩, ⟨579, true, (27943/200000)⟩, ⟨679, true, (108799/1000000)⟩, ⟨389, true, (80509/200000)⟩, ⟨378, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (68999931/251000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 29, 31, 32, 33, 39, 40, 41, 42, 44, 46, 48, 49, 50, 51, 52, 54, 55, 56, 62, 66, 68, 69, 70, 72, 73, 74, 78, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [91, 22, 20, 19, 28, 87, 59], ⟨69, true, (298111/1000000)⟩⟩, ⟨.polynomial 28, [92, 23, 21, 20, 29, 88, 25], ⟨248, true, (478077/1000000)⟩⟩, ⟨.polynomial 88, [88, 98, 20, 45, 96, 89, 74], ⟨256, true, (15671/125000)⟩⟩, ⟨.polynomial 89, [76, 46, 50, 44, 85, 20, 51], ⟨269, true, (232297/1000000)⟩⟩, ⟨.polynomial 90, [84, 0, 8, 91, 83, 21, 44], ⟨489, true, (110153/500000)⟩⟩, ⟨.polynomial 91, [90, 22, 26, 95, 88, 3, 63], ⟨346, true, (103637/500000)⟩⟩, ⟨.polynomial 31, [24, 15, 43, 32, 99, 91, 61], ⟨47, true, (155801/1000000)⟩⟩, ⟨.polynomial 34, [81, 12, 35, 90, 99, 18, 71], ⟨369, true, (153249/1000000)⟩⟩]
def state18 : List Endpoint := [⟨369, true, (153249/1000000)⟩, ⟨47, true, (155801/1000000)⟩, ⟨346, true, (103637/500000)⟩, ⟨489, true, (110153/500000)⟩, ⟨269, true, (232297/1000000)⟩, ⟨256, true, (15671/125000)⟩, ⟨248, true, (478077/1000000)⟩, ⟨69, true, (298111/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [102, 86, 101, 93, 33, 89, 77], ⟨357, true, (22451/100000)⟩⟩, ⟨.polynomial 92, [99, 51, 56, 12, 36, 92, 69], ⟨168, true, (105521/500000)⟩⟩, ⟨.polynomial 93, [29, 30, 97, 38, 106, 5, 67], ⟨46, true, (5783/31250)⟩⟩, ⟨.polynomial 94, [16, 0, 5], ⟨34, true, (130401/250000)⟩⟩, ⟨.polynomial 39, [17, 13, 95], ⟨13, true, (216331/500000)⟩⟩, ⟨.polynomial 95, [18, 12, 5], ⟨39, true, (290317/500000)⟩⟩, ⟨.polynomial 40, [7, 49, 92], ⟨14, true, (7199/15625)⟩⟩, ⟨.polynomial 41, [4, 106, 31], ⟨48, true, (521581/1000000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (521581/1000000)⟩, ⟨14, true, (7199/15625)⟩, ⟨39, true, (290317/500000)⟩, ⟨13, true, (216331/500000)⟩, ⟨34, true, (130401/250000)⟩, ⟨46, true, (5783/31250)⟩, ⟨168, true, (105521/500000)⟩, ⟨357, true, (22451/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [9, 26, 29], ⟨49, true, (529551/1000000)⟩⟩, ⟨.polynomial 96, [56, 110, 51], ⟨567, true, (133589/1000000)⟩⟩, ⟨.polynomial 97, [57, 109, 33], ⟨58, true, (673333/1000000)⟩⟩, ⟨.polynomial 98, [112, 0, 52], ⟨578, true, (243629/1000000)⟩⟩, ⟨.polynomial 99, [1, 27, 83], ⟨589, true, (161549/500000)⟩⟩, ⟨.polynomial 43, [22, 112, 11], ⟨18, true, (51443/100000)⟩⟩, ⟨.polynomial 44, [22, 113, 28], ⟨78, true, (431167/1000000)⟩⟩, ⟨.polynomial 100, [114, 22, 43], ⟨89, true, (383859/500000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (383859/500000)⟩, ⟨78, true, (431167/1000000)⟩, ⟨18, true, (51443/100000)⟩, ⟨589, true, (161549/500000)⟩, ⟨578, true, (243629/1000000)⟩, ⟨58, true, (673333/1000000)⟩, ⟨567, true, (133589/1000000)⟩, ⟨49, true, (529551/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [67, 20, 16], ⟨239, true, (518201/1000000)⟩⟩, ⟨.polynomial 101, [86, 82, 72], ⟨239, false, (14977/20000)⟩⟩, ⟨.polynomial 102, [113, 70, 58], ⟨467, true, (169257/1000000)⟩⟩, ⟨.polynomial 47, [71, 41, 40], ⟨249, true, (314663/500000)⟩⟩, ⟨.polynomial 103, [26, 0, 85], ⟨489, true, (57727/250000)⟩⟩, ⟨.polynomial 49, [70, 46, 35], ⟨278, true, (436327/1000000)⟩⟩, ⟨.polynomial 104, [0, 44, 103], ⟨289, true, (152499/200000)⟩⟩, ⟨.polynomial 50, [115, 113, 44], ⟨349, true, (61823/125000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (61823/125000)⟩, ⟨289, true, (152499/200000)⟩, ⟨278, true, (436327/1000000)⟩, ⟨489, true, (57727/250000)⟩, ⟨249, true, (314663/500000)⟩, ⟨467, true, (169257/1000000)⟩, ⟨239, false, (14977/20000)⟩, ⟨239, true, (518201/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨349, true, (61823/125000)⟩, ⟨289, true, (152499/200000)⟩, ⟨489, true, (57727/250000)⟩, ⟨467, true, (169257/1000000)⟩, ⟨239, false, (14977/20000)⟩, ⟨239, true, (518201/1000000)⟩, ⟨89, true, (383859/500000)⟩, ⟨78, true, (431167/1000000)⟩, ⟨18, true, (51443/100000)⟩, ⟨589, true, (161549/500000)⟩, ⟨578, true, (243629/1000000)⟩, ⟨58, true, (673333/1000000)⟩, ⟨567, true, (133589/1000000)⟩, ⟨49, true, (529551/1000000)⟩, ⟨48, true, (521581/1000000)⟩, ⟨14, true, (7199/15625)⟩, ⟨39, true, (290317/500000)⟩, ⟨13, true, (216331/500000)⟩, ⟨34, true, (130401/250000)⟩, ⟨46, true, (5783/31250)⟩, ⟨168, true, (105521/500000)⟩, ⟨357, true, (22451/100000)⟩, ⟨47, true, (155801/1000000)⟩, ⟨346, true, (103637/500000)⟩, ⟨269, true, (232297/1000000)⟩, ⟨256, true, (15671/125000)⟩, ⟨69, true, (298111/1000000)⟩, ⟨67, true, (148131/1000000)⟩, ⟨16, true, (52597/250000)⟩, ⟨157, true, (108163/1000000)⟩, ⟨36, true, (64637/500000)⟩, ⟨59, true, (26313/50000)⟩, ⟨378, true, (120913/500000)⟩, ⟨79, true, (4703/20000)⟩, ⟨38, true, (64777/500000)⟩, ⟨479, true, (693/5000)⟩, ⟨279, true, (14573/62500)⟩, ⟨568, true, (160567/500000)⟩, ⟨268, true, (132547/1000000)⟩, ⟨45, true, (38023/200000)⟩, ⟨24, true, (190551/1000000)⟩, ⟨237, true, (88077/250000)⟩, ⟨27, true, (56959/500000)⟩, ⟨357, false, (446543/1000000)⟩, ⟨278, false, (32851/62500)⟩, ⟨78, false, (32669/62500)⟩, ⟨17, true, (42387/200000)⟩, ⟨167, true, (1123/8000)⟩, ⟨457, true, (26057/250000)⟩, ⟨456, true, (137909/1000000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨579, true, (27943/200000)⟩, ⟨679, true, (108799/1000000)⟩, ⟨378, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨368, false, (9898046652133/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 37, 39, 40, 42, 44, 45, 46, 47, 49, 50, 51, 55, 61, 62, 63, 65, 67, 68, 69, 70, 71, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [21, 81, 51], ⟨359, true, (18289/40000)⟩⟩, ⟨.polynomial 52, [33, 82, 74], ⟨389, true, (213913/500000)⟩⟩, ⟨.polynomial 105, [80, 5, 49], ⟨146, true, (50329/125000)⟩⟩, ⟨.polynomial 106, [6, 38, 55], ⟨469, true, (26041/62500)⟩⟩, ⟨.polynomial 107, [36, 47], ⟨358, true, (34067/250000)⟩⟩, ⟨.polynomial 56, [37, 62], ⟨678, true, (12201/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 88, 34, 36, 39, 87, 81], ⟨679, true, (11303/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 89, 35, 37, 13, 5, 81], ⟨689, true, (395307/1000000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (395307/1000000)⟩, ⟨679, true, (11303/100000)⟩, ⟨678, true, (12201/62500)⟩, ⟨358, true, (34067/250000)⟩, ⟨469, true, (26041/62500)⟩, ⟨146, true, (50329/125000)⟩, ⟨389, true, (213913/500000)⟩, ⟨359, true, (18289/40000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [78, 86, 54, 30, 39, 87, 85], ⟨579, true, (146511/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 38, 55, 99, 49, 95, 94], ⟨247, true, (129469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 47, 98, 60, 99, 87, 84], ⟨169, true, (37001/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 2, 44, 101, 104, 36, 35], ⟨267, true, (124161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [78, 3, 45, 102, 30, 95, 12], ⟨347, true, (33021/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [79, 4, 46, 103, 32, 62, 9], ⟨467, true, (187653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [59, 8, 102, 41, 110, 55, 101], ⟨236, true, (2174/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,4, false⟩, [79, 7, 41, 103, 84, 28], ⟨46, false, (277301/1000000)⟩⟩]
def state23 : List Endpoint := [⟨46, false, (277301/1000000)⟩, ⟨236, true, (2174/15625)⟩, ⟨467, true, (187653/1000000)⟩, ⟨347, true, (33021/125000)⟩, ⟨267, true, (124161/1000000)⟩, ⟨169, true, (37001/250000)⟩, ⟨247, true, (129469/500000)⟩, ⟨579, true, (146511/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨46, false, (277301/1000000)⟩, ⟨236, true, (2174/15625)⟩, ⟨467, true, (187653/1000000)⟩, ⟨347, true, (33021/125000)⟩, ⟨267, true, (124161/1000000)⟩, ⟨169, true, (37001/250000)⟩, ⟨247, true, (129469/500000)⟩, ⟨689, true, (395307/1000000)⟩, ⟨679, true, (11303/100000)⟩, ⟨678, true, (12201/62500)⟩, ⟨358, true, (34067/250000)⟩, ⟨146, true, (50329/125000)⟩, ⟨389, true, (213913/500000)⟩, ⟨359, true, (18289/40000)⟩, ⟨289, true, (152499/200000)⟩, ⟨489, true, (57727/250000)⟩, ⟨239, false, (14977/20000)⟩, ⟨239, true, (518201/1000000)⟩, ⟨89, true, (383859/500000)⟩, ⟨78, true, (431167/1000000)⟩, ⟨18, true, (51443/100000)⟩, ⟨589, true, (161549/500000)⟩, ⟨578, true, (243629/1000000)⟩, ⟨58, true, (673333/1000000)⟩, ⟨567, true, (133589/1000000)⟩, ⟨48, true, (521581/1000000)⟩, ⟨14, true, (7199/15625)⟩, ⟨39, true, (290317/500000)⟩, ⟨13, true, (216331/500000)⟩, ⟨168, true, (105521/500000)⟩, ⟨47, true, (155801/1000000)⟩, ⟨346, true, (103637/500000)⟩, ⟨69, true, (298111/1000000)⟩, ⟨157, true, (108163/1000000)⟩, ⟨36, true, (64637/500000)⟩, ⟨378, true, (120913/500000)⟩, ⟨38, true, (64777/500000)⟩, ⟨479, true, (693/5000)⟩, ⟨279, true, (14573/62500)⟩, ⟨268, true, (132547/1000000)⟩, ⟨45, true, (38023/200000)⟩, ⟨27, true, (56959/500000)⟩, ⟨278, false, (32851/62500)⟩, ⟨457, true, (26057/250000)⟩, ⟨378, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 36, 38, 39, 42, 45, 46, 48, 50, 51, 52, 54, 55, 58, 60, 64, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 92, 93, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [54, 7, 32, 72, 54], ⟨69, false, (97047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,7, false⟩, [55, 8, 33, 73, 42, 43, 39], ⟨267, false, (15667/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, false⟩, [56, 9, 34, 74, 77, 51, 15], ⟨356, true, (235731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [57, 10, 35, 75, 28, 18], ⟨468, true, (129869/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [58, 11, 36, 76, 61, 50, 68], ⟨156, false, (646799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [59, 12, 37, 77, 28, 26], ⟨568, true, (337961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 37, 75, 7, 85, 81, 46], ⟨56, true, (52421/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 3, 46, 76, 85, 33, 27], ⟨16, true, (226237/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (226237/1000000)⟩, ⟨56, true, (52421/200000)⟩, ⟨568, true, (337961/1000000)⟩, ⟨156, false, (646799/1000000)⟩, ⟨468, true, (129869/500000)⟩, ⟨356, true, (235731/1000000)⟩, ⟨267, false, (15667/100000)⟩, ⟨69, false, (97047/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [60, 4, 47, 77, 49, 38, 27], ⟨67, true, (167033/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [51, 18, 48, 13, 47, 23], ⟨269, true, (47783/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 3,8, false⟩, [61, 17, 0, 49, 81, 22], ⟨368, true, (106641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 48, 77, 14, 78, 22, 16], ⟨167, true, (73539/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 73, 78, 47, 40, 32, 85], ⟨17, true, (47533/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,6, true⟩, [60, 74, 79, 48, 47, 85, 12], ⟨67, false, (198369/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [61, 75, 80, 49, 50, 68], ⟨78, false, (129667/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [62, 76, 81, 50, 42, 33], ⟨79, true, (256289/1000000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (256289/1000000)⟩, ⟨78, false, (129667/250000)⟩, ⟨67, false, (198369/1000000)⟩, ⟨17, true, (47533/200000)⟩, ⟨167, true, (73539/500000)⟩, ⟨368, true, (106641/1000000)⟩, ⟨269, true, (47783/200000)⟩, ⟨67, true, (167033/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 77, 82, 51, 33, 30], ⟨279, true, (243429/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,5, true⟩, [64, 78, 83, 52, 27, 65], ⟨357, false, (440837/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [13, 6, 42, 51, 97, 96, 95], ⟨27, true, (2873/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 82, 41, 52, 16, 86, 8], ⟨367, true, (22239/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [65, 81, 28, 29, 25, 82], ⟨179, true, (47001/500000)⟩⟩, ⟨.polynomial 59, [55, 12, 1], ⟨37, true, (203751/500000)⟩⟩, ⟨.polynomial 60, [96, 9, 55], ⟨15, true, (109707/250000)⟩⟩, ⟨.polynomial 61, [16, 95, 17], ⟨58, true, (346533/500000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (346533/500000)⟩, ⟨15, true, (109707/250000)⟩, ⟨37, true, (203751/500000)⟩, ⟨179, true, (47001/500000)⟩, ⟨367, true, (22239/200000)⟩, ⟨27, true, (2873/25000)⟩, ⟨357, false, (440837/1000000)⟩, ⟨279, true, (243429/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨58, true, (346533/500000)⟩, ⟨15, true, (109707/250000)⟩, ⟨37, true, (203751/500000)⟩, ⟨179, true, (47001/500000)⟩, ⟨367, true, (22239/200000)⟩, ⟨27, true, (2873/25000)⟩, ⟨357, false, (440837/1000000)⟩, ⟨279, true, (243429/1000000)⟩, ⟨79, true, (256289/1000000)⟩, ⟨78, false, (129667/250000)⟩, ⟨67, false, (198369/1000000)⟩, ⟨67, true, (167033/1000000)⟩, ⟨16, true, (226237/1000000)⟩, ⟨56, true, (52421/200000)⟩, ⟨267, false, (15667/100000)⟩, ⟨69, false, (97047/250000)⟩, ⟨46, false, (277301/1000000)⟩, ⟨236, true, (2174/15625)⟩, ⟨467, true, (187653/1000000)⟩, ⟨267, true, (124161/1000000)⟩, ⟨247, true, (129469/500000)⟩, ⟨679, true, (11303/100000)⟩, ⟨678, true, (12201/62500)⟩, ⟨389, true, (213913/500000)⟩, ⟨239, false, (14977/20000)⟩, ⟨578, true, (243629/1000000)⟩, ⟨567, true, (133589/1000000)⟩, ⟨39, true, (290317/500000)⟩, ⟨168, true, (105521/500000)⟩, ⟨479, true, (693/5000)⟩, ⟨268, true, (132547/1000000)⟩, ⟨278, false, (32851/62500)⟩, ⟨457, true, (26057/250000)⟩, ⟨378, false, (151639/500000)⟩, ⟨389, false, (122808756178559/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 22, 23, 24, 25, 26, 28, 30, 32, 33, 36, 40, 46, 48, 51, 53, 61, 63, 66, 67, 68, 71, 75, 76, 78, 79, 80, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [12, 52, 28], ⟨18, true, (530279/1000000)⟩⟩, ⟨.polynomial 62, [12, 53, 23], ⟨78, true, (455249/1000000)⟩⟩, ⟨.polynomial 62, [11, 13, 54], ⟨678, false, (51727/200000)⟩⟩, ⟨.polynomial 108, [1, 11, 46], ⟨89, true, (402269/500000)⟩⟩, ⟨.polynomial 64, [21, 23, 8], ⟨237, true, (93623/250000)⟩⟩, ⟨.polynomial 66, [24, 35, 27], ⟨278, true, (112981/250000)⟩⟩, ⟨.polynomial 109, [0, 13, 49], ⟨289, true, (788353/1000000)⟩⟩, ⟨.polynomial 68, [25, 36, 28], ⟨469, true, (439283/1000000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (439283/1000000)⟩, ⟨289, true, (788353/1000000)⟩, ⟨278, true, (112981/250000)⟩, ⟨237, true, (93623/250000)⟩, ⟨89, true, (402269/500000)⟩, ⟨678, false, (51727/200000)⟩, ⟨78, true, (455249/1000000)⟩, ⟨18, true, (530279/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 110, [52, 11, 51], ⟨189, true, (140001/500000)⟩⟩, ⟨.polynomial 70, [31, 30, 52], ⟨689, true, (200623/500000)⟩⟩, ⟨.polynomial 111, [68, 6, 66, 63, 48], ⟨29, true, (22549/200000)⟩⟩, ⟨.polynomial 112, [22, 7, 63, 19, 20], ⟨69, true, (305049/1000000)⟩⟩, ⟨.polynomial 113, [71, 5, 1, 63, 36], ⟨28, true, (111907/1000000)⟩⟩, ⟨.polynomial 71, [70, 33, 18, 62, 27], ⟨24, true, (221923/1000000)⟩⟩, ⟨.polynomial 73, [69, 46, 68, 62, 20], ⟨45, true, (3009/15625)⟩⟩, ⟨.polynomial 74, [72, 7, 3, 64, 31], ⟨269, true, (24963/100000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (24963/100000)⟩, ⟨45, true, (3009/15625)⟩, ⟨24, true, (221923/1000000)⟩, ⟨28, true, (111907/1000000)⟩, ⟨69, true, (305049/1000000)⟩, ⟨29, true, (22549/200000)⟩, ⟨689, true, (200623/500000)⟩, ⟨189, true, (140001/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [73, 6, 68, 0, 31], ⟨268, true, (155933/1000000)⟩⟩, ⟨.polynomial 114, [19, 60, 15, 63, 50], ⟨79, true, (132281/500000)⟩⟩, ⟨.polynomial 115, [44, 61, 43, 39, 15], ⟨579, true, (154507/1000000)⟩⟩, ⟨.polynomial 80, [6, 42, 15, 70, 54], ⟨38, true, (34997/250000)⟩⟩, ⟨.polynomial 116, [0, 11, 19, 43, 57], ⟨138, true, (151777/500000)⟩⟩, ⟨.polynomial 81, [72, 11, 4, 44, 56], ⟨368, true, (59343/500000)⟩⟩, ⟨.polynomial 82, [49, 13, 75, 45, 59], ⟨139, true, (230881/1000000)⟩⟩, ⟨.polynomial 117, [0, 66, 69, 14, 57], ⟨179, true, (48553/500000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (48553/500000)⟩, ⟨139, true, (230881/1000000)⟩, ⟨368, true, (59343/500000)⟩, ⟨138, true, (151777/500000)⟩, ⟨38, true, (34997/250000)⟩, ⟨579, true, (154507/1000000)⟩, ⟨79, true, (132281/500000)⟩, ⟨268, true, (155933/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨179, true, (48553/500000)⟩, ⟨368, true, (59343/500000)⟩, ⟨138, true, (151777/500000)⟩, ⟨579, true, (154507/1000000)⟩, ⟨79, true, (132281/500000)⟩, ⟨268, true, (155933/1000000)⟩, ⟨45, true, (3009/15625)⟩, ⟨24, true, (221923/1000000)⟩, ⟨29, true, (22549/200000)⟩, ⟨689, true, (200623/500000)⟩, ⟨237, true, (93623/250000)⟩, ⟨89, true, (402269/500000)⟩, ⟨78, true, (455249/1000000)⟩, ⟨18, true, (530279/1000000)⟩, ⟨58, true, (346533/500000)⟩, ⟨15, true, (109707/250000)⟩, ⟨67, false, (198369/1000000)⟩, ⟨67, true, (167033/1000000)⟩, ⟨56, true, (52421/200000)⟩, ⟨236, true, (2174/15625)⟩, ⟨267, true, (124161/1000000)⟩, ⟨247, true, (129469/500000)⟩, ⟨679, true, (11303/100000)⟩, ⟨389, true, (213913/500000)⟩, ⟨278, false, (32851/62500)⟩, ⟨378, false, (151639/500000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 2, 3, 5, 6, 7, 9, 10, 13, 14, 19, 20, 22, 23, 24, 25, 34, 35, 37, 41, 43, 44, 45, 47, 55, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 118, [37, 14, 1, 15, 2, 18, 32], ⟨168, true, (223733/1000000)⟩⟩, ⟨.polynomial 19, [34, 44, 24, 43, 37, 15, 30], ⟨378, true, (257191/1000000)⟩⟩, ⟨.polynomial 20, [35, 20, 11, 44, 24, 16, 31], ⟨678, true, (26521/125000)⟩⟩, ⟨.polynomial 83, [13, 44, 1, 47, 43, 20, 27], ⟨36, true, (141321/1000000)⟩⟩, ⟨.polynomial 119, [24, 15, 1, 12, 9, 8, 28], ⟨69, true, (78511/250000)⟩⟩, ⟨.polynomial 26, [4, 12, 46, 44, 18, 43, 32], ⟨16, true, (242533/1000000)⟩⟩, ⟨.polynomial 27, [3, 13, 18, 44, 47, 27, 33], ⟨67, true, (171979/1000000)⟩⟩, ⟨.polynomial 120, [29, 14, 11, 45, 2, 28, 23], ⟨249, true, (10319/15625)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (10319/15625)⟩, ⟨67, true, (171979/1000000)⟩, ⟨16, true, (242533/1000000)⟩, ⟨69, true, (78511/250000)⟩, ⟨36, true, (141321/1000000)⟩, ⟨678, true, (26521/125000)⟩, ⟨378, true, (257191/1000000)⟩, ⟨168, true, (223733/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [49, 0, 17, 15, 19, 46, 35], ⟨69, true, (85337/250000)⟩⟩, ⟨.polynomial 121, [15, 14, 44, 53, 23, 47, 39], ⟨256, true, (27393/200000)⟩⟩, ⟨.polynomial 89, [43, 29, 33, 30, 46, 15, 35], ⟨269, true, (265633/1000000)⟩⟩, ⟨.polynomial 44, [4, 52, 8], ⟨78, true, (477147/1000000)⟩⟩, ⟨.polynomial 100, [53, 3, 21], ⟨89, true, (417797/500000)⟩⟩, ⟨.polynomial 100, [54, 4, 41], ⟨689, false, (442147/1000000)⟩⟩, ⟨.polynomial 52, [12, 50, 47], ⟨389, true, (443191/1000000)⟩⟩, ⟨.polynomial 122, [49, 15, 48], ⟨189, true, (141553/500000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (141553/500000)⟩, ⟨389, true, (443191/1000000)⟩, ⟨689, false, (442147/1000000)⟩, ⟨89, true, (417797/500000)⟩, ⟨78, true, (477147/1000000)⟩, ⟨269, true, (265633/1000000)⟩, ⟨256, true, (27393/200000)⟩, ⟨69, true, (85337/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨189, true, (141553/500000)⟩, ⟨389, true, (443191/1000000)⟩, ⟨689, false, (442147/1000000)⟩, ⟨89, true, (417797/500000)⟩, ⟨78, true, (477147/1000000)⟩, ⟨269, true, (265633/1000000)⟩, ⟨256, true, (27393/200000)⟩, ⟨69, true, (85337/250000)⟩, ⟨16, true, (242533/1000000)⟩, ⟨36, true, (141321/1000000)⟩, ⟨678, true, (26521/125000)⟩, ⟨179, true, (48553/500000)⟩, ⟨579, true, (154507/1000000)⟩, ⟨79, true, (132281/500000)⟩, ⟨268, true, (155933/1000000)⟩, ⟨29, true, (22549/200000)⟩, ⟨679, true, (11303/100000)⟩, ⟨278, false, (32851/62500)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 16, 19, 20, 21, 24, 38, 40, 42, 44, 45, 47, 52, 53, 57, 58, 60] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 123, [10, 16, 2], ⟨789, false, (116949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [22, 24, 9, 10, 14, 23, 12], ⟨679, true, (59027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [23, 25, 10, 11, 5, 3, 2], ⟨689, true, (83957/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [23, 15, 16, 28, 29, 9, 8], ⟨267, true, (134949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [23, 1, 11, 28, 19, 22], ⟨269, false, (19357/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 7,8, true⟩, [24, 2, 12, 29, 9, 4], ⟨678, true, (21313/100000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (21313/100000)⟩, ⟨269, false, (19357/62500)⟩, ⟨267, true, (134949/1000000)⟩, ⟨689, true, (83957/200000)⟩, ⟨679, true, (59027/500000)⟩, ⟨789, false, (116949/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨278, false, (32851/62500)⟩, ⟨678, true, (21313/100000)⟩, ⟨268, true, (155933/1000000)⟩, ⟨267, true, (134949/1000000)⟩, ⟨269, false, (19357/62500)⟩, ⟨679, true, (59027/500000)⟩, ⟨689, true, (83957/200000)⟩]
def zeroTest : BaryTest := ⟨(2,8,7),6,6,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-336877677/75088000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate32 (⟨278, false, (32851/62500)⟩) (by decide +kernel), hstate32 (⟨678, true, (21313/100000)⟩) (by decide +kernel), hstate32 (⟨268, true, (155933/1000000)⟩) (by decide +kernel), hstate32 (⟨267, true, (134949/1000000)⟩) (by decide +kernel), hstate32 (⟨269, false, (19357/62500)⟩) (by decide +kernel), hstate32 (⟨679, true, (59027/500000)⟩) (by decide +kernel), hstate32 (⟨689, true, (83957/200000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmp
