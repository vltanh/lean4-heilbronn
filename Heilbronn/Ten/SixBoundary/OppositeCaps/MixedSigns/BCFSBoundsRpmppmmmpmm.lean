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

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmpmm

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (5380890389/7875125000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨357, false, (3526889/6275000)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (21605027/50200000)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (23269418781/200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (221380939527/500000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (44118000951/250000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (1999599148437/10040000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5380890389/7875125000))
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
    cap_seed hs (4,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((8507342571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (3526889/6275000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((3526889/6275000))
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
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((1051548539/2520040000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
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
    cap_seed hs (0,1,7) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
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
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,8,9) true (221380939527/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-221380939527/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpm.Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    signed_clause hs C63.terms (by simpa [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 78, 53], ⟨13, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [79, 76, 35], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [77, 76, 32], ⟨89, true, (385163/1000000)⟩⟩, ⟨.polynomial 3, [74, 69, 56], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [60, 52, 43], ⟨349, true, (56123/125000)⟩⟩, ⟨.polynomial 5, [47, 45, 38], ⟨148, true, (302347/1000000)⟩⟩, ⟨.polynomial 6, [93, 81, 90, 87, 28], ⟨36, true, (50653/500000)⟩⟩, ⟨.polynomial 7, [94, 62, 91, 66, 35], ⟨358, true, (48377/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨148, true, (302347/1000000)⟩, ⟨349, true, (56123/125000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨89, true, (385163/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨13, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 59, 63, 61, 17], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 9, [64, 59, 4, 60, 18], ⟨389, true, (60397/500000)⟩⟩, ⟨.polynomial 10, [9, 46, 87, 64, 33], ⟨139, true, (27499/200000)⟩⟩, ⟨.polynomial 11, [76, 40, 72, 43, 22], ⟨178, true, (49211/500000)⟩⟩, ⟨.polynomial 12, [75, 41, 72, 44, 23], ⟨189, true, (28943/250000)⟩⟩, ⟨.polynomial 13, [81, 93, 55, 105, 78, 96, 36], ⟨247, true, (42167/250000)⟩⟩, ⟨.polynomial 14, [67, 93, 65, 96, 5, 95, 41], ⟨168, true, (129337/1000000)⟩⟩, ⟨.polynomial 15, [47, 102, 63, 97, 4, 95, 36], ⟨137, true, (78967/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (78967/500000)⟩, ⟨168, true, (129337/1000000)⟩, ⟨247, true, (42167/250000)⟩, ⟨189, true, (28943/250000)⟩, ⟨178, true, (49211/500000)⟩, ⟨139, true, (27499/200000)⟩, ⟨389, true, (60397/500000)⟩, ⟨138, true, (167159/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 95, 4, 99, 10, 96, 39], ⟨478, true, (148141/1000000)⟩⟩, ⟨.polynomial 17, [46, 99, 4, 97, 49, 96, 38], ⟨178, true, (133613/1000000)⟩⟩, ⟨.polynomial 18, [86, 93, 61, 106, 85, 16, 30], ⟨48, true, (60349/200000)⟩⟩, ⟨.polynomial 19, [73, 94, 57, 103, 72, 98, 37], ⟨356, true, (1633/8000)⟩⟩, ⟨.polynomial 19, [74, 95, 58, 104, 73, 99, 27], ⟨18, true, (71427/200000)⟩⟩, ⟨.polynomial 20, [6, 114, 96, 89, 0, 88, 34], ⟨16, true, (9001/50000)⟩⟩, ⟨.polynomial 20, [7, 115, 97, 90, 1, 89, 42], ⟨248, true, (284873/1000000)⟩⟩, ⟨.polynomial 21, [76, 0, 74, 91, 14, 90, 39], ⟨168, true, (156277/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (156277/1000000)⟩, ⟨248, true, (284873/1000000)⟩, ⟨16, true, (9001/50000)⟩, ⟨18, true, (71427/200000)⟩, ⟨356, true, (1633/8000)⟩, ⟨48, true, (60349/200000)⟩, ⟨178, true, (133613/1000000)⟩, ⟨478, true, (148141/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [117, 77, 91, 23, 114, 82, 39], ⟨46, true, (81427/500000)⟩⟩, ⟨.polynomial 23, [108, 9, 71, 24, 105, 83, 33], ⟨47, true, (135821/1000000)⟩⟩, ⟨.polynomial 24, [1, 17, 101, 84, 7, 79, 52], ⟨468, true, (88173/500000)⟩⟩, ⟨.polynomial 25, [108, 18, 102, 81, 106, 80, 53], ⟨568, true, (5659/25000)⟩⟩, ⟨.polynomial 25, [109, 19, 103, 82, 107, 81, 29], ⟨13, true, (157593/500000)⟩⟩, ⟨.polynomial 26, [121, 71, 109, 97, 118, 76, 54], ⟨257, true, (7487/62500)⟩⟩, ⟨.polynomial 27, [117, 72, 110, 88, 115, 77, 55], ⟨357, true, (26737/125000)⟩⟩, ⟨.polynomial 27, [118, 73, 111, 89, 116, 78, 37], ⟨14, true, (143279/500000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (143279/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩, ⟨13, true, (157593/500000)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨47, true, (135821/1000000)⟩, ⟨46, true, (81427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [112, 26, 105, 79, 111, 74, 57], ⟨578, true, (75729/500000)⟩⟩, ⟨.polynomial 29, [82, 74, 62, 91, 23, 75, 38], ⟨379, true, (107551/1000000)⟩⟩, ⟨.polynomial 30, [128, 6, 106, 109, 126, 85, 61], ⟨268, true, (93637/1000000)⟩⟩, ⟨.polynomial 31, [122, 67, 117, 1, 6, 70, 43], ⟨79, true, (17801/125000)⟩⟩, ⟨.polynomial 32, [94, 65, 27, 75, 91, 68, 41], ⟨379, true, (56639/500000)⟩⟩, ⟨.polynomial 33, [5, 66, 79, 34, 11, 24, 41], ⟨17, true, (115813/1000000)⟩⟩, ⟨.polynomial 34, [106, 67, 80, 98, 24, 25, 42], ⟨127, true, (90203/500000)⟩⟩, ⟨.polynomial 35, [32, 17, 92], ⟨13, true, (187163/500000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (187163/500000)⟩, ⟨127, true, (90203/500000)⟩, ⟨17, true, (115813/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (17801/125000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨379, true, (107551/1000000)⟩, ⟨578, true, (75729/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (187163/500000)⟩, ⟨127, true, (90203/500000)⟩, ⟨17, true, (115813/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (17801/125000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨578, true, (75729/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨47, true, (135821/1000000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨16, true, (9001/50000)⟩, ⟨356, true, (1633/8000)⟩, ⟨178, true, (133613/1000000)⟩, ⟨478, true, (148141/1000000)⟩, ⟨137, true, (78967/500000)⟩, ⟨139, true, (27499/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 29, 31, 32, 33, 36, 40, 42, 43, 44, 45, 48, 50, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 107, 108, 109, 110, 112, 115, 116, 117, 120, 121, 123, 124, 127, 128, 129, 130, 131, 132, 133, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [22, 79, 62], ⟨37, true, (143653/500000)⟩⟩, ⟨.polynomial 37, [12, 3, 56], ⟨14, true, (172317/500000)⟩⟩, ⟨.polynomial 38, [14, 80, 12], ⟨48, true, (2161/5000)⟩⟩, ⟨.polynomial 39, [84, 5, 54], ⟨15, true, (301813/1000000)⟩⟩, ⟨.polynomial 40, [85, 8, 53], ⟨59, true, (41051/125000)⟩⟩, ⟨.polynomial 41, [19, 83, 18], ⟨18, true, (429297/1000000)⟩⟩, ⟨.polynomial 42, [79, 11, 16], ⟨248, true, (362983/1000000)⟩⟩, ⟨.polynomial 43, [77, 12, 54], ⟨278, true, (279637/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (279637/1000000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨18, true, (429297/1000000)⟩, ⟨59, true, (41051/125000)⟩, ⟨15, true, (301813/1000000)⟩, ⟨48, true, (2161/5000)⟩, ⟨14, true, (172317/500000)⟩, ⟨37, true, (143653/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [15, 11, 57], ⟨359, true, (210087/500000)⟩⟩, ⟨.polynomial 45, [64, 26, 25], ⟨148, true, (187377/500000)⟩⟩, ⟨.polynomial 46, [27, 63, 56], ⟨489, true, (334141/1000000)⟩⟩, ⟨.polynomial 47, [5, 46], ⟨17, true, (30467/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 27, 94, 34, 92, 31, 62], ⟨169, true, (25979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 76, 27, 35, 96, 82, 73], ⟨456, true, (16517/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 69, 2, 25, 9, 71, 64], ⟨579, true, (61037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 66, 3, 96, 106, 90, 89], ⟨247, true, (128733/500000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (128733/500000)⟩, ⟨579, true, (61037/500000)⟩, ⟨456, true, (16517/125000)⟩, ⟨169, true, (25979/250000)⟩, ⟨17, true, (30467/200000)⟩, ⟨489, true, (334141/1000000)⟩, ⟨148, true, (187377/500000)⟩, ⟨359, true, (210087/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [56, 67, 4, 97, 100, 37, 36], ⟨378, true, (6769/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 68, 5, 98, 29, 3, 73], ⟨467, true, (164731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 27, 96, 100, 110, 95, 94], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [57, 4, 23, 100, 16, 77, 8], ⟨478, true, (189719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 87, 93, 1, 110, 105, 103], ⟨56, true, (259199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 88, 94, 2, 110, 21, 19], ⟨16, true, (183219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 89, 95, 3, 109, 21, 33], ⟨67, true, (64493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [57, 90, 96, 4, 46, 97], ⟨126, true, (23019/125000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩, ⟨16, true, (183219/1000000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨478, true, (189719/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨378, true, (6769/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 91, 97, 5, 32, 31, 83], ⟨567, true, (58583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [58, 88, 1, 6, 100, 94, 85], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 89, 2, 7, 19, 91, 16], ⟨468, true, (93837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 90, 3, 8, 19, 10, 43], ⟨678, true, (137533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 83, 29, 12, 104, 93, 48], ⟨378, true, (114783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 84, 47, 95, 20, 86, 79], ⟨579, true, (63857/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [57, 76, 83, 10, 104, 102, 101], ⟨127, true, (27207/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 77, 84, 11, 87, 44, 18], ⟨167, true, (71323/500000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (71323/500000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (63857/500000)⟩, ⟨378, true, (114783/1000000)⟩, ⟨678, true, (137533/1000000)⟩, ⟨468, true, (93837/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨567, true, (58583/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (71323/500000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (63857/500000)⟩, ⟨378, true, (114783/1000000)⟩, ⟨678, true, (137533/1000000)⟩, ⟨468, true, (93837/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨567, true, (58583/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩, ⟨16, true, (183219/1000000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨478, true, (189719/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨169, true, (25979/250000)⟩, ⟨18, true, (429297/1000000)⟩, ⟨15, true, (301813/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨578, true, (75729/500000)⟩, ⟨568, true, (5659/25000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨356, true, (1633/8000)⟩, ⟨178, true, (133613/1000000)⟩, ⟨139, true, (27499/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 26, 28, 35, 37, 38, 41, 44, 45, 47, 48, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 103, 105, 106, 107, 108, 110, 112, 113, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [32, 0, 7, 54, 83, 82, 81], ⟨27, true, (7141/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 26, 21, 55, 25, 65, 64], ⟨367, true, (27829/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [32, 53, 4, 22, 19, 18, 77], ⟨17, true, (184279/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 54, 5, 23, 68, 30, 29], ⟨137, true, (107517/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [34, 55, 6, 24, 59, 27, 19], ⟨167, true, (7507/50000)⟩⟩, ⟨.polynomial 0, [34, 15, 69], ⟨13, true, (15101/40000)⟩⟩, ⟨.polynomial 48, [35, 15, 4], ⟨37, true, (42701/125000)⟩⟩, ⟨.polynomial 49, [29, 81, 12], ⟨48, true, (55441/125000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (55441/125000)⟩, ⟨37, true, (42701/125000)⟩, ⟨13, true, (15101/40000)⟩, ⟨167, true, (7507/50000)⟩, ⟨137, true, (107517/500000)⟩, ⟨17, true, (184279/1000000)⟩, ⟨367, true, (27829/250000)⟩, ⟨27, true, (7141/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [84, 5, 62], ⟨15, true, (370279/1000000)⟩⟩, ⟨.polynomial 51, [20, 83, 30], ⟨58, true, (578559/1000000)⟩⟩, ⟨.polynomial 1, [20, 84, 33], ⟨18, true, (27031/62500)⟩⟩, ⟨.polynomial 52, [20, 85, 15], ⟨78, true, (359519/1000000)⟩⟩, ⟨.polynomial 3, [25, 20, 76], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 53, [83, 32, 18], ⟨248, true, (374311/1000000)⟩⟩, ⟨.polynomial 54, [72, 28, 9], ⟨146, true, (407871/1000000)⟩⟩, ⟨.polynomial 5, [73, 27, 40], ⟨148, true, (104083/250000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (104083/250000)⟩, ⟨146, true, (407871/1000000)⟩, ⟨248, true, (374311/1000000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨78, true, (359519/1000000)⟩, ⟨18, true, (27031/62500)⟩, ⟨58, true, (578559/1000000)⟩, ⟨15, true, (370279/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [28, 72, 67], ⟨489, true, (375719/1000000)⟩⟩, ⟨.polynomial 6, [96, 91, 95, 28, 61], ⟨36, true, (106763/1000000)⟩⟩, ⟨.polynomial 10, [12, 71, 93, 83, 63], ⟨139, true, (147107/1000000)⟩⟩, ⟨.polynomial 56, [8, 71, 94, 44, 61], ⟨189, true, (126233/1000000)⟩⟩, ⟨.polynomial 57, [85, 78, 16, 82, 56], ⟨157, true, (101013/1000000)⟩⟩, ⟨.polynomial 17, [72, 12, 1, 97, 73, 11, 64], ⟨178, true, (151489/1000000)⟩⟩, ⟨.polynomial 18, [93, 96, 7, 102, 92, 11, 68], ⟨126, true, (48309/250000)⟩⟩, ⟨.polynomial 58, [91, 97, 8, 101, 87, 15, 64], ⟨346, true, (194599/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (194599/1000000)⟩, ⟨126, true, (48309/250000)⟩, ⟨178, true, (151489/1000000)⟩, ⟨157, true, (101013/1000000)⟩, ⟨189, true, (126233/1000000)⟩, ⟨139, true, (147107/1000000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨489, true, (375719/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [89, 98, 79, 102, 88, 14, 65], ⟨356, true, (207227/1000000)⟩⟩, ⟨.polynomial 20, [48, 109, 99, 96, 14, 95, 62], ⟨16, true, (198371/1000000)⟩⟩, ⟨.polynomial 21, [90, 12, 89, 97, 53, 96, 66], ⟨168, true, (168879/1000000)⟩⟩, ⟨.polynomial 22, [111, 91, 97, 21, 108, 95, 66], ⟨46, true, (86233/500000)⟩⟩, ⟨.polynomial 59, [109, 55, 102, 15, 108, 92, 76], ⟨268, true, (24141/250000)⟩⟩, ⟨.polynomial 23, [106, 25, 90, 23, 105, 97, 64], ⟨47, true, (31019/200000)⟩⟩, ⟨.polynomial 24, [2, 57, 104, 98, 22, 94, 78], ⟨468, true, (4969/25000)⟩⟩, ⟨.polynomial 25, [42, 58, 105, 96, 21, 95, 79], ⟨568, true, (241083/1000000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (241083/1000000)⟩, ⟨468, true, (4969/25000)⟩, ⟨47, true, (31019/200000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (86233/500000)⟩, ⟨168, true, (168879/1000000)⟩, ⟨16, true, (198371/1000000)⟩, ⟨356, true, (207227/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [111, 90, 108, 100, 25, 94, 79], ⟨357, true, (44833/200000)⟩⟩, ⟨.polynomial 28, [109, 17, 21, 95, 23, 91, 80], ⟨578, true, (36369/200000)⟩⟩, ⟨.polynomial 31, [113, 86, 25, 52, 28, 36, 69], ⟨79, true, (88797/500000)⟩⟩, ⟨.polynomial 60, [100, 86, 62, 37, 63, 87, 66], ⟨379, true, (113897/1000000)⟩⟩, ⟨.polynomial 35, [18, 10, 100], ⟨13, true, (199067/500000)⟩⟩, ⟨.polynomial 36, [19, 46, 35], ⟨37, true, (69413/200000)⟩⟩, ⟨.polynomial 37, [8, 35, 96], ⟨14, true, (216187/500000)⟩⟩, ⟨.polynomial 38, [11, 113, 8], ⟨48, true, (232113/500000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (232113/500000)⟩, ⟨14, true, (216187/500000)⟩, ⟨37, true, (69413/200000)⟩, ⟨13, true, (199067/500000)⟩, ⟨379, true, (113897/1000000)⟩, ⟨79, true, (88797/500000)⟩, ⟨578, true, (36369/200000)⟩, ⟨357, true, (44833/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨48, true, (232113/500000)⟩, ⟨14, true, (216187/500000)⟩, ⟨37, true, (69413/200000)⟩, ⟨13, true, (199067/500000)⟩, ⟨379, true, (113897/1000000)⟩, ⟨79, true, (88797/500000)⟩, ⟨578, true, (36369/200000)⟩, ⟨357, true, (44833/200000)⟩, ⟨568, true, (241083/1000000)⟩, ⟨468, true, (4969/25000)⟩, ⟨47, true, (31019/200000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (86233/500000)⟩, ⟨168, true, (168879/1000000)⟩, ⟨16, true, (198371/1000000)⟩, ⟨356, true, (207227/1000000)⟩, ⟨346, true, (194599/1000000)⟩, ⟨126, true, (48309/250000)⟩, ⟨178, true, (151489/1000000)⟩, ⟨157, true, (101013/1000000)⟩, ⟨139, true, (147107/1000000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨489, true, (375719/1000000)⟩, ⟨146, true, (407871/1000000)⟩, ⟨78, true, (359519/1000000)⟩, ⟨137, true, (107517/500000)⟩, ⟨17, true, (184279/1000000)⟩, ⟨27, true, (7141/62500)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (63857/500000)⟩, ⟨378, true, (114783/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨478, true, (189719/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 36, 37, 39, 41, 42, 43, 46, 51, 52, 53, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [80, 26, 19], ⟨15, true, (94573/250000)⟩⟩, ⟨.polynomial 40, [81, 6, 30], ⟨59, true, (99577/250000)⟩⟩, ⟨.polynomial 41, [16, 80, 15], ⟨18, true, (1841/4000)⟩⟩, ⟨.polynomial 61, [37, 77, 19], ⟨234, true, (210127/500000)⟩⟩, ⟨.polynomial 42, [78, 15, 13], ⟨248, true, (97081/250000)⟩⟩, ⟨.polynomial 62, [22, 16, 18], ⟨128, true, (458679/1000000)⟩⟩, ⟨.polynomial 44, [13, 10, 35], ⟨359, true, (29111/62500)⟩⟩, ⟨.polynomial 45, [69, 40, 25], ⟨148, true, (13569/31250)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (13569/31250)⟩, ⟨359, true, (29111/62500)⟩, ⟨128, true, (458679/1000000)⟩, ⟨248, true, (97081/250000)⟩, ⟨234, true, (210127/500000)⟩, ⟨18, true, (1841/4000)⟩, ⟨59, true, (99577/250000)⟩, ⟨15, true, (94573/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 63, [4], ⟨123, true, (210127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 25, 21, 30, 89, 16, 74], ⟨567, true, (120747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 25, 42, 31, 89, 30, 69], ⟨169, true, (109/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 79, 25, 32, 11, 81, 3], ⟨468, true, (40101/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 80, 26, 33, 36, 42, 30], ⟨678, true, (77603/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 75, 39, 23, 11, 76, 72], ⟨579, true, (130707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [66, 2, 92, 26, 103, 10, 91], ⟨236, true, (66709/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 34, 41, 95, 103, 91, 90], ⟨247, true, (257923/1000000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (257923/1000000)⟩, ⟨236, true, (66709/500000)⟩, ⟨579, true, (130707/1000000)⟩, ⟨678, true, (77603/500000)⟩, ⟨468, true, (40101/200000)⟩, ⟨169, true, (109/1000)⟩, ⟨567, true, (120747/1000000)⟩, ⟨123, true, (210127/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 35, 42, 96, 28, 47, 39], ⟨467, true, (89281/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [66, 3, 22, 97, 17, 81, 39], ⟨478, true, (206357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 34, 92, 3, 105, 101, 99], ⟨56, true, (64833/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 35, 93, 4, 105, 22, 20], ⟨16, true, (204601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 36, 94, 5, 47, 22, 30], ⟨67, true, (155317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [66, 89, 38, 6, 16, 91, 13], ⟨468, true, (20359/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 84, 50, 6, 99, 92, 57], ⟨378, true, (57411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 85, 48, 94, 112, 111, 109], ⟨27, true, (116649/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (116649/1000000)⟩, ⟨378, true, (57411/500000)⟩, ⟨468, true, (20359/100000)⟩, ⟨67, true, (155317/1000000)⟩, ⟨16, true, (204601/1000000)⟩, ⟨56, true, (64833/250000)⟩, ⟨478, true, (206357/1000000)⟩, ⟨467, true, (89281/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 86, 49, 95, 17, 87, 83], ⟨579, true, (132553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 82, 85, 7, 100, 19, 98], ⟨127, true, (221057/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 83, 86, 8, 49, 39, 15], ⟨167, true, (79207/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 45, 33, 46, 42, 95, 94], ⟨367, true, (114347/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [65, 85, 3, 34, 27, 25, 107], ⟨17, true, (8123/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 86, 4, 35, 98, 64, 49], ⟨137, true, (221683/1000000)⟩⟩, ⟨.polynomial 0, [51, 10, 98], ⟨13, true, (101091/250000)⟩⟩, ⟨.polynomial 48, [52, 10, 3], ⟨37, true, (376427/1000000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (376427/1000000)⟩, ⟨13, true, (101091/250000)⟩, ⟨137, true, (221683/1000000)⟩, ⟨17, true, (8123/40000)⟩, ⟨367, true, (114347/1000000)⟩, ⟨167, true, (79207/500000)⟩, ⟨127, true, (221057/1000000)⟩, ⟨579, true, (132553/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨37, true, (376427/1000000)⟩, ⟨13, true, (101091/250000)⟩, ⟨137, true, (221683/1000000)⟩, ⟨17, true, (8123/40000)⟩, ⟨167, true, (79207/500000)⟩, ⟨127, true, (221057/1000000)⟩, ⟨579, true, (132553/1000000)⟩, ⟨27, true, (116649/1000000)⟩, ⟨378, true, (57411/500000)⟩, ⟨468, true, (20359/100000)⟩, ⟨67, true, (155317/1000000)⟩, ⟨16, true, (204601/1000000)⟩, ⟨56, true, (64833/250000)⟩, ⟨478, true, (206357/1000000)⟩, ⟨467, true, (89281/500000)⟩, ⟨236, true, (66709/500000)⟩, ⟨678, true, (77603/500000)⟩, ⟨567, true, (120747/1000000)⟩, ⟨123, true, (210127/500000)⟩, ⟨79, true, (88797/500000)⟩, ⟨568, true, (241083/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (86233/500000)⟩, ⟨168, true, (168879/1000000)⟩, ⟨178, true, (151489/1000000)⟩, ⟨157, true, (101013/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 37, 40, 43, 44, 45, 50, 51, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [22, 69, 9], ⟨48, true, (7329/15625)⟩⟩, ⟨.polynomial 50, [72, 4, 26], ⟨15, true, (12409/31250)⟩⟩, ⟨.polynomial 51, [14, 71, 22], ⟨58, true, (118683/200000)⟩⟩, ⟨.polynomial 64, [74, 22, 9], ⟨59, true, (403147/1000000)⟩⟩, ⟨.polynomial 1, [15, 73, 27], ⟨18, true, (5831/12500)⟩⟩, ⟨.polynomial 52, [15, 74, 21], ⟨78, true, (403523/1000000)⟩⟩, ⟨.polynomial 53, [71, 27, 15], ⟨248, true, (196577/500000)⟩⟩, ⟨.polynomial 54, [60, 21, 11], ⟨146, true, (53747/125000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (53747/125000)⟩, ⟨248, true, (196577/500000)⟩, ⟨78, true, (403523/1000000)⟩, ⟨18, true, (5831/12500)⟩, ⟨59, true, (403147/1000000)⟩, ⟨58, true, (118683/200000)⟩, ⟨15, true, (12409/31250)⟩, ⟨48, true, (7329/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [61, 21, 32], ⟨148, true, (225423/500000)⟩⟩, ⟨.polynomial 65, [34, 26, 13], ⟨156, true, (190087/500000)⟩⟩, ⟨.polynomial 6, [84, 79, 83, 22, 52], ⟨36, true, (106779/1000000)⟩⟩, ⟨.polynomial 10, [12, 62, 81, 71, 54], ⟨139, true, (150889/1000000)⟩⟩, ⟨.polynomial 56, [7, 62, 82, 36, 52], ⟨189, true, (137797/1000000)⟩⟩, ⟨.polynomial 57, [73, 66, 15, 70, 47], ⟨157, true, (101949/1000000)⟩⟩, ⟨.polynomial 66, [67, 10, 64, 86, 66, 85, 57], ⟨479, true, (47973/500000)⟩⟩, ⟨.polynomial 17, [64, 13, 2, 86, 65, 12, 56], ⟨178, true, (15899/100000)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (15899/100000)⟩, ⟨479, true, (47973/500000)⟩, ⟨157, true, (101949/1000000)⟩, ⟨189, true, (137797/1000000)⟩, ⟨139, true, (150889/1000000)⟩, ⟨36, true, (106779/1000000)⟩, ⟨156, true, (190087/500000)⟩, ⟨148, true, (225423/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [82, 85, 8, 91, 81, 11, 60], ⟨126, true, (100307/500000)⟩⟩, ⟨.polynomial 58, [80, 86, 9, 90, 76, 16, 56], ⟨346, true, (50233/250000)⟩⟩, ⟨.polynomial 19, [78, 87, 8, 91, 77, 15, 57], ⟨356, true, (52573/250000)⟩⟩, ⟨.polynomial 20, [42, 98, 88, 85, 14, 84, 54], ⟨16, true, (25847/125000)⟩⟩, ⟨.polynomial 21, [79, 13, 78, 86, 47, 85, 58], ⟨168, true, (34307/200000)⟩⟩, ⟨.polynomial 22, [100, 80, 86, 22, 97, 84, 58], ⟨46, true, (22031/125000)⟩⟩, ⟨.polynomial 59, [98, 49, 91, 40, 97, 81, 68], ⟨268, true, (24509/250000)⟩⟩, ⟨.polynomial 23, [95, 25, 79, 24, 94, 86, 56], ⟨47, true, (9959/62500)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (9959/62500)⟩, ⟨268, true, (24509/250000)⟩, ⟨46, true, (22031/125000)⟩, ⟨168, true, (34307/200000)⟩, ⟨16, true, (25847/125000)⟩, ⟨356, true, (52573/250000)⟩, ⟨346, true, (50233/250000)⟩, ⟨126, true, (100307/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [36, 51, 93, 84, 21, 83, 70], ⟨568, true, (24321/100000)⟩⟩, ⟨.polynomial 27, [99, 78, 96, 88, 25, 82, 70], ⟨357, true, (57469/250000)⟩⟩, ⟨.polynomial 28, [97, 17, 20, 83, 23, 79, 71], ⟨578, true, (4879/25000)⟩⟩, ⟨.polynomial 67, [25, 76, 22, 33, 24, 77, 57], ⟨79, true, (1187/6250)⟩⟩, ⟨.polynomial 60, [88, 77, 55, 34, 56, 78, 58], ⟨379, true, (22979/200000)⟩⟩, ⟨.polynomial 35, [18, 9, 88], ⟨13, true, (81311/200000)⟩⟩, ⟨.polynomial 37, [6, 33, 83], ⟨14, true, (455419/1000000)⟩⟩, ⟨.polynomial 38, [9, 100, 40], ⟨48, true, (236419/500000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (236419/500000)⟩, ⟨14, true, (455419/1000000)⟩, ⟨13, true, (81311/200000)⟩, ⟨379, true, (22979/200000)⟩, ⟨79, true, (1187/6250)⟩, ⟨578, true, (4879/25000)⟩, ⟨357, true, (57469/250000)⟩, ⟨568, true, (24321/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [103, 35, 18], ⟨15, true, (49753/125000)⟩⟩, ⟨.polynomial 40, [104, 5, 39], ⟨59, true, (415473/1000000)⟩⟩, ⟨.polynomial 41, [14, 103, 13], ⟨18, true, (471311/1000000)⟩⟩, ⟨.polynomial 61, [50, 100, 17], ⟨234, true, (8547/20000)⟩⟩, ⟨.polynomial 42, [101, 13, 45], ⟨248, true, (197313/500000)⟩⟩, ⟨.polynomial 62, [20, 14, 16], ⟨128, true, (94037/200000)⟩⟩, ⟨.polynomial 44, [12, 9, 44], ⟨359, true, (119331/250000)⟩⟩, ⟨.polynomial 45, [92, 52, 23], ⟨148, true, (458347/1000000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (458347/1000000)⟩, ⟨359, true, (119331/250000)⟩, ⟨128, true, (94037/200000)⟩, ⟨248, true, (197313/500000)⟩, ⟨234, true, (8547/20000)⟩, ⟨18, true, (471311/1000000)⟩, ⟨59, true, (415473/1000000)⟩, ⟨15, true, (49753/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [53, 25, 89], ⟨489, true, (395303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [89, 23, 19, 30, 112, 15, 97], ⟨567, true, (122591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 23, 54, 31, 112, 30, 93], ⟨169, true, (110127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 102, 23, 32, 11, 104, 3], ⟨468, true, (3213/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 103, 24, 33, 38, 52, 28], ⟨678, true, (162649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [90, 98, 48, 21, 11, 99, 96], ⟨579, true, (132827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [90, 2, 115, 24, 126, 10, 114], ⟨236, true, (67147/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [90, 33, 50, 118, 126, 114, 113], ⟨247, true, (258191/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (258191/1000000)⟩, ⟨236, true, (67147/500000)⟩, ⟨579, true, (132827/1000000)⟩, ⟨678, true, (162649/1000000)⟩, ⟨468, true, (3213/15625)⟩, ⟨169, true, (110127/1000000)⟩, ⟨567, true, (122591/1000000)⟩, ⟨489, true, (395303/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨247, true, (258191/1000000)⟩, ⟨236, true, (67147/500000)⟩, ⟨579, true, (132827/1000000)⟩, ⟨678, true, (162649/1000000)⟩, ⟨169, true, (110127/1000000)⟩, ⟨567, true, (122591/1000000)⟩, ⟨489, true, (395303/1000000)⟩, ⟨148, true, (458347/1000000)⟩, ⟨359, true, (119331/250000)⟩, ⟨128, true, (94037/200000)⟩, ⟨248, true, (197313/500000)⟩, ⟨18, true, (471311/1000000)⟩, ⟨15, true, (49753/125000)⟩, ⟨48, true, (236419/500000)⟩, ⟨14, true, (455419/1000000)⟩, ⟨13, true, (81311/200000)⟩, ⟨79, true, (1187/6250)⟩, ⟨578, true, (4879/25000)⟩, ⟨568, true, (24321/100000)⟩, ⟨47, true, (9959/62500)⟩, ⟨268, true, (24509/250000)⟩, ⟨46, true, (22031/125000)⟩, ⟨168, true, (34307/200000)⟩, ⟨356, true, (52573/250000)⟩, ⟨346, true, (50233/250000)⟩, ⟨126, true, (100307/500000)⟩, ⟨178, true, (15899/100000)⟩, ⟨479, true, (47973/500000)⟩, ⟨157, true, (101949/1000000)⟩, ⟨139, true, (150889/1000000)⟩, ⟨36, true, (106779/1000000)⟩, ⟨146, true, (53747/125000)⟩, ⟨78, true, (403523/1000000)⟩, ⟨137, true, (221683/1000000)⟩, ⟨17, true, (8123/40000)⟩, ⟨127, true, (221057/1000000)⟩, ⟨27, true, (116649/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 40, 42, 50, 51, 53, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 28, 34, 82, 21, 37, 31], ⟨467, true, (45579/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [53, 3, 17, 83, 14, 67, 7], ⟨478, true, (106021/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 26, 78, 3, 91, 87, 85], ⟨56, true, (259377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 27, 79, 4, 91, 18, 17], ⟨16, true, (13183/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 74, 29, 5, 14, 76, 11], ⟨468, true, (104921/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 69, 40, 5, 84, 77, 43], ⟨378, true, (22969/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 1, 26, 82, 42, 25, 38], ⟨67, true, (81707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 71, 40, 80, 98, 97, 95], ⟨27, true, (5869/50000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (5869/50000)⟩, ⟨67, true, (81707/500000)⟩, ⟨378, true, (22969/200000)⟩, ⟨468, true, (104921/500000)⟩, ⟨16, true, (13183/62500)⟩, ⟨56, true, (259377/1000000)⟩, ⟨478, true, (106021/500000)⟩, ⟨467, true, (45579/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 72, 41, 81, 16, 73, 70], ⟨579, true, (66889/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 69, 36, 7, 86, 18, 84], ⟨127, true, (7009/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 70, 37, 8, 41, 32, 14], ⟨167, true, (16291/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 37, 28, 39, 34, 81, 80], ⟨367, true, (23201/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [52, 72, 3, 29, 24, 23, 93], ⟨17, true, (41717/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [53, 73, 4, 30, 84, 51, 42], ⟨137, true, (112123/500000)⟩⟩, ⟨.polynomial 0, [44, 10, 84], ⟨13, true, (410707/1000000)⟩⟩, ⟨.polynomial 48, [45, 8, 3], ⟨37, true, (193099/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (193099/500000)⟩, ⟨13, true, (410707/1000000)⟩, ⟨137, true, (112123/500000)⟩, ⟨17, true, (41717/200000)⟩, ⟨367, true, (23201/200000)⟩, ⟨167, true, (16291/100000)⟩, ⟨127, true, (7009/31250)⟩, ⟨579, true, (66889/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [37, 96, 11], ⟨48, true, (47909/100000)⟩⟩, ⟨.polynomial 50, [99, 4, 45], ⟨15, true, (201767/500000)⟩⟩, ⟨.polynomial 51, [15, 98, 36], ⟨58, true, (595587/1000000)⟩⟩, ⟨.polynomial 64, [101, 35, 10], ⟨59, true, (208349/500000)⟩⟩, ⟨.polynomial 1, [16, 100, 42], ⟨18, true, (475463/1000000)⟩⟩, ⟨.polynomial 52, [14, 101, 24], ⟨78, true, (419063/1000000)⟩⟩, ⟨.polynomial 3, [23, 47, 92], ⟨123, true, (106977/250000)⟩⟩, ⟨.polynomial 53, [99, 43, 18], ⟨248, true, (200439/500000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (200439/500000)⟩, ⟨123, true, (106977/250000)⟩, ⟨78, true, (419063/1000000)⟩, ⟨18, true, (475463/1000000)⟩, ⟨59, true, (208349/500000)⟩, ⟨58, true, (595587/1000000)⟩, ⟨15, true, (201767/500000)⟩, ⟨48, true, (47909/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨248, true, (200439/500000)⟩, ⟨123, true, (106977/250000)⟩, ⟨78, true, (419063/1000000)⟩, ⟨18, true, (475463/1000000)⟩, ⟨59, true, (208349/500000)⟩, ⟨58, true, (595587/1000000)⟩, ⟨15, true, (201767/500000)⟩, ⟨48, true, (47909/100000)⟩, ⟨37, true, (193099/500000)⟩, ⟨13, true, (410707/1000000)⟩, ⟨137, true, (112123/500000)⟩, ⟨17, true, (41717/200000)⟩, ⟨167, true, (16291/100000)⟩, ⟨127, true, (7009/31250)⟩, ⟨579, true, (66889/500000)⟩, ⟨27, true, (5869/50000)⟩, ⟨378, true, (22969/200000)⟩, ⟨468, true, (104921/500000)⟩, ⟨16, true, (13183/62500)⟩, ⟨56, true, (259377/1000000)⟩, ⟨478, true, (106021/500000)⟩, ⟨467, true, (45579/250000)⟩, ⟨236, true, (67147/500000)⟩, ⟨567, true, (122591/1000000)⟩, ⟨178, true, (15899/100000)⟩, ⟨157, true, (101949/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 29, 50, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [53, 21, 12], ⟨146, true, (219113/500000)⟩⟩, ⟨.polynomial 5, [54, 21, 25], ⟨148, true, (14501/31250)⟩⟩, ⟨.polynomial 65, [27, 25, 14], ⟨156, true, (7749/20000)⟩⟩, ⟨.polynomial 6, [77, 72, 76, 22, 45], ⟨36, true, (21357/200000)⟩⟩, ⟨.polynomial 10, [13, 55, 74, 64, 47], ⟨139, true, (75891/500000)⟩⟩, ⟨.polynomial 56, [8, 55, 75, 29, 45], ⟨189, true, (141473/1000000)⟩⟩, ⟨.polynomial 57, [66, 59, 16, 63, 40], ⟨157, true, (102311/1000000)⟩⟩, ⟨.polynomial 66, [60, 11, 57, 79, 59, 78, 50], ⟨479, true, (19571/200000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (19571/200000)⟩, ⟨157, true, (102311/1000000)⟩, ⟨189, true, (141473/1000000)⟩, ⟨139, true, (75891/500000)⟩, ⟨36, true, (21357/200000)⟩, ⟨156, true, (7749/20000)⟩, ⟨148, true, (14501/31250)⟩, ⟨146, true, (219113/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [57, 14, 2, 79, 58, 13, 49], ⟨178, true, (80361/500000)⟩⟩, ⟨.polynomial 18, [75, 78, 8, 84, 74, 12, 53], ⟨126, true, (20291/100000)⟩⟩, ⟨.polynomial 58, [73, 79, 9, 83, 69, 17, 49], ⟨346, true, (101679/500000)⟩⟩, ⟨.polynomial 19, [71, 80, 8, 84, 70, 16, 50], ⟨356, true, (211607/1000000)⟩⟩, ⟨.polynomial 21, [71, 12, 70, 78, 39, 77, 50], ⟨168, true, (172623/1000000)⟩⟩, ⟨.polynomial 22, [92, 72, 78, 22, 89, 76, 50], ⟨46, true, (88571/500000)⟩⟩, ⟨.polynomial 59, [90, 41, 83, 15, 89, 73, 60], ⟨268, true, (19823/200000)⟩⟩, ⟨.polynomial 23, [87, 25, 71, 24, 86, 78, 48], ⟨47, true, (160557/1000000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (160557/1000000)⟩, ⟨268, true, (19823/200000)⟩, ⟨46, true, (88571/500000)⟩, ⟨168, true, (172623/1000000)⟩, ⟨356, true, (211607/1000000)⟩, ⟨346, true, (101679/500000)⟩, ⟨126, true, (20291/100000)⟩, ⟨178, true, (80361/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [35, 43, 85, 76, 21, 75, 62], ⟨568, true, (30441/125000)⟩⟩, ⟨.polynomial 27, [91, 70, 88, 80, 25, 74, 62], ⟨357, true, (115739/500000)⟩⟩, ⟨.polynomial 28, [89, 16, 20, 75, 23, 71, 63], ⟨578, true, (99803/500000)⟩⟩, ⟨.polynomial 67, [25, 68, 22, 33, 24, 69, 49], ⟨79, true, (24137/125000)⟩⟩, ⟨.polynomial 35, [16, 38, 79], ⟨13, true, (410713/1000000)⟩⟩, ⟨.polynomial 37, [5, 32, 74], ⟨14, true, (231071/500000)⟩⟩, ⟨.polynomial 38, [8, 91, 39], ⟨48, true, (29999/62500)⟩⟩, ⟨.polynomial 39, [94, 34, 16], ⟨15, true, (50487/125000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (50487/125000)⟩, ⟨48, true, (29999/62500)⟩, ⟨14, true, (231071/500000)⟩, ⟨13, true, (410713/1000000)⟩, ⟨79, true, (24137/125000)⟩, ⟨578, true, (99803/500000)⟩, ⟨357, true, (115739/500000)⟩, ⟨568, true, (30441/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [42, 93, 11], ⟨18, true, (476551/1000000)⟩⟩, ⟨.polynomial 61, [47, 90, 14], ⟨234, true, (107663/250000)⟩⟩, ⟨.polynomial 42, [91, 11, 43], ⟨248, true, (401957/1000000)⟩⟩, ⟨.polynomial 62, [17, 12, 14], ⟨128, true, (59331/125000)⟩⟩, ⟨.polynomial 45, [81, 48, 19], ⟨148, true, (116441/250000)⟩⟩, ⟨.polynomial 46, [49, 21, 78], ⟨489, true, (402897/1000000)⟩⟩, ⟨.polynomial 68, [11, 44, 79], ⟨589, true, (26649/62500)⟩⟩, ⟨.polynomial 63, [5], ⟨123, true, (107663/250000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (107663/250000)⟩, ⟨589, true, (26649/62500)⟩, ⟨489, true, (402897/1000000)⟩, ⟨148, true, (116441/250000)⟩, ⟨128, true, (59331/125000)⟩, ⟨248, true, (401957/1000000)⟩, ⟨234, true, (107663/250000)⟩, ⟨18, true, (476551/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 21, 18, 28, 103, 14, 88], ⟨567, true, (123089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 21, 52, 29, 103, 28, 84], ⟨169, true, (22079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 93, 52, 30, 36, 50, 25], ⟨678, true, (33027/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [79, 52, 104, 21, 115, 9, 103], ⟨236, true, (67351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [79, 29, 47, 107, 115, 103, 102], ⟨247, true, (25827/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 30, 48, 108, 23, 63, 36], ⟨467, true, (4591/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [79, 52, 18, 109, 15, 93, 8], ⟨478, true, (53777/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 28, 104, 3, 117, 113, 111], ⟨56, true, (129697/500000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (129697/500000)⟩, ⟨478, true, (53777/250000)⟩, ⟨467, true, (4591/25000)⟩, ⟨247, true, (25827/100000)⟩, ⟨236, true, (67351/500000)⟩, ⟨678, true, (33027/200000)⟩, ⟨169, true, (22079/200000)⟩, ⟨567, true, (123089/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [78, 29, 105, 4, 117, 19, 18], ⟨16, true, (21311/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [78, 100, 31, 5, 14, 102, 12], ⟨468, true, (42523/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 95, 55, 5, 110, 103, 69], ⟨378, true, (114851/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [78, 1, 28, 108, 58, 27, 45], ⟨67, true, (83187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [78, 97, 54, 106, 124, 123, 121], ⟨27, true, (58831/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [77, 36, 6, 98, 34, 104, 103], ⟨367, true, (23311/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [78, 37, 7, 99, 100, 97, 15], ⟨579, true, (5367/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [78, 96, 39, 8, 113, 19, 111], ⟨127, true, (226001/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (226001/1000000)⟩, ⟨579, true, (5367/40000)⟩, ⟨367, true, (23311/200000)⟩, ⟨27, true, (58831/500000)⟩, ⟨67, true, (83187/500000)⟩, ⟨378, true, (114851/1000000)⟩, ⟨468, true, (42523/200000)⟩, ⟨16, true, (21311/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (226001/1000000)⟩, ⟨579, true, (5367/40000)⟩, ⟨367, true, (23311/200000)⟩, ⟨27, true, (58831/500000)⟩, ⟨67, true, (83187/500000)⟩, ⟨378, true, (114851/1000000)⟩, ⟨468, true, (42523/200000)⟩, ⟨16, true, (21311/100000)⟩, ⟨56, true, (129697/500000)⟩, ⟨478, true, (53777/250000)⟩, ⟨467, true, (4591/25000)⟩, ⟨236, true, (67351/500000)⟩, ⟨678, true, (33027/200000)⟩, ⟨169, true, (22079/200000)⟩, ⟨567, true, (123089/1000000)⟩, ⟨123, true, (107663/250000)⟩, ⟨18, true, (476551/1000000)⟩, ⟨15, true, (50487/125000)⟩, ⟨79, true, (24137/125000)⟩, ⟨578, true, (99803/500000)⟩, ⟨568, true, (30441/125000)⟩, ⟨268, true, (19823/200000)⟩, ⟨46, true, (88571/500000)⟩, ⟨168, true, (172623/1000000)⟩, ⟨178, true, (80361/500000)⟩, ⟨479, true, (19571/200000)⟩, ⟨157, true, (102311/1000000)⟩, ⟨139, true, (75891/500000)⟩, ⟨36, true, (21357/200000)⟩, ⟨146, true, (219113/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 23, 24, 28, 29, 31, 33, 34, 35, 39, 40, 41, 43, 44, 47, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [35, 53, 25, 9, 29, 23, 13], ⟨167, true, (164569/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [34, 54, 2, 20, 18, 17, 75], ⟨17, true, (210633/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 55, 3, 21, 66, 33, 29], ⟨137, true, (224851/1000000)⟩⟩, ⟨.polynomial 0, [31, 10, 66], ⟨13, true, (82579/200000)⟩⟩, ⟨.polynomial 48, [32, 8, 6], ⟨37, true, (194857/500000)⟩⟩, ⟨.polynomial 49, [27, 78, 11], ⟨48, true, (482757/1000000)⟩⟩, ⟨.polynomial 50, [81, 4, 32], ⟨15, true, (50743/125000)⟩⟩, ⟨.polynomial 51, [15, 80, 27], ⟨58, true, (297961/500000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (297961/500000)⟩, ⟨15, true, (50743/125000)⟩, ⟨48, true, (482757/1000000)⟩, ⟨37, true, (194857/500000)⟩, ⟨13, true, (82579/200000)⟩, ⟨137, true, (224851/1000000)⟩, ⟨17, true, (210633/1000000)⟩, ⟨167, true, (164569/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [83, 26, 9], ⟨59, true, (420271/1000000)⟩⟩, ⟨.polynomial 1, [16, 82, 32], ⟨18, true, (478733/1000000)⟩⟩, ⟨.polynomial 52, [14, 83, 22], ⟨78, true, (424509/1000000)⟩⟩, ⟨.polynomial 53, [80, 32, 17], ⟨248, true, (40473/100000)⟩⟩, ⟨.polynomial 54, [69, 22, 11], ⟨146, true, (441209/1000000)⟩⟩, ⟨.polynomial 5, [70, 22, 37], ⟨148, true, (46883/100000)⟩⟩, ⟨.polynomial 65, [40, 28, 13], ⟨156, true, (389969/1000000)⟩⟩, ⟨.polynomial 6, [93, 88, 92, 23, 61], ⟨36, true, (106787/1000000)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (106787/1000000)⟩, ⟨156, true, (389969/1000000)⟩, ⟨148, true, (46883/100000)⟩, ⟨146, true, (441209/1000000)⟩, ⟨248, true, (40473/100000)⟩, ⟨78, true, (424509/1000000)⟩, ⟨18, true, (478733/1000000)⟩, ⟨59, true, (420271/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [12, 71, 90, 80, 63], ⟨139, true, (152091/1000000)⟩⟩, ⟨.polynomial 56, [7, 71, 91, 41, 61], ⟨189, true, (35647/250000)⟩⟩, ⟨.polynomial 57, [82, 75, 15, 79, 56], ⟨157, true, (25599/250000)⟩⟩, ⟨.polynomial 66, [76, 10, 73, 95, 75, 94, 66], ⟨479, true, (98359/1000000)⟩⟩, ⟨.polynomial 17, [73, 13, 2, 95, 74, 12, 65], ⟨178, true, (80633/500000)⟩⟩, ⟨.polynomial 18, [91, 94, 8, 100, 90, 11, 69], ⟨126, true, (203743/1000000)⟩⟩, ⟨.polynomial 58, [89, 95, 9, 99, 85, 16, 65], ⟨346, true, (2553/12500)⟩⟩, ⟨.polynomial 19, [87, 96, 8, 100, 86, 15, 66], ⟨356, true, (21201/100000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (21201/100000)⟩, ⟨346, true, (2553/12500)⟩, ⟨126, true, (203743/1000000)⟩, ⟨178, true, (80633/500000)⟩, ⟨479, true, (98359/1000000)⟩, ⟨157, true, (25599/250000)⟩, ⟨189, true, (35647/250000)⟩, ⟨139, true, (152091/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [87, 12, 86, 94, 55, 93, 66], ⟨168, true, (86583/500000)⟩⟩, ⟨.polynomial 22, [108, 88, 94, 21, 105, 92, 66], ⟨46, true, (3549/20000)⟩⟩, ⟨.polynomial 59, [106, 57, 99, 41, 105, 89, 76], ⟨268, true, (99501/1000000)⟩⟩, ⟨.polynomial 23, [103, 24, 87, 23, 102, 94, 64], ⟨47, true, (160917/1000000)⟩⟩, ⟨.polynomial 25, [36, 59, 101, 92, 20, 91, 78], ⟨568, true, (243579/1000000)⟩⟩, ⟨.polynomial 27, [107, 86, 104, 96, 24, 90, 78], ⟨357, true, (46411/200000)⟩⟩, ⟨.polynomial 28, [105, 16, 19, 91, 22, 87, 79], ⟨578, true, (201133/1000000)⟩⟩, ⟨.polynomial 67, [24, 84, 21, 32, 23, 85, 65], ⟨79, true, (38837/200000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (38837/200000)⟩, ⟨578, true, (201133/1000000)⟩, ⟨357, true, (46411/200000)⟩, ⟨568, true, (243579/1000000)⟩, ⟨47, true, (160917/1000000)⟩, ⟨268, true, (99501/1000000)⟩, ⟨46, true, (3549/20000)⟩, ⟨168, true, (86583/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (38837/200000)⟩, ⟨578, true, (201133/1000000)⟩, ⟨357, true, (46411/200000)⟩, ⟨568, true, (243579/1000000)⟩, ⟨47, true, (160917/1000000)⟩, ⟨268, true, (99501/1000000)⟩, ⟨46, true, (3549/20000)⟩, ⟨168, true, (86583/500000)⟩, ⟨356, true, (21201/100000)⟩, ⟨346, true, (2553/12500)⟩, ⟨126, true, (203743/1000000)⟩, ⟨178, true, (80633/500000)⟩, ⟨479, true, (98359/1000000)⟩, ⟨157, true, (25599/250000)⟩, ⟨139, true, (152091/1000000)⟩, ⟨36, true, (106787/1000000)⟩, ⟨146, true, (441209/1000000)⟩, ⟨78, true, (424509/1000000)⟩, ⟨137, true, (224851/1000000)⟩, ⟨17, true, (210633/1000000)⟩, ⟨127, true, (226001/1000000)⟩, ⟨579, true, (5367/40000)⟩, ⟨27, true, (58831/500000)⟩, ⟨378, true, (114851/1000000)⟩, ⟨468, true, (42523/200000)⟩, ⟨16, true, (21311/100000)⟩, ⟨56, true, (129697/500000)⟩, ⟨478, true, (53777/250000)⟩, ⟨236, true, (67351/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 29, 30, 32, 33, 35, 37, 38, 39, 40, 41, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [15, 25, 62], ⟨13, true, (412897/1000000)⟩⟩, ⟨.polynomial 37, [5, 20, 57], ⟨14, true, (9291/20000)⟩⟩, ⟨.polynomial 38, [8, 74, 26], ⟨48, true, (96613/200000)⟩⟩, ⟨.polynomial 39, [77, 22, 16], ⟨15, true, (406029/1000000)⟩⟩, ⟨.polynomial 41, [29, 76, 11], ⟨18, true, (119819/250000)⟩⟩, ⟨.polynomial 61, [33, 73, 14], ⟨234, true, (215971/500000)⟩⟩, ⟨.polynomial 42, [74, 11, 30], ⟨248, true, (101279/250000)⟩⟩, ⟨.polynomial 62, [17, 12, 14], ⟨128, true, (47641/100000)⟩⟩]
def state37 : List Endpoint := [⟨128, true, (47641/100000)⟩, ⟨248, true, (101279/250000)⟩, ⟨234, true, (215971/500000)⟩, ⟨18, true, (119819/250000)⟩, ⟨15, true, (406029/1000000)⟩, ⟨48, true, (96613/200000)⟩, ⟨14, true, (9291/20000)⟩, ⟨13, true, (412897/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [64, 35, 19], ⟨148, true, (234687/500000)⟩⟩, ⟨.polynomial 46, [36, 21, 61], ⟨489, true, (406467/1000000)⟩⟩, ⟨.polynomial 68, [11, 31, 62], ⟨589, true, (107077/250000)⟩⟩, ⟨.polynomial 63, [5], ⟨123, true, (215971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 21, 18, 27, 86, 14, 71], ⟨567, true, (123267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 21, 39, 28, 86, 27, 67], ⟨169, true, (110487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 76, 39, 29, 31, 37, 25], ⟨678, true, (33199/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [62, 39, 87, 21, 98, 9, 86], ⟨236, true, (67431/500000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (67431/500000)⟩, ⟨678, true, (33199/200000)⟩, ⟨169, true, (110487/1000000)⟩, ⟨567, true, (123267/1000000)⟩, ⟨123, true, (215971/500000)⟩, ⟨589, true, (107077/250000)⟩, ⟨489, true, (406467/1000000)⟩, ⟨148, true, (234687/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 29, 35, 90, 98, 86, 85], ⟨247, true, (258299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 30, 36, 91, 23, 46, 33], ⟨467, true, (92057/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 39, 18, 92, 15, 76, 8], ⟨478, true, (21647/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 28, 87, 3, 100, 96, 94], ⟨56, true, (1297/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 29, 88, 4, 100, 19, 18], ⟨16, true, (213999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [61, 83, 31, 5, 14, 85, 12], ⟨468, true, (3342/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 78, 42, 5, 93, 86, 52], ⟨378, true, (57427/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 1, 28, 91, 45, 27, 40], ⟨67, true, (167421/1000000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (167421/1000000)⟩, ⟨378, true, (57427/500000)⟩, ⟨468, true, (3342/15625)⟩, ⟨16, true, (213999/1000000)⟩, ⟨56, true, (1297/5000)⟩, ⟨478, true, (21647/100000)⟩, ⟨467, true, (92057/500000)⟩, ⟨247, true, (258299/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 80, 42, 89, 107, 106, 104], ⟨27, true, (117729/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [60, 36, 6, 81, 34, 87, 86], ⟨367, true, (14603/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [61, 37, 7, 82, 83, 80, 15], ⟨579, true, (134413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 79, 39, 8, 96, 19, 94], ⟨127, true, (226543/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 80, 40, 9, 44, 35, 14], ⟨167, true, (41293/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [61, 81, 2, 30, 25, 24, 102], ⟨17, true, (211593/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 82, 3, 31, 93, 60, 44], ⟨137, true, (225063/1000000)⟩⟩, ⟨.polynomial 0, [46, 10, 93], ⟨13, true, (206893/500000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (206893/500000)⟩, ⟨137, true, (225063/1000000)⟩, ⟨17, true, (211593/1000000)⟩, ⟨167, true, (41293/250000)⟩, ⟨127, true, (226543/1000000)⟩, ⟨579, true, (134413/1000000)⟩, ⟨367, true, (14603/125000)⟩, ⟨27, true, (117729/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨13, true, (206893/500000)⟩, ⟨137, true, (225063/1000000)⟩, ⟨17, true, (211593/1000000)⟩, ⟨167, true, (41293/250000)⟩, ⟨127, true, (226543/1000000)⟩, ⟨579, true, (134413/1000000)⟩, ⟨367, true, (14603/125000)⟩, ⟨27, true, (117729/1000000)⟩, ⟨67, true, (167421/1000000)⟩, ⟨378, true, (57427/500000)⟩, ⟨468, true, (3342/15625)⟩, ⟨16, true, (213999/1000000)⟩, ⟨56, true, (1297/5000)⟩, ⟨478, true, (21647/100000)⟩, ⟨467, true, (92057/500000)⟩, ⟨236, true, (67431/500000)⟩, ⟨678, true, (33199/200000)⟩, ⟨567, true, (123267/1000000)⟩, ⟨123, true, (215971/500000)⟩, ⟨79, true, (38837/200000)⟩, ⟨568, true, (243579/1000000)⟩, ⟨268, true, (99501/1000000)⟩, ⟨46, true, (3549/20000)⟩, ⟨168, true, (86583/500000)⟩, ⟨178, true, (80633/500000)⟩, ⟨157, true, (25599/250000)⟩, ⟨36, true, (106787/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 32, 35, 37, 38, 39, 43, 45, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [26, 8, 6], ⟨37, true, (48879/125000)⟩⟩, ⟨.polynomial 49, [23, 71, 11], ⟨48, true, (242169/500000)⟩⟩, ⟨.polynomial 50, [74, 4, 27], ⟨15, true, (406989/1000000)⟩⟩, ⟨.polynomial 51, [15, 73, 23], ⟨58, true, (595979/1000000)⟩⟩, ⟨.polynomial 64, [76, 23, 9], ⟨59, true, (210799/500000)⟩⟩, ⟨.polynomial 1, [16, 75, 28], ⟨18, true, (96033/200000)⟩⟩, ⟨.polynomial 52, [14, 76, 22], ⟨78, true, (26651/62500)⟩⟩, ⟨.polynomial 53, [73, 28, 17], ⟨248, true, (406389/1000000)⟩⟩]
def state41 : List Endpoint := [⟨248, true, (406389/1000000)⟩, ⟨78, true, (26651/62500)⟩, ⟨18, true, (96033/200000)⟩, ⟨59, true, (210799/500000)⟩, ⟨58, true, (595979/1000000)⟩, ⟨15, true, (406989/1000000)⟩, ⟨48, true, (242169/500000)⟩, ⟨37, true, (48879/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [62, 22, 11], ⟨146, true, (221143/500000)⟩⟩, ⟨.polynomial 5, [63, 22, 33], ⟨148, true, (29421/62500)⟩⟩, ⟨.polynomial 65, [35, 27, 13], ⟨156, true, (78167/200000)⟩⟩, ⟨.polynomial 6, [86, 81, 85, 23, 54], ⟨36, true, (26697/250000)⟩⟩, ⟨.polynomial 10, [12, 64, 83, 73, 56], ⟨139, true, (19027/125000)⟩⟩, ⟨.polynomial 56, [7, 64, 84, 37, 54], ⟨189, true, (143029/1000000)⟩⟩, ⟨.polynomial 57, [75, 68, 15, 72, 49], ⟨157, true, (51213/500000)⟩⟩, ⟨.polynomial 66, [69, 10, 66, 88, 68, 87, 59], ⟨479, true, (49273/500000)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (49273/500000)⟩, ⟨157, true, (51213/500000)⟩, ⟨189, true, (143029/1000000)⟩, ⟨139, true, (19027/125000)⟩, ⟨36, true, (26697/250000)⟩, ⟨156, true, (78167/200000)⟩, ⟨148, true, (29421/62500)⟩, ⟨146, true, (221143/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [66, 13, 2, 88, 67, 12, 58], ⟨178, true, (161483/1000000)⟩⟩, ⟨.polynomial 18, [84, 87, 8, 93, 83, 11, 62], ⟨126, true, (8163/40000)⟩⟩, ⟨.polynomial 58, [82, 88, 9, 92, 78, 16, 58], ⟨346, true, (20459/100000)⟩⟩, ⟨.polynomial 19, [80, 89, 8, 93, 79, 15, 59], ⟨356, true, (106071/500000)⟩⟩, ⟨.polynomial 21, [80, 12, 79, 87, 48, 86, 59], ⟨168, true, (867/5000)⟩⟩, ⟨.polynomial 22, [101, 81, 87, 21, 98, 85, 59], ⟨46, true, (22197/125000)⟩⟩, ⟨.polynomial 59, [99, 50, 92, 40, 98, 82, 69], ⟨268, true, (99683/1000000)⟩⟩, ⟨.polynomial 23, [96, 24, 80, 23, 95, 87, 57], ⟨47, true, (5033/31250)⟩⟩]
def state43 : List Endpoint := [⟨47, true, (5033/31250)⟩, ⟨268, true, (99683/1000000)⟩, ⟨46, true, (22197/125000)⟩, ⟨168, true, (867/5000)⟩, ⟨356, true, (106071/500000)⟩, ⟨346, true, (20459/100000)⟩, ⟨126, true, (8163/40000)⟩, ⟨178, true, (161483/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [36, 52, 94, 85, 20, 84, 71], ⟨568, true, (243589/1000000)⟩⟩, ⟨.polynomial 27, [100, 79, 97, 89, 24, 83, 71], ⟨357, true, (232271/1000000)⟩⟩, ⟨.polynomial 28, [98, 16, 19, 84, 22, 80, 72], ⟨578, true, (201689/1000000)⟩⟩, ⟨.polynomial 67, [24, 77, 21, 32, 23, 78, 58], ⟨79, true, (19469/100000)⟩⟩, ⟨.polynomial 35, [16, 39, 88], ⟨13, true, (413787/1000000)⟩⟩, ⟨.polynomial 37, [5, 31, 83], ⟨14, true, (465649/1000000)⟩⟩, ⟨.polynomial 38, [8, 100, 40], ⟨48, true, (30279/62500)⟩⟩, ⟨.polynomial 39, [103, 33, 16], ⟨15, true, (407019/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (407019/1000000)⟩, ⟨48, true, (30279/62500)⟩, ⟨14, true, (465649/1000000)⟩, ⟨13, true, (413787/1000000)⟩, ⟨79, true, (19469/100000)⟩, ⟨578, true, (201689/1000000)⟩, ⟨357, true, (232271/1000000)⟩, ⟨568, true, (243589/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [43, 102, 11], ⟨18, true, (480399/1000000)⟩⟩, ⟨.polynomial 61, [48, 99, 14], ⟨234, true, (108113/250000)⟩⟩, ⟨.polynomial 42, [100, 11, 44], ⟨248, true, (406571/1000000)⟩⟩, ⟨.polynomial 62, [17, 12, 14], ⟨128, true, (238579/500000)⟩⟩, ⟨.polynomial 45, [90, 49, 19], ⟨148, true, (470953/1000000)⟩⟩, ⟨.polynomial 46, [50, 21, 87], ⟨489, true, (25501/62500)⟩⟩, ⟨.polynomial 68, [11, 43, 88], ⟨589, true, (214551/500000)⟩⟩, ⟨.polynomial 63, [5], ⟨123, true, (108113/250000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (108113/250000)⟩, ⟨589, true, (214551/500000)⟩, ⟨489, true, (25501/62500)⟩, ⟨148, true, (470953/1000000)⟩, ⟨128, true, (238579/500000)⟩, ⟨248, true, (406571/1000000)⟩, ⟨234, true, (108113/250000)⟩, ⟨18, true, (480399/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [89, 21, 18, 28, 112, 14, 97], ⟨567, true, (24667/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 21, 53, 29, 112, 28, 93], ⟨169, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 102, 53, 30, 35, 51, 25], ⟨678, true, (166301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [88, 53, 113, 21, 124, 9, 112], ⟨236, true, (5397/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [88, 29, 46, 116, 124, 112, 111], ⟨247, true, (258313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [89, 30, 47, 117, 23, 72, 36], ⟨467, true, (184287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [88, 51, 18, 118, 15, 102, 8], ⟨478, true, (108557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [86, 28, 113, 3, 126, 122, 120], ⟨56, true, (259403/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (259403/1000000)⟩, ⟨478, true, (108557/500000)⟩, ⟨467, true, (184287/1000000)⟩, ⟨247, true, (258313/1000000)⟩, ⟨236, true, (5397/40000)⟩, ⟨678, true, (166301/1000000)⟩, ⟨169, true, (4421/40000)⟩, ⟨567, true, (24667/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨56, true, (259403/1000000)⟩, ⟨478, true, (108557/500000)⟩, ⟨467, true, (184287/1000000)⟩, ⟨247, true, (258313/1000000)⟩, ⟨236, true, (5397/40000)⟩, ⟨678, true, (166301/1000000)⟩, ⟨169, true, (4421/40000)⟩, ⟨567, true, (24667/200000)⟩, ⟨123, true, (108113/250000)⟩, ⟨589, true, (214551/500000)⟩, ⟨148, true, (470953/1000000)⟩, ⟨128, true, (238579/500000)⟩, ⟨248, true, (406571/1000000)⟩, ⟨18, true, (480399/1000000)⟩, ⟨15, true, (407019/1000000)⟩, ⟨14, true, (465649/1000000)⟩, ⟨13, true, (413787/1000000)⟩, ⟨79, true, (19469/100000)⟩, ⟨578, true, (201689/1000000)⟩, ⟨568, true, (243589/1000000)⟩, ⟨47, true, (5033/31250)⟩, ⟨268, true, (99683/1000000)⟩, ⟨46, true, (22197/125000)⟩, ⟨168, true, (867/5000)⟩, ⟨346, true, (20459/100000)⟩, ⟨126, true, (8163/40000)⟩, ⟨178, true, (161483/1000000)⟩, ⟨479, true, (49273/500000)⟩, ⟨157, true, (51213/500000)⟩, ⟨139, true, (19027/125000)⟩, ⟨36, true, (26697/250000)⟩, ⟨146, true, (221143/500000)⟩, ⟨78, true, (26651/62500)⟩, ⟨137, true, (225063/1000000)⟩, ⟨127, true, (226543/1000000)⟩, ⟨27, true, (117729/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 39, 41, 49, 52, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 24, 74, 4, 86, 16, 15], ⟨16, true, (42877/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 69, 26, 5, 13, 71, 11], ⟨468, true, (53613/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 64, 36, 5, 79, 72, 39], ⟨378, true, (22971/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [48, 1, 24, 77, 38, 23, 35], ⟨67, true, (16777/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 66, 37, 75, 93, 92, 90], ⟨27, true, (14719/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [47, 31, 6, 67, 29, 73, 72], ⟨367, true, (116931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [48, 32, 7, 68, 69, 66, 15], ⟨579, true, (134511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [48, 65, 34, 8, 82, 18, 80], ⟨127, true, (113379/500000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (113379/500000)⟩, ⟨579, true, (134511/1000000)⟩, ⟨367, true, (116931/1000000)⟩, ⟨27, true, (14719/125000)⟩, ⟨67, true, (16777/100000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (53613/250000)⟩, ⟨16, true, (42877/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [49, 66, 35, 9, 39, 31, 14], ⟨167, true, (165399/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [48, 67, 2, 27, 23, 22, 88], ⟨17, true, (53001/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 68, 3, 28, 79, 47, 39], ⟨137, true, (56287/250000)⟩⟩, ⟨.polynomial 0, [41, 10, 79], ⟨13, true, (414173/1000000)⟩⟩, ⟨.polynomial 48, [42, 8, 6], ⟨37, true, (391489/1000000)⟩⟩, ⟨.polynomial 49, [35, 91, 11], ⟨48, true, (121257/250000)⟩⟩, ⟨.polynomial 50, [94, 4, 42], ⟨15, true, (40743/100000)⟩⟩, ⟨.polynomial 51, [15, 93, 34], ⟨58, true, (74499/125000)⟩⟩]
def state48 : List Endpoint := [⟨58, true, (74499/125000)⟩, ⟨15, true, (40743/100000)⟩, ⟨48, true, (121257/250000)⟩, ⟨37, true, (391489/1000000)⟩, ⟨13, true, (414173/1000000)⟩, ⟨137, true, (56287/250000)⟩, ⟨17, true, (53001/250000)⟩, ⟨167, true, (165399/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [96, 33, 9], ⟨59, true, (422201/1000000)⟩⟩, ⟨.polynomial 1, [16, 95, 40], ⟨18, true, (96157/200000)⟩⟩, ⟨.polynomial 52, [14, 96, 23], ⟨78, true, (427071/1000000)⟩⟩, ⟨.polynomial 53, [93, 40, 17], ⟨248, true, (81427/200000)⟩⟩, ⟨.polynomial 54, [82, 22, 11], ⟨146, true, (221343/500000)⟩⟩, ⟨.polynomial 5, [83, 22, 47], ⟨148, true, (471597/1000000)⟩⟩, ⟨.polynomial 65, [50, 29, 13], ⟨156, true, (9779/25000)⟩⟩, ⟨.polynomial 10, [11, 83, 102, 92, 75], ⟨139, true, (152271/1000000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (152271/1000000)⟩, ⟨156, true, (9779/25000)⟩, ⟨148, true, (471597/1000000)⟩, ⟨146, true, (221343/500000)⟩, ⟨248, true, (81427/200000)⟩, ⟨78, true, (427071/1000000)⟩, ⟨18, true, (96157/200000)⟩, ⟨59, true, (422201/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨139, true, (152271/1000000)⟩, ⟨156, true, (9779/25000)⟩, ⟨148, true, (471597/1000000)⟩, ⟨146, true, (221343/500000)⟩, ⟨248, true, (81427/200000)⟩, ⟨78, true, (427071/1000000)⟩, ⟨18, true, (96157/200000)⟩, ⟨59, true, (422201/1000000)⟩, ⟨58, true, (74499/125000)⟩, ⟨15, true, (40743/100000)⟩, ⟨48, true, (121257/250000)⟩, ⟨37, true, (391489/1000000)⟩, ⟨13, true, (414173/1000000)⟩, ⟨137, true, (56287/250000)⟩, ⟨17, true, (53001/250000)⟩, ⟨127, true, (113379/500000)⟩, ⟨579, true, (134511/1000000)⟩, ⟨27, true, (14719/125000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (53613/250000)⟩, ⟨16, true, (42877/200000)⟩, ⟨56, true, (259403/1000000)⟩, ⟨478, true, (108557/500000)⟩, ⟨236, true, (5397/40000)⟩, ⟨123, true, (108113/250000)⟩, ⟨178, true, (161483/1000000)⟩, ⟨36, true, (26697/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 25, 28, 32, 50, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [6, 50, 69, 25, 41], ⟨189, true, (8951/62500)⟩⟩, ⟨.polynomial 57, [61, 54, 14, 58, 36], ⟨157, true, (51219/500000)⟩⟩, ⟨.polynomial 66, [55, 9, 52, 73, 54, 72, 45], ⟨479, true, (98631/1000000)⟩⟩, ⟨.polynomial 17, [52, 12, 2, 73, 53, 11, 45], ⟨178, true, (80787/500000)⟩⟩, ⟨.polynomial 18, [69, 72, 7, 78, 68, 10, 48], ⟨126, true, (204209/1000000)⟩⟩, ⟨.polynomial 58, [68, 73, 8, 77, 64, 15, 45], ⟨346, true, (204733/1000000)⟩⟩, ⟨.polynomial 19, [66, 74, 7, 78, 65, 14, 46], ⟨356, true, (21219/100000)⟩⟩, ⟨.polynomial 21, [66, 11, 65, 72, 35, 71, 46], ⟨168, true, (34701/200000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (34701/200000)⟩, ⟨356, true, (21219/100000)⟩, ⟨346, true, (204733/1000000)⟩, ⟨126, true, (204209/1000000)⟩, ⟨178, true, (80787/500000)⟩, ⟨479, true, (98631/1000000)⟩, ⟨157, true, (51219/500000)⟩, ⟨189, true, (8951/62500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 22, [86, 67, 72, 20, 83, 71, 46], ⟨46, true, (17763/100000)⟩⟩, ⟨.polynomial 59, [84, 37, 77, 33, 83, 68, 55], ⟨268, true, (19951/200000)⟩⟩, ⟨.polynomial 23, [81, 23, 66, 22, 80, 73, 44], ⟨47, true, (32223/200000)⟩⟩, ⟨.polynomial 25, [32, 39, 79, 71, 19, 70, 57], ⟨568, true, (243591/1000000)⟩⟩, ⟨.polynomial 27, [85, 65, 82, 75, 23, 69, 57], ⟨357, true, (116173/500000)⟩⟩, ⟨.polynomial 28, [83, 15, 18, 70, 21, 66, 58], ⟨578, true, (12619/62500)⟩⟩, ⟨.polynomial 67, [23, 63, 20, 30, 22, 64, 45], ⟨79, true, (194903/1000000)⟩⟩, ⟨.polynomial 37, [4, 29, 68], ⟨14, true, (466119/1000000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (466119/1000000)⟩, ⟨79, true, (194903/1000000)⟩, ⟨578, true, (12619/62500)⟩, ⟨357, true, (116173/500000)⟩, ⟨568, true, (243591/1000000)⟩, ⟨47, true, (32223/200000)⟩, ⟨268, true, (19951/200000)⟩, ⟨46, true, (17763/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [7, 84, 35], ⟨48, true, (242541/500000)⟩⟩, ⟨.polynomial 39, [87, 31, 15], ⟨15, true, (203721/500000)⟩⟩, ⟨.polynomial 41, [38, 86, 10], ⟨18, true, (48089/100000)⟩⟩, ⟨.polynomial 61, [42, 83, 13], ⟨234, true, (216329/500000)⟩⟩, ⟨.polynomial 42, [84, 10, 39], ⟨248, true, (407207/1000000)⟩⟩, ⟨.polynomial 45, [74, 43, 17], ⟨148, true, (58961/125000)⟩⟩, ⟨.polynomial 46, [44, 19, 71], ⟨489, true, (81749/200000)⟩⟩, ⟨.polynomial 68, [9, 39, 72], ⟨589, true, (85883/200000)⟩⟩]
def state52 : List Endpoint := [⟨589, true, (85883/200000)⟩, ⟨489, true, (81749/200000)⟩, ⟨148, true, (58961/125000)⟩, ⟨248, true, (407207/1000000)⟩, ⟨234, true, (216329/500000)⟩, ⟨18, true, (48089/100000)⟩, ⟨15, true, (203721/500000)⟩, ⟨48, true, (242541/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [4], ⟨123, true, (216329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 19, 16, 51, 95, 12, 81], ⟨567, true, (123361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 19, 47, 52, 95, 26, 77], ⟨169, true, (110541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 86, 47, 53, 32, 45, 23], ⟨678, true, (166409/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [72, 47, 96, 19, 107, 8, 95], ⟨236, true, (2699/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 27, 43, 99, 107, 95, 94], ⟨247, true, (258319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 28, 44, 100, 21, 57, 33], ⟨467, true, (5761/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [73, 47, 16, 101, 14, 86, 8], ⟨478, true, (217401/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (217401/1000000)⟩, ⟨467, true, (5761/31250)⟩, ⟨247, true, (258319/1000000)⟩, ⟨236, true, (2699/20000)⟩, ⟨678, true, (166409/1000000)⟩, ⟨169, true, (110541/1000000)⟩, ⟨567, true, (123361/1000000)⟩, ⟨123, true, (216329/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 26, 96, 3, 109, 105, 103], ⟨56, true, (64851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 27, 97, 4, 109, 45, 17], ⟨16, true, (214549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [72, 93, 29, 5, 13, 95, 12], ⟨468, true, (107353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 88, 50, 5, 102, 96, 63], ⟨378, true, (14357/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 1, 26, 100, 53, 25, 41], ⟨67, true, (41973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [72, 90, 50, 99, 116, 115, 113], ⟨27, true, (117761/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [71, 34, 6, 91, 92, 89, 14], ⟨579, true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [71, 88, 36, 7, 42, 31, 12], ⟨167, true, (165489/1000000)⟩⟩]
def state54 : List Endpoint := [⟨167, true, (165489/1000000)⟩, ⟨579, true, (134549/1000000)⟩, ⟨27, true, (117761/1000000)⟩, ⟨67, true, (41973/250000)⟩, ⟨378, true, (14357/125000)⟩, ⟨468, true, (107353/500000)⟩, ⟨16, true, (214549/1000000)⟩, ⟨56, true, (64851/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨167, true, (165489/1000000)⟩, ⟨579, true, (134549/1000000)⟩, ⟨27, true, (117761/1000000)⟩, ⟨67, true, (41973/250000)⟩, ⟨378, true, (14357/125000)⟩, ⟨468, true, (107353/500000)⟩, ⟨16, true, (214549/1000000)⟩, ⟨56, true, (64851/250000)⟩, ⟨478, true, (217401/1000000)⟩, ⟨467, true, (5761/31250)⟩, ⟨236, true, (2699/20000)⟩, ⟨678, true, (166409/1000000)⟩, ⟨567, true, (123361/1000000)⟩, ⟨123, true, (216329/500000)⟩, ⟨18, true, (48089/100000)⟩, ⟨15, true, (203721/500000)⟩, ⟨79, true, (194903/1000000)⟩, ⟨578, true, (12619/62500)⟩, ⟨568, true, (243591/1000000)⟩, ⟨268, true, (19951/200000)⟩, ⟨46, true, (17763/100000)⟩, ⟨168, true, (34701/200000)⟩, ⟨178, true, (80787/500000)⟩, ⟨157, true, (51219/500000)⟩, ⟨139, true, (152271/1000000)⟩, ⟨36, true, (26697/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 21, 22, 25, 26, 28, 30, 31, 32, 36, 38, 40, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [29, 46, 1, 17, 15, 14, 65], ⟨17, true, (10609/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 47, 2, 18, 58, 28, 25], ⟨137, true, (112593/500000)⟩⟩, ⟨.polynomial 0, [27, 8, 58], ⟨13, true, (414337/1000000)⟩⟩, ⟨.polynomial 49, [23, 67, 8], ⟨48, true, (60667/125000)⟩⟩, ⟨.polynomial 50, [70, 3, 27], ⟨15, true, (203809/500000)⟩⟩, ⟨.polynomial 51, [12, 69, 23], ⟨58, true, (119199/200000)⟩⟩, ⟨.polynomial 64, [72, 22, 7], ⟨59, true, (105613/250000)⟩⟩, ⟨.polynomial 1, [13, 71, 28], ⟨18, true, (240527/500000)⟩⟩]
def state55 : List Endpoint := [⟨18, true, (240527/500000)⟩, ⟨59, true, (105613/250000)⟩, ⟨58, true, (119199/200000)⟩, ⟨15, true, (203809/500000)⟩, ⟨48, true, (60667/125000)⟩, ⟨13, true, (414337/1000000)⟩, ⟨137, true, (112593/500000)⟩, ⟨17, true, (10609/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 52, [11, 72, 19], ⟨78, true, (427301/1000000)⟩⟩, ⟨.polynomial 53, [70, 28, 14], ⟨248, true, (407461/1000000)⟩⟩, ⟨.polynomial 54, [60, 19, 10], ⟨146, true, (442841/1000000)⟩⟩, ⟨.polynomial 5, [61, 19, 33], ⟨148, true, (18879/40000)⟩⟩, ⟨.polynomial 65, [35, 24, 12], ⟨156, true, (48911/125000)⟩⟩, ⟨.polynomial 10, [10, 61, 78, 70, 54], ⟨139, true, (76147/500000)⟩⟩, ⟨.polynomial 56, [6, 61, 79, 36, 53], ⟨189, true, (2239/15625)⟩⟩, ⟨.polynomial 57, [72, 65, 13, 69, 49], ⟨157, true, (102443/1000000)⟩⟩]
def state56 : List Endpoint := [⟨157, true, (102443/1000000)⟩, ⟨189, true, (2239/15625)⟩, ⟨139, true, (76147/500000)⟩, ⟨156, true, (48911/125000)⟩, ⟨148, true, (18879/40000)⟩, ⟨146, true, (442841/1000000)⟩, ⟨248, true, (407461/1000000)⟩, ⟨78, true, (427301/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [66, 9, 63, 83, 65, 82, 57], ⟨479, true, (49333/500000)⟩⟩, ⟨.polynomial 17, [63, 12, 2, 83, 64, 11, 57], ⟨178, true, (40403/250000)⟩⟩, ⟨.polynomial 18, [80, 82, 7, 88, 79, 10, 60], ⟨126, true, (25533/125000)⟩⟩, ⟨.polynomial 58, [79, 83, 8, 87, 75, 15, 57], ⟨346, true, (204793/1000000)⟩⟩, ⟨.polynomial 19, [77, 84, 7, 88, 76, 14, 58], ⟨356, true, (212209/1000000)⟩⟩, ⟨.polynomial 21, [77, 11, 76, 83, 48, 82, 58], ⟨168, true, (173551/1000000)⟩⟩, ⟨.polynomial 22, [95, 78, 83, 19, 93, 82, 58], ⟨46, true, (177653/1000000)⟩⟩, ⟨.polynomial 59, [94, 50, 87, 36, 93, 79, 67], ⟨268, true, (12473/125000)⟩⟩]
def state57 : List Endpoint := [⟨268, true, (12473/125000)⟩, ⟨46, true, (177653/1000000)⟩, ⟨168, true, (173551/1000000)⟩, ⟨356, true, (212209/1000000)⟩, ⟨346, true, (204793/1000000)⟩, ⟨126, true, (25533/125000)⟩, ⟨178, true, (40403/250000)⟩, ⟨479, true, (49333/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 23, [91, 22, 77, 21, 90, 84, 57], ⟨47, true, (8057/50000)⟩⟩, ⟨.polynomial 25, [32, 52, 89, 82, 19, 81, 69], ⟨568, true, (30449/125000)⟩⟩, ⟨.polynomial 28, [92, 14, 17, 80, 20, 76, 69], ⟨578, true, (201989/1000000)⟩⟩, ⟨.polynomial 67, [22, 73, 19, 28, 21, 74, 57], ⟨79, true, (12187/62500)⟩⟩, ⟨.polynomial 37, [3, 27, 78], ⟨14, true, (5829/12500)⟩⟩, ⟨.polynomial 38, [6, 93, 34], ⟨48, true, (485359/1000000)⟩⟩, ⟨.polynomial 39, [96, 29, 14], ⟨15, true, (407623/1000000)⟩⟩, ⟨.polynomial 69, [38, 95, 5], ⟨58, true, (148999/250000)⟩⟩]
def state58 : List Endpoint := [⟨58, true, (148999/250000)⟩, ⟨15, true, (407623/1000000)⟩, ⟨48, true, (485359/1000000)⟩, ⟨14, true, (5829/12500)⟩, ⟨79, true, (12187/62500)⟩, ⟨578, true, (201989/1000000)⟩, ⟨568, true, (30449/125000)⟩, ⟨47, true, (8057/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [38, 96, 10], ⟨18, true, (4811/10000)⟩⟩, ⟨.polynomial 61, [43, 94, 13], ⟨234, true, (432743/1000000)⟩⟩, ⟨.polynomial 42, [95, 10, 39], ⟨248, true, (40749/100000)⟩⟩, ⟨.polynomial 45, [85, 43, 17], ⟨148, true, (472013/1000000)⟩⟩, ⟨.polynomial 46, [44, 19, 82], ⟨489, true, (409067/1000000)⟩⟩, ⟨.polynomial 68, [10, 38, 83], ⟨589, true, (214769/500000)⟩⟩, ⟨.polynomial 63, [4], ⟨123, true, (432743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 18, 46, 64, 104, 25, 87], ⟨169, true, (27637/250000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (27637/250000)⟩, ⟨123, true, (432743/1000000)⟩, ⟨589, true, (214769/500000)⟩, ⟨489, true, (409067/1000000)⟩, ⟨148, true, (472013/1000000)⟩, ⟨248, true, (40749/100000)⟩, ⟨234, true, (432743/1000000)⟩, ⟨18, true, (4811/10000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨169, true, (27637/250000)⟩, ⟨123, true, (432743/1000000)⟩, ⟨589, true, (214769/500000)⟩, ⟨489, true, (409067/1000000)⟩, ⟨148, true, (472013/1000000)⟩, ⟨248, true, (40749/100000)⟩, ⟨234, true, (432743/1000000)⟩, ⟨18, true, (4811/10000)⟩, ⟨58, true, (148999/250000)⟩, ⟨15, true, (407623/1000000)⟩, ⟨48, true, (485359/1000000)⟩, ⟨14, true, (5829/12500)⟩, ⟨79, true, (12187/62500)⟩, ⟨578, true, (201989/1000000)⟩, ⟨47, true, (8057/50000)⟩, ⟨268, true, (12473/125000)⟩, ⟨46, true, (177653/1000000)⟩, ⟨168, true, (173551/1000000)⟩, ⟨346, true, (204793/1000000)⟩, ⟨126, true, (25533/125000)⟩, ⟨178, true, (40403/250000)⟩, ⟨479, true, (49333/500000)⟩, ⟨157, true, (102443/1000000)⟩, ⟨139, true, (76147/500000)⟩, ⟨146, true, (442841/1000000)⟩, ⟨78, true, (427301/1000000)⟩, ⟨13, true, (414337/1000000)⟩, ⟨137, true, (112593/500000)⟩, ⟨17, true, (10609/50000)⟩, ⟨579, true, (134549/1000000)⟩, ⟨27, true, (117761/1000000)⟩, ⟨378, true, (14357/125000)⟩, ⟨468, true, (107353/500000)⟩, ⟨16, true, (214549/1000000)⟩, ⟨36, true, (26697/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131492161127/500000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 29, 31, 37, 38, 39, 41, 42, 44, 45, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 64, 33, 34, 25, 31, 20], ⟨678, true, (10403/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 33, 73, 17, 83, 7, 72], ⟨236, true, (1687/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 24, 30, 76, 18, 37, 26], ⟨467, true, (92189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [52, 32, 15, 77, 13, 63, 6], ⟨478, true, (8701/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 22, 73, 2, 84, 30, 15], ⟨16, true, (214619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 69, 24, 3, 10, 71, 9], ⟨468, true, (107409/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 0, 21, 75, 36, 20, 31], ⟨67, true, (167937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 65, 34, 74, 89, 88, 87], ⟨27, true, (58883/500000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (58883/500000)⟩, ⟨67, true, (167937/1000000)⟩, ⟨468, true, (107409/500000)⟩, ⟨16, true, (214619/1000000)⟩, ⟨478, true, (8701/40000)⟩, ⟨467, true, (92189/500000)⟩, ⟨236, true, (1687/12500)⟩, ⟨678, true, (10403/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [49, 28, 4, 66, 67, 64, 10], ⟨579, true, (26913/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [49, 63, 30, 5, 33, 26, 9], ⟨167, true, (6621/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [48, 64, 1, 23, 19, 17, 83], ⟨17, true, (42451/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 65, 2, 24, 76, 47, 34], ⟨137, true, (225201/1000000)⟩⟩, ⟨.polynomial 0, [46, 7, 76], ⟨13, true, (414407/1000000)⟩⟩, ⟨.polynomial 49, [29, 85, 7], ⟨48, true, (485471/1000000)⟩⟩, ⟨.polynomial 50, [88, 3, 36], ⟨15, true, (203849/500000)⟩⟩, ⟨.polynomial 64, [89, 27, 6], ⟨59, true, (422557/1000000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (422557/1000000)⟩, ⟨15, true, (203849/500000)⟩, ⟨48, true, (485471/1000000)⟩, ⟨13, true, (414407/1000000)⟩, ⟨137, true, (225201/1000000)⟩, ⟨17, true, (42451/200000)⟩, ⟨167, true, (6621/40000)⟩, ⟨579, true, (26913/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨59, true, (422557/1000000)⟩, ⟨15, true, (203849/500000)⟩, ⟨48, true, (485471/1000000)⟩, ⟨13, true, (414407/1000000)⟩, ⟨137, true, (225201/1000000)⟩, ⟨17, true, (42451/200000)⟩, ⟨167, true, (6621/40000)⟩, ⟨579, true, (26913/200000)⟩, ⟨27, true, (58883/500000)⟩, ⟨67, true, (167937/1000000)⟩, ⟨468, true, (107409/500000)⟩, ⟨16, true, (214619/1000000)⟩, ⟨478, true, (8701/40000)⟩, ⟨467, true, (92189/500000)⟩, ⟨236, true, (1687/12500)⟩, ⟨678, true, (10403/62500)⟩, ⟨123, true, (432743/1000000)⟩, ⟨58, true, (148999/250000)⟩, ⟨268, true, (12473/125000)⟩, ⟨168, true, (173551/1000000)⟩, ⟨178, true, (40403/250000)⟩, ⟨36, true, (26697/250000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 24, 31, 33, 36, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [11, 56, 19], ⟨18, true, (48117/100000)⟩⟩, ⟨.polynomial 52, [10, 57, 16], ⟨78, true, (85477/200000)⟩⟩, ⟨.polynomial 53, [55, 20, 12], ⟨248, true, (203801/500000)⟩⟩, ⟨.polynomial 54, [46, 16, 9], ⟨146, true, (442903/1000000)⟩⟩, ⟨.polynomial 5, [47, 16, 24], ⟨148, true, (472137/1000000)⟩⟩, ⟨.polynomial 56, [4, 45, 62, 25, 38], ⟨189, true, (14333/100000)⟩⟩, ⟨.polynomial 57, [56, 49, 10, 53, 34], ⟨157, true, (20489/200000)⟩⟩, ⟨.polynomial 66, [50, 7, 47, 66, 49, 65, 42], ⟨479, true, (98681/1000000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (98681/1000000)⟩, ⟨157, true, (20489/200000)⟩, ⟨189, true, (14333/100000)⟩, ⟨148, true, (472137/1000000)⟩, ⟨146, true, (442903/1000000)⟩, ⟨248, true, (203801/500000)⟩, ⟨78, true, (85477/200000)⟩, ⟨18, true, (48117/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 17, [47, 9, 2, 66, 48, 25, 42], ⟨178, true, (40407/250000)⟩⟩, ⟨.polynomial 18, [63, 65, 5, 71, 62, 8, 45], ⟨126, true, (3192/15625)⟩⟩, ⟨.polynomial 58, [62, 66, 6, 70, 59, 12, 42], ⟨346, true, (204819/1000000)⟩⟩, ⟨.polynomial 21, [60, 8, 59, 65, 33, 64, 42], ⟨168, true, (173571/1000000)⟩⟩, ⟨.polynomial 22, [77, 61, 65, 15, 75, 64, 42], ⟨46, true, (177663/1000000)⟩⟩, ⟨.polynomial 59, [76, 35, 69, 29, 75, 62, 51], ⟨268, true, (24949/250000)⟩⟩, ⟨.polynomial 23, [73, 18, 60, 17, 72, 66, 41], ⟨47, true, (161151/1000000)⟩⟩, ⟨.polynomial 28, [73, 10, 13, 62, 32, 58, 52], ⟨578, true, (202023/1000000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (202023/1000000)⟩, ⟨47, true, (161151/1000000)⟩, ⟨268, true, (24949/250000)⟩, ⟨46, true, (177663/1000000)⟩, ⟨168, true, (173571/1000000)⟩, ⟨346, true, (204819/1000000)⟩, ⟨126, true, (3192/15625)⟩, ⟨178, true, (40407/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [17, 55, 15, 23, 33, 56, 41], ⟨79, true, (19503/100000)⟩⟩, ⟨.polynomial 37, [2, 22, 60], ⟨14, true, (233203/500000)⟩⟩, ⟨.polynomial 38, [5, 74, 28], ⟨48, true, (485481/1000000)⟩⟩, ⟨.polynomial 39, [77, 24, 12], ⟨15, true, (4077/10000)⟩⟩, ⟨.polynomial 41, [31, 76, 8], ⟨18, true, (48119/100000)⟩⟩, ⟨.polynomial 61, [35, 74, 10], ⟨234, true, (432779/1000000)⟩⟩, ⟨.polynomial 42, [75, 8, 32], ⟨248, true, (203807/500000)⟩⟩, ⟨.polynomial 62, [13, 9, 11], ⟨128, true, (95531/200000)⟩⟩]
def state64 : List Endpoint := [⟨128, true, (95531/200000)⟩, ⟨248, true, (203807/500000)⟩, ⟨234, true, (432779/1000000)⟩, ⟨18, true, (48119/100000)⟩, ⟨15, true, (4077/10000)⟩, ⟨48, true, (485481/1000000)⟩, ⟨14, true, (233203/500000)⟩, ⟨79, true, (19503/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [67, 36, 15], ⟨148, true, (472153/1000000)⟩⟩, ⟨.polynomial 46, [37, 17, 64], ⟨489, true, (204603/500000)⟩⟩, ⟨.polynomial 68, [10, 33, 65], ⟨589, true, (107397/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [63, 37, 83, 14, 93, 5, 82], ⟨236, true, (26993/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 35, 11, 86, 9, 73, 2], ⟨478, true, (217579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 18, 82, 1, 93, 32, 11], ⟨16, true, (214649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 79, 20, 2, 7, 81, 5], ⟨468, true, (214867/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [60, 0, 17, 84, 39, 16, 29], ⟨67, true, (33591/200000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (33591/200000)⟩, ⟨468, true, (214867/1000000)⟩, ⟨16, true, (214649/1000000)⟩, ⟨478, true, (217579/1000000)⟩, ⟨236, true, (26993/200000)⟩, ⟨589, true, (107397/250000)⟩, ⟨489, true, (204603/500000)⟩, ⟨148, true, (472153/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨67, true, (33591/200000)⟩, ⟨468, true, (214867/1000000)⟩, ⟨16, true, (214649/1000000)⟩, ⟨478, true, (217579/1000000)⟩, ⟨589, true, (107397/250000)⟩, ⟨128, true, (95531/200000)⟩, ⟨18, true, (48119/100000)⟩, ⟨15, true, (4077/10000)⟩, ⟨79, true, (19503/100000)⟩, ⟨578, true, (202023/1000000)⟩, ⟨268, true, (24949/250000)⟩, ⟨168, true, (173571/1000000)⟩, ⟨346, true, (204819/1000000)⟩, ⟨178, true, (40407/250000)⟩, ⟨157, true, (20489/200000)⟩, ⟨58, true, (148999/250000)⟩, ⟨36, true, (26697/250000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 5, 8, 11, 12, 15, 16, 18, 20, 21, 23, 25, 49, 53, 54, 55, 56, 57, 58, 63, 64, 67, 69, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 93] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [21, 13, 3, 30, 12, 34, 33], ⟨367, true, (117001/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [22, 14, 4, 31, 32, 29, 5], ⟨579, true, (134571/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [21, 28, 0, 11, 9, 8, 42], ⟨17, true, (212287/1000000)⟩⟩, ⟨.polynomial 48, [19, 3, 2], ⟨37, true, (6121/15625)⟩⟩, ⟨.polynomial 50, [45, 1, 18], ⟨15, true, (101933/250000)⟩⟩, ⟨.polynomial 64, [46, 13, 3], ⟨59, true, (422601/1000000)⟩⟩, ⟨.polynomial 1, [8, 45, 17], ⟨18, true, (24061/50000)⟩⟩, ⟨.polynomial 53, [44, 17, 8], ⟨248, true, (407663/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (407663/1000000)⟩, ⟨18, true, (24061/50000)⟩, ⟨59, true, (422601/1000000)⟩, ⟨15, true, (101933/250000)⟩, ⟨37, true, (6121/15625)⟩, ⟨17, true, (212287/1000000)⟩, ⟨579, true, (134571/1000000)⟩, ⟨367, true, (117001/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [38, 2, 35, 50, 37, 49, 32], ⟨479, true, (98687/1000000)⟩⟩, ⟨.polynomial 21, [43, 1, 42, 47, 26, 46, 31], ⟨168, true, (173579/1000000)⟩⟩, ⟨.polynomial 27, [53, 40, 51, 46, 6, 42, 35], ⟨357, true, (58097/250000)⟩⟩, ⟨.polynomial 67, [6, 37, 4, 9, 26, 38, 31], ⟨79, true, (97523/500000)⟩⟩, ⟨.polynomial 70, [50, 38, 17, 3, 4, 39, 33], ⟨279, true, (194097/1000000)⟩⟩, ⟨.polynomial 60, [48, 39, 30, 11, 31, 40, 33], ⟨379, true, (7207/62500)⟩⟩, ⟨.polynomial 40, [55, 2, 12], ⟨59, true, (422617/1000000)⟩⟩, ⟨.polynomial 44, [4, 1, 13], ⟨359, true, (482271/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (482271/1000000)⟩, ⟨59, true, (422617/1000000)⟩, ⟨379, true, (7207/62500)⟩, ⟨279, true, (194097/1000000)⟩, ⟨79, true, (97523/500000)⟩, ⟨357, true, (58097/250000)⟩, ⟨168, true, (173579/1000000)⟩, ⟨479, true, (98687/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨359, true, (482271/1000000)⟩, ⟨59, true, (422617/1000000)⟩, ⟨279, true, (194097/1000000)⟩, ⟨79, true, (97523/500000)⟩, ⟨168, true, (173579/1000000)⟩, ⟨16, true, (214649/1000000)⟩, ⟨18, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 3, 4, 6, 18, 39, 42, 43, 55, 57] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [6, 4, 9, 5, 3, 8, 7], ⟨679, true, (116523/1000000)⟩⟩]
def state68 : List Endpoint := [⟨679, true, (116523/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-422617/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-482271/1000000),[])]
def factor2 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-194097/1000000),[])]
def factor3 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-116523/1000000),[])]
def factor4 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (422617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((422617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (482271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((482271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (194097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((194097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (116523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((116523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(194763/500000)), ((101431/125000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(394327/1000000)⟩, ⟨1,12,false,(24639/62500)⟩, ⟨2,8,true,(158801/500000)⟩, ⟨3,8,true,(334519/1000000)⟩, ⟨3,12,false,(194763/500000)⟩, ⟨4,9,true,(564129/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmpm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmpmm
