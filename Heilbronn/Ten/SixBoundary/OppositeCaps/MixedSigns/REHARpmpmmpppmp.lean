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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmpppm

/-! The scalar contradiction of the HA/RE route Rpmpmmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmp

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

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43872311913/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-310907861/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-28322026119/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-238358828821/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((14091195555747/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-147282047259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-10000653663/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-264642017481/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (24191251547867/50200000000000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨169, false, (9898046652133/50200000000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (5972380859/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨68, false, (21605027/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (34348429843/200000000000)⟩, ⟨579, true, (23243253957/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (552210035461/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (23671053901/62500000000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨58, true, (1444673857/3150050000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (52965444459903/125500000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (24191251547867/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((24191251547867/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,8,9) true (122808756178559/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((122808756178559/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (9898046652133/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((9898046652133/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (34348429843/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-34348429843/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,7,9) false (23243253957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-23243253957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (131350314499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-131350314499/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97100463/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97100463/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (345294079971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-345294079971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (149867881/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-149867881/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (552210035461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-552210035461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (168547569581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-168547569581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (23671053901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-23671053901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (1444673857/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1444673857/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (52965444459903/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-52965444459903/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11316476499/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11316476499/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(-1,[128, 789]), (1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,5,1,7,9⟩
def clause : Clause := [[(-1,[158, 789]), (1,[578, 189]), (-1,[589, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(-1,[29, 689]), (1,[69, 289]), (-1,[89, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(1,[268, 59]), (-1,[689, 25]), (-1,[289, 56]), (-1,[269, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (1,[179, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (-1,[689, 247]), (1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 8 3 4 5 7
def clause : Clause := [[(-1,[345, 278]), (-1,[457, 238]), (-1,[357, 248]), (1,[347, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 5 6 8
def clause : Clause := [[(-1,[56, 289]), (-1,[568, 29]), (1,[68, 259]), (-1,[58, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 2 4 7 8
def clause : Clause := [[(-1,[247, 358]), (1,[478, 235]), (-1,[278, 345]), (-1,[248, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,5,4,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,7,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (-1,[56, 268]), (1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,5,8,9⟩
def clause : Clause := [[(-1,[256, 689]), (1,[268, 569]), (-1,[269, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(-1,[157, 789]), (1,[578, 179]), (-1,[579, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(1,[138, 689]), (-1,[368, 189]), (-1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,0,1,6,8⟩
def clause : Clause := [[(-1,[19, 689]), (-1,[69, 189]), (1,[89, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 1 7 8 9
def clause : Clause := [[(-1,[178, 69]), (-1,[789, 16]), (-1,[189, 67]), (1,[179, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 0 1 7 9
def clause : Clause := [[(-1,[17, 269]), (-1,[179, 26]), (1,[79, 126]), (-1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (1,[589, 246]), (-1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (1,[256, 89]), (-1,[56, 289]), (-1,[26, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (1,[67]), (-1,[57]), (1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,8,9)
def clause : Clause := [[(-1,[248]), (1,[289]), (-1,[249]), (1,[489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (1,9,5,4,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(1,[25, 67]), (-1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(1,[245, 147]), (-1,[124, 457]), (-1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(-1,[26, 567]), (-1,[56, 267]), (1,[67, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (1,[278, 679]), (-1,[279, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,3,1,7,9⟩
def clause : Clause := [[(-1,[138, 789]), (1,[378, 189]), (-1,[389, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(-1,[57, 189]), (-1,[579, 18]), (1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 76, 41], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 1, [74, 67, 52], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [75, 64, 52], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [69, 66, 37], ⟨128, true, (385163/1000000)⟩⟩, ⟨.polynomial 4, [57, 52, 40], ⟨359, true, (37777/125000)⟩⟩, ⟨.polynomial 5, [44, 42, 37], ⟨158, true, (4487/10000)⟩⟩, ⟨.polynomial 6, [7, 38, 34], ⟨179, false, (151639/500000)⟩⟩, ⟨.polynomial 7, [93, 87, 92, 89, 31], ⟨46, true, (24053/250000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (24053/250000)⟩, ⟨179, false, (151639/500000)⟩, ⟨158, true, (4487/10000)⟩, ⟨359, true, (37777/125000)⟩, ⟨128, true, (385163/1000000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨49, true, (391203/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 70, 77, 72, 22], ⟨126, true, (9811/100000)⟩⟩, ⟨.polynomial 9, [101, 56, 84, 81, 18], ⟨38, true, (105537/1000000)⟩⟩, ⟨.polynomial 10, [0, 41, 89, 57, 30], ⟨138, true, (3083/20000)⟩⟩, ⟨.polynomial 11, [90, 39, 86, 43, 12], ⟨78, true, (203901/1000000)⟩⟩, ⟨.polynomial 12, [8, 40, 72, 44, 13], ⟨278, true, (205123/1000000)⟩⟩, ⟨.polynomial 13, [7, 41, 48, 45, 14], ⟨578, true, (117931/1000000)⟩⟩, ⟨.polynomial 14, [105, 43, 89, 76, 23], ⟨69, true, (27029/250000)⟩⟩, ⟨.polynomial 15, [102, 46, 93, 62, 35], ⟨139, true, (33549/200000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (33549/200000)⟩, ⟨69, true, (27029/250000)⟩, ⟨578, true, (117931/1000000)⟩, ⟨278, true, (205123/1000000)⟩, ⟨78, true, (203901/1000000)⟩, ⟨138, true, (3083/20000)⟩, ⟨38, true, (105537/1000000)⟩, ⟨126, true, (9811/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 15, 49, 106, 0, 8, 42], ⟨369, true, (60937/500000)⟩⟩, ⟨.polynomial 17, [49, 16, 45, 102, 48, 100, 42], ⟨179, true, (140421/1000000)⟩⟩, ⟨.polynomial 18, [1, 114, 80, 107, 15, 100, 41], ⟨236, true, (8557/50000)⟩⟩, ⟨.polynomial 19, [48, 115, 79, 101, 81, 100, 29], ⟨59, true, (168817/500000)⟩⟩, ⟨.polynomial 20, [71, 0, 53, 109, 4, 102, 44], ⟨369, true, (81897/500000)⟩⟩, ⟨.polynomial 21, [53, 18, 49, 19, 3, 93, 22], ⟨237, true, (5771/40000)⟩⟩, ⟨.polynomial 22, [54, 96, 71, 92, 11, 90, 37], ⟨137, true, (39009/250000)⟩⟩, ⟨.polynomial 23, [55, 90, 51, 93, 54, 91, 38], ⟨179, true, (212127/1000000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (212127/1000000)⟩, ⟨137, true, (39009/250000)⟩, ⟨237, true, (5771/40000)⟩, ⟨369, true, (81897/500000)⟩, ⟨59, true, (168817/500000)⟩, ⟨236, true, (8557/50000)⟩, ⟨179, true, (140421/1000000)⟩, ⟨369, true, (60937/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [56, 91, 52, 94, 55, 92, 17], ⟨248, true, (46163/100000)⟩⟩, ⟨.polynomial 24, [55, 92, 53, 94, 54, 93, 40], ⟨679, true, (147429/1000000)⟩⟩, ⟨.polynomial 25, [112, 17, 71, 121, 108, 96, 39], ⟨46, true, (114901/1000000)⟩⟩, ⟨.polynomial 26, [86, 14, 71, 99, 80, 2, 39], ⟨347, true, (18977/200000)⟩⟩, ⟨.polynomial 27, [110, 88, 66, 119, 109, 90, 39], ⟨68, true, (45623/250000)⟩⟩, ⟨.polynomial 27, [111, 89, 67, 120, 110, 91, 50], ⟨259, true, (39911/125000)⟩⟩, ⟨.polynomial 28, [88, 92, 81, 97, 87, 94, 46], ⟨146, true, (95809/500000)⟩⟩, ⟨.polynomial 29, [101, 84, 96, 90, 99, 86, 49], ⟨147, true, (3284/15625)⟩⟩]
def state3 : List Endpoint := [⟨147, true, (3284/15625)⟩, ⟨146, true, (95809/500000)⟩, ⟨259, true, (39911/125000)⟩, ⟨68, true, (45623/250000)⟩, ⟨347, true, (18977/200000)⟩, ⟨46, true, (114901/1000000)⟩, ⟨679, true, (147429/1000000)⟩, ⟨248, true, (46163/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨147, true, (3284/15625)⟩, ⟨146, true, (95809/500000)⟩, ⟨259, true, (39911/125000)⟩, ⟨68, true, (45623/250000)⟩, ⟨347, true, (18977/200000)⟩, ⟨46, true, (114901/1000000)⟩, ⟨679, true, (147429/1000000)⟩, ⟨248, true, (46163/100000)⟩, ⟨179, true, (212127/1000000)⟩, ⟨137, true, (39009/250000)⟩, ⟨237, true, (5771/40000)⟩, ⟨369, true, (81897/500000)⟩, ⟨236, true, (8557/50000)⟩, ⟨139, true, (33549/200000)⟩, ⟨69, true, (27029/250000)⟩, ⟨578, true, (117931/1000000)⟩, ⟨278, true, (205123/1000000)⟩, ⟨78, true, (203901/1000000)⟩, ⟨126, true, (9811/100000)⟩, ⟨179, false, (151639/500000)⟩, ⟨359, true, (37777/125000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨169, false, (9898046652133/50200000000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (34348429843/200000000000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨249, true, (552210035461/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 23, 25, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 59, 60, 62, 64, 65, 67, 71, 72, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 100, 101, 102, 103, 104, 107, 109, 110, 112, 114, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [74, 61, 16, 68, 7, 62, 39], ⟨478, true, (20429/200000)⟩⟩, ⟨.polynomial 31, [75, 21, 71, 69, 74, 63, 40], ⟨479, true, (15129/100000)⟩⟩, ⟨.polynomial 32, [95, 62, 85, 23, 93, 66, 47], ⟨256, true, (81427/500000)⟩⟩, ⟨.polynomial 33, [80, 12, 58, 24, 77, 67, 33], ⟨257, true, (135421/1000000)⟩⟩, ⟨.polynomial 34, [79, 17, 75, 71, 77, 64, 42], ⟨469, true, (54151/250000)⟩⟩, ⟨.polynomial 35, [2, 18, 76, 69, 7, 65, 43], ⟨569, true, (178963/1000000)⟩⟩, ⟨.polynomial 36, [84, 55, 63, 24, 75, 66, 43], ⟨168, true, (8347/62500)⟩⟩, ⟨.polynomial 37, [96, 13, 76, 87, 95, 54, 48], ⟨267, true, (50993/500000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (50993/500000)⟩, ⟨168, true, (8347/62500)⟩, ⟨569, true, (178963/1000000)⟩, ⟨469, true, (54151/250000)⟩, ⟨257, true, (135421/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (15129/100000)⟩, ⟨478, true, (20429/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [90, 11, 1], ⟨18, true, (83419/200000)⟩⟩, ⟨.polynomial 39, [89, 23, 15], ⟨79, true, (69709/200000)⟩⟩, ⟨.polynomial 40, [20, 6, 72], ⟨235, true, (46587/125000)⟩⟩, ⟨.polynomial 41, [23, 29, 71], ⟨123, true, (1449/4000)⟩⟩, ⟨.polynomial 42, [24, 83, 23], ⟨239, true, (213967/500000)⟩⟩, ⟨.polynomial 43, [10, 84, 7], ⟨259, true, (434817/1000000)⟩⟩, ⟨.polynomial 44, [6, 85, 20], ⟨279, true, (68483/200000)⟩⟩, ⟨.polynomial 45, [31, 46, 61], ⟨279, false, (144593/250000)⟩⟩]
def state5 : List Endpoint := [⟨279, false, (144593/250000)⟩, ⟨279, true, (68483/200000)⟩, ⟨259, true, (434817/1000000)⟩, ⟨239, true, (213967/500000)⟩, ⟨123, true, (1449/4000)⟩, ⟨235, true, (46587/125000)⟩, ⟨79, true, (69709/200000)⟩, ⟨18, true, (83419/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [16, 15, 64], ⟨148, true, (405321/1000000)⟩⟩, ⟨.polynomial 47, [68, 32, 65], ⟨158, true, (473631/1000000)⟩⟩, ⟨.polynomial 48, [66, 26, 64], ⟨189, true, (398127/1000000)⟩⟩, ⟨.polynomial 49, [5, 3], ⟨579, true, (37797/200000)⟩⟩, ⟨.polynomial 50, [28, 44], ⟨679, true, (171241/1000000)⟩⟩, ⟨.polynomial 51, [4, 44], ⟨489, true, (42293/200000)⟩⟩, ⟨.polynomial 52, [3, 48], ⟨149, true, (52541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 83, 105, 109, 102, 80, 4], ⟨689, true, (184591/500000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (184591/500000)⟩, ⟨149, true, (52541/500000)⟩, ⟨489, true, (42293/200000)⟩, ⟨679, true, (171241/1000000)⟩, ⟨579, true, (37797/200000)⟩, ⟨189, true, (398127/1000000)⟩, ⟨158, true, (473631/1000000)⟩, ⟨148, true, (405321/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 76, 106, 107, 118, 101, 100], ⟨246, true, (125049/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [68, 19, 39, 108, 120, 14, 12], ⟨236, true, (93007/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [69, 20, 40, 109, 116, 22, 11], ⟨267, true, (67547/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 3, 41, 30, 112, 81, 80], ⟨456, true, (5503/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 74, 18, 45, 123, 106, 15], ⟨237, true, (42729/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 75, 19, 46, 114, 83, 82], ⟨457, true, (26057/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [70, 34, 104, 1, 123, 117, 115], ⟨57, true, (64433/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 35, 105, 2, 28, 94, 3], ⟨567, true, (16871/100000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (16871/100000)⟩, ⟨57, true, (64433/250000)⟩, ⟨457, true, (26057/250000)⟩, ⟨237, true, (42729/250000)⟩, ⟨456, true, (5503/40000)⟩, ⟨267, true, (67547/500000)⟩, ⟨236, true, (93007/500000)⟩, ⟨246, true, (125049/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨567, true, (16871/100000)⟩, ⟨57, true, (64433/250000)⟩, ⟨457, true, (26057/250000)⟩, ⟨237, true, (42729/250000)⟩, ⟨267, true, (67547/500000)⟩, ⟨236, true, (93007/500000)⟩, ⟨246, true, (125049/500000)⟩, ⟨149, true, (52541/500000)⟩, ⟨489, true, (42293/200000)⟩, ⟨679, true, (171241/1000000)⟩, ⟨579, true, (37797/200000)⟩, ⟨189, true, (398127/1000000)⟩, ⟨158, true, (473631/1000000)⟩, ⟨239, true, (213967/500000)⟩, ⟨123, true, (1449/4000)⟩, ⟨18, true, (83419/200000)⟩, ⟨168, true, (8347/62500)⟩, ⟨469, true, (54151/250000)⟩, ⟨257, true, (135421/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (15129/100000)⟩, ⟨147, true, (3284/15625)⟩, ⟨146, true, (95809/500000)⟩, ⟨68, true, (45623/250000)⟩, ⟨347, true, (18977/200000)⟩, ⟨46, true, (114901/1000000)⟩, ⟨248, true, (46163/100000)⟩, ⟨179, true, (212127/1000000)⟩, ⟨369, true, (81897/500000)⟩, ⟨578, true, (117931/1000000)⟩, ⟨278, true, (205123/1000000)⟩, ⟨126, true, (9811/100000)⟩, ⟨179, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨169, false, (9898046652133/50200000000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (34348429843/200000000000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨249, true, (552210035461/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 19, 20, 23, 25, 27, 28, 29, 30, 32, 33, 35, 36, 37, 39, 40, 43, 47, 48, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [50, 69, 18, 3, 26, 71, 63], ⟨478, true, (4329/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [50, 69, 32, 6, 31, 68, 58], ⟨678, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 70, 33, 7, 76, 67, 13], ⟨689, true, (371053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 2, 33, 81, 94, 28, 26], ⟨67, true, (112417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 21, 79, 10, 96, 89, 87], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 22, 80, 11, 84, 81], ⟨126, true, (51221/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [52, 23, 81, 12, 32, 80], ⟨268, true, (123503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 24, 82, 13, 88, 78, 72], ⟨368, true, (146073/1000000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (146073/1000000)⟩, ⟨268, true, (123503/500000)⟩, ⟨126, true, (51221/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨67, true, (112417/1000000)⟩, ⟨689, true, (371053/1000000)⟩, ⟨678, true, (108799/1000000)⟩, ⟨478, true, (4329/31250)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [53, 69, 2, 27, 86, 10, 29], ⟨467, true, (117817/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,8, true⟩, [51, 6, 84, 2, 99, 61], ⟨68, false, (74003/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,9, true⟩, [52, 7, 85, 3, 99, 92], ⟨69, true, (29873/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [53, 8, 86, 4, 37, 57], ⟨246, false, (18173/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [54, 9, 87, 5, 54], ⟨268, false, (206221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,9, false⟩, [55, 10, 88, 6, 90, 21], ⟨469, true, (16013/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 34, 80, 38, 82, 36, 72], ⟨167, true, (52157/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [52, 72, 14, 36, 87, 83, 7], ⟨367, true, (69487/500000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (69487/500000)⟩, ⟨167, true, (52157/500000)⟩, ⟨469, true, (16013/62500)⟩, ⟨268, false, (206221/500000)⟩, ⟨246, false, (18173/50000)⟩, ⟨69, true, (29873/250000)⟩, ⟨68, false, (74003/200000)⟩, ⟨467, true, (117817/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [52, 14, 45, 16, 109, 107, 106], ⟨27, true, (22219/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [51, 73, 44, 74, 12, 7, 6], ⟨67, false, (90713/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [52, 74, 45, 75, 33, 100], ⟨78, true, (26399/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [53, 75, 46, 76, 102, 71], ⟨79, false, (32851/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [54, 76, 47, 77, 34, 101, 33], ⟨237, true, (1299/6250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,9, false⟩, [55, 77, 48, 78, 97, 63], ⟨279, false, (32669/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,1, true⟩, [56, 78, 49, 79, 59, 29], ⟨147, false, (89353/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 5,8, true⟩, [57, 79, 50, 80, 35, 82], ⟨578, true, (122669/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (122669/1000000)⟩, ⟨147, false, (89353/200000)⟩, ⟨279, false, (32669/62500)⟩, ⟨237, true, (1299/6250)⟩, ⟨79, false, (32851/62500)⟩, ⟨78, true, (26399/125000)⟩, ⟨67, false, (90713/500000)⟩, ⟨27, true, (22219/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [20, 22], ⟨89, true, (364033/500000)⟩⟩, ⟨.polynomial 54, [29, 23], ⟨289, true, (750743/1000000)⟩⟩, ⟨.polynomial 55, [113, 15, 54], ⟨39, true, (458937/1000000)⟩⟩, ⟨.polynomial 56, [111, 22, 88], ⟨15, true, (200653/500000)⟩⟩, ⟨.polynomial 57, [29, 9, 4], ⟨58, true, (591593/1000000)⟩⟩, ⟨.polynomial 58, [24, 25, 14], ⟨17, true, (174693/500000)⟩⟩, ⟨.polynomial 59, [26, 19, 39], ⟨79, true, (8063/20000)⟩⟩, ⟨.polynomial 60, [10, 109, 55], ⟨234, true, (15829/40000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (15829/40000)⟩, ⟨79, true, (8063/20000)⟩, ⟨17, true, (174693/500000)⟩, ⟨58, true, (591593/1000000)⟩, ⟨15, true, (200653/500000)⟩, ⟨39, true, (458937/1000000)⟩, ⟨289, true, (750743/1000000)⟩, ⟨89, true, (364033/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨234, true, (15829/40000)⟩, ⟨79, true, (8063/20000)⟩, ⟨17, true, (174693/500000)⟩, ⟨58, true, (591593/1000000)⟩, ⟨15, true, (200653/500000)⟩, ⟨39, true, (458937/1000000)⟩, ⟨289, true, (750743/1000000)⟩, ⟨89, true, (364033/500000)⟩, ⟨578, true, (122669/1000000)⟩, ⟨147, false, (89353/200000)⟩, ⟨279, false, (32669/62500)⟩, ⟨237, true, (1299/6250)⟩, ⟨79, false, (32851/62500)⟩, ⟨67, false, (90713/500000)⟩, ⟨27, true, (22219/200000)⟩, ⟨367, true, (69487/500000)⟩, ⟨469, true, (16013/62500)⟩, ⟨268, false, (206221/500000)⟩, ⟨246, false, (18173/50000)⟩, ⟨69, true, (29873/250000)⟩, ⟨68, false, (74003/200000)⟩, ⟨467, true, (117817/1000000)⟩, ⟨368, true, (146073/1000000)⟩, ⟨268, true, (123503/500000)⟩, ⟨126, true, (51221/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨67, true, (112417/1000000)⟩, ⟨678, true, (108799/1000000)⟩, ⟨478, true, (4329/31250)⟩, ⟨567, true, (16871/100000)⟩, ⟨57, true, (64433/250000)⟩, ⟨457, true, (26057/250000)⟩, ⟨267, true, (67547/500000)⟩, ⟨236, true, (93007/500000)⟩, ⟨246, true, (125049/500000)⟩, ⟨489, true, (42293/200000)⟩, ⟨679, true, (171241/1000000)⟩, ⟨579, true, (37797/200000)⟩, ⟨189, true, (398127/1000000)⟩, ⟨168, true, (8347/62500)⟩, ⟨248, true, (46163/100000)⟩, ⟨369, true, (81897/500000)⟩, ⟨179, false, (151639/500000)⟩, ⟨689, false, (24191251547867/50200000000000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨169, false, (9898046652133/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 48, 58, 60, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 110, 111, 112, 113, 115, 116, 118, 120, 121, 123, 124, 125, 126, 127] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [33, 24, 73], ⟨123, true, (23841/62500)⟩⟩, ⟨.polynomial 2, [34, 79, 42], ⟨239, true, (55351/125000)⟩⟩, ⟨.polynomial 61, [36, 80, 18], ⟨249, true, (299653/500000)⟩⟩, ⟨.polynomial 3, [27, 26, 42], ⟨128, true, (483/1000)⟩⟩, ⟨.polynomial 62, [36, 82, 40], ⟨279, true, (79867/200000)⟩⟩, ⟨.polynomial 63, [79, 20, 34], ⟨356, true, (100171/250000)⟩⟩, ⟨.polynomial 64, [27, 34, 33], ⟨468, true, (45643/125000)⟩⟩, ⟨.polynomial 65, [36, 15, 34], ⟨568, true, (200089/500000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (200089/500000)⟩, ⟨468, true, (45643/125000)⟩, ⟨356, true, (100171/250000)⟩, ⟨279, true, (79867/200000)⟩, ⟨128, true, (483/1000)⟩, ⟨249, true, (299653/500000)⟩, ⟨239, true, (55351/125000)⟩, ⟨123, true, (23841/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [35, 44, 72], ⟨689, true, (4663/12500)⟩⟩, ⟨.polynomial 67, [93, 16, 12, 28, 71], ⟨68, true, (209701/1000000)⟩⟩, ⟨.polynomial 68, [102, 16, 97, 92, 66], ⟨28, true, (106101/1000000)⟩⟩, ⟨.polynomial 69, [45, 17, 51, 89, 65], ⟨268, true, (263197/1000000)⟩⟩, ⟨.polynomial 70, [100, 4, 96, 0, 32], ⟨256, true, (166733/1000000)⟩⟩, ⟨.polynomial 71, [101, 4, 3, 91, 30], ⟨69, true, (657/5000)⟩⟩, ⟨.polynomial 72, [48, 5, 92, 7, 31], ⟨469, true, (15427/50000)⟩⟩, ⟨.polynomial 73, [2, 6, 93, 7, 32], ⟨569, true, (241039/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (241039/1000000)⟩, ⟨469, true, (15427/50000)⟩, ⟨69, true, (657/5000)⟩, ⟨256, true, (166733/1000000)⟩, ⟨268, true, (263197/1000000)⟩, ⟨28, true, (106101/1000000)⟩, ⟨68, true, (209701/1000000)⟩, ⟨689, true, (4663/12500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [18, 80, 17, 81, 58], ⟨78, true, (57691/250000)⟩⟩, ⟨.polynomial 75, [83, 81, 54, 82, 59], ⟨578, true, (138509/1000000)⟩⟩, ⟨.polynomial 9, [7, 88, 25, 100, 68], ⟨38, true, (6939/62500)⟩⟩, ⟨.polynomial 12, [15, 83, 25, 84, 63], ⟨278, true, (29313/125000)⟩⟩, ⟨.polynomial 76, [42, 58, 90, 59, 63], ⟨138, true, (198001/1000000)⟩⟩, ⟨.polynomial 77, [108, 59, 104, 27, 81], ⟨129, true, (128859/1000000)⟩⟩, ⟨.polynomial 78, [105, 13, 8, 60, 82], ⟨169, true, (49633/500000)⟩⟩, ⟨.polynomial 18, [64, 113, 101, 109, 21, 107, 85], ⟨236, true, (201981/1000000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (201981/1000000)⟩, ⟨169, true, (49633/500000)⟩, ⟨129, true, (128859/1000000)⟩, ⟨138, true, (198001/1000000)⟩, ⟨278, true, (29313/125000)⟩, ⟨38, true, (6939/62500)⟩, ⟨578, true, (138509/1000000)⟩, ⟨78, true, (57691/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [60, 114, 19, 108, 102, 54, 86], ⟨267, true, (141729/1000000)⟩⟩, ⟨.polynomial 19, [16, 115, 31, 109, 103, 28, 87], ⟨268, true, (296201/1000000)⟩⟩, ⟨.polynomial 19, [17, 116, 32, 110, 104, 29, 43], ⟨59, true, (473981/1000000)⟩⟩, ⟨.polynomial 80, [92, 0, 91, 31, 65, 57, 69], ⟨58, true, (303371/500000)⟩⟩, ⟨.polynomial 81, [109, 53, 97, 116, 108, 112, 81], ⟨46, true, (121059/1000000)⟩⟩, ⟨.polynomial 82, [94, 15, 93, 54, 67, 55, 71], ⟨68, true, (228547/1000000)⟩⟩, ⟨.polynomial 22, [95, 30, 102, 110, 9, 109, 85], ⟨137, true, (178663/1000000)⟩⟩, ⟨.polynomial 23, [73, 86, 96, 28, 69, 110, 111], ⟨789, false, (159301/1000000)⟩⟩]
def state15 : List Endpoint := [⟨789, false, (159301/1000000)⟩, ⟨137, true, (178663/1000000)⟩, ⟨68, true, (228547/1000000)⟩, ⟨46, true, (121059/1000000)⟩, ⟨58, true, (303371/500000)⟩, ⟨59, true, (473981/1000000)⟩, ⟨268, true, (296201/1000000)⟩, ⟨267, true, (141729/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [97, 29, 96, 112, 70, 111, 87], ⟨179, true, (4711/20000)⟩⟩, ⟨.polynomial 23, [98, 30, 97, 113, 71, 112, 75], ⟨248, true, (256301/500000)⟩⟩, ⟨.polynomial 24, [61, 31, 98, 68, 25, 113, 89], ⟨679, true, (93301/500000)⟩⟩, ⟨.polynomial 83, [37, 113, 2, 123, 118, 10, 47], ⟨126, true, (32143/250000)⟩⟩, ⟨.polynomial 84, [104, 114, 71, 23, 103, 10, 54], ⟨589, true, (196593/1000000)⟩⟩, ⟨.polynomial 26, [114, 17, 68, 119, 111, 3, 89], ⟨347, true, (53249/500000)⟩⟩, ⟨.polynomial 85, [124, 116, 32, 125, 122, 36, 89], ⟨36, true, (48369/250000)⟩⟩, ⟨.polynomial 27, [123, 45, 31, 126, 11, 117, 59], ⟨259, true, (229171/500000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (229171/500000)⟩, ⟨36, true, (48369/250000)⟩, ⟨347, true, (53249/500000)⟩, ⟨589, true, (196593/1000000)⟩, ⟨126, true, (32143/250000)⟩, ⟨679, true, (93301/500000)⟩, ⟨248, true, (256301/500000)⟩, ⟨179, true, (4711/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, true, (229171/500000)⟩, ⟨36, true, (48369/250000)⟩, ⟨347, true, (53249/500000)⟩, ⟨589, true, (196593/1000000)⟩, ⟨126, true, (32143/250000)⟩, ⟨679, true, (93301/500000)⟩, ⟨248, true, (256301/500000)⟩, ⟨179, true, (4711/20000)⟩, ⟨789, false, (159301/1000000)⟩, ⟨137, true, (178663/1000000)⟩, ⟨68, true, (228547/1000000)⟩, ⟨46, true, (121059/1000000)⟩, ⟨268, true, (296201/1000000)⟩, ⟨267, true, (141729/1000000)⟩, ⟨236, true, (201981/1000000)⟩, ⟨169, true, (49633/500000)⟩, ⟨129, true, (128859/1000000)⟩, ⟨278, true, (29313/125000)⟩, ⟨38, true, (6939/62500)⟩, ⟨578, true, (138509/1000000)⟩, ⟨78, true, (57691/250000)⟩, ⟨569, true, (241039/1000000)⟩, ⟨469, true, (15427/50000)⟩, ⟨69, true, (657/5000)⟩, ⟨28, true, (106101/1000000)⟩, ⟨689, true, (4663/12500)⟩, ⟨356, true, (100171/250000)⟩, ⟨123, true, (23841/62500)⟩, ⟨17, true, (174693/500000)⟩, ⟨39, true, (458937/1000000)⟩, ⟨289, true, (750743/1000000)⟩, ⟨89, true, (364033/500000)⟩, ⟨147, false, (89353/200000)⟩, ⟨279, false, (32669/62500)⟩, ⟨237, true, (1299/6250)⟩, ⟨79, false, (32851/62500)⟩, ⟨67, false, (90713/500000)⟩, ⟨27, true, (22219/200000)⟩, ⟨368, true, (146073/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨67, true, (112417/1000000)⟩, ⟨678, true, (108799/1000000)⟩, ⟨57, true, (64433/250000)⟩, ⟨457, true, (26057/250000)⟩, ⟨246, true, (125049/500000)⟩, ⟨189, true, (398127/1000000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨169, false, (9898046652133/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 31, 34, 39, 42, 45, 46, 47, 49, 50, 51, 52, 53, 54, 62, 65, 66, 67, 70, 71, 74, 78, 84, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [74, 76, 72, 0, 26, 16, 55], ⟨156, true, (51581/250000)⟩⟩, ⟨.polynomial 33, [80, 10, 44, 28, 78, 75, 52], ⟨257, true, (38183/250000)⟩⟩, ⟨.polynomial 87, [47, 3, 33, 74, 83, 40, 62], ⟨369, true, (210259/1000000)⟩⟩, ⟨.polynomial 36, [83, 18, 72, 7, 33, 75, 58], ⟨168, true, (152621/1000000)⟩⟩, ⟨.polynomial 88, [22, 11, 73, 32, 33, 68, 63], ⟨137, true, (94873/500000)⟩⟩, ⟨.polynomial 89, [92, 30, 87, 35, 90, 8, 64], ⟨256, true, (1449/8000)⟩⟩, ⟨.polynomial 90, [88, 48, 42], ⟨567, true, (84653/500000)⟩⟩, ⟨.polynomial 91, [49, 27, 26], ⟨58, true, (125401/200000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (125401/200000)⟩, ⟨567, true, (84653/500000)⟩, ⟨256, true, (1449/8000)⟩, ⟨137, true, (94873/500000)⟩, ⟨168, true, (152621/1000000)⟩, ⟨369, true, (210259/1000000)⟩, ⟨257, true, (38183/250000)⟩, ⟨156, true, (51581/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [47, 18, 4], ⟨18, true, (513823/1000000)⟩⟩, ⟨.polynomial 39, [49, 32, 14], ⟨79, true, (430419/1000000)⟩⟩, ⟨.polynomial 92, [30, 0, 73], ⟨89, true, (754183/1000000)⟩⟩, ⟨.polynomial 40, [45, 9, 84], ⟨235, true, (113393/250000)⟩⟩, ⟨.polynomial 41, [26, 16, 84], ⟨123, true, (423553/1000000)⟩⟩, ⟨.polynomial 42, [27, 89, 10], ⟨239, true, (12631/25000)⟩⟩, ⟨.polynomial 93, [58, 90, 36], ⟨249, true, (325819/500000)⟩⟩, ⟨.polynomial 94, [21, 0, 67], ⟨489, true, (57549/200000)⟩⟩]
def state18 : List Endpoint := [⟨489, true, (57549/200000)⟩, ⟨249, true, (325819/500000)⟩, ⟨239, true, (12631/25000)⟩, ⟨123, true, (423553/1000000)⟩, ⟨235, true, (113393/250000)⟩, ⟨89, true, (754183/1000000)⟩, ⟨79, true, (430419/1000000)⟩, ⟨18, true, (513823/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [10, 92, 37], ⟨259, true, (128791/250000)⟩⟩, ⟨.polynomial 95, [15, 34, 36], ⟨258, true, (105149/200000)⟩⟩, ⟨.polynomial 96, [22, 30, 14], ⟨128, true, (288697/500000)⟩⟩, ⟨.polynomial 44, [32, 95, 24], ⟨279, true, (421331/1000000)⟩⟩, ⟨.polynomial 97, [32, 96, 45], ⟨289, true, (762241/1000000)⟩⟩, ⟨.polynomial 98, [14, 40, 62], ⟨568, true, (208307/500000)⟩⟩, ⟨.polynomial 48, [86, 29, 85], ⟨189, true, (8431/20000)⟩⟩, ⟨.polynomial 99, [64, 28, 86], ⟨689, true, (388401/1000000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (388401/1000000)⟩, ⟨189, true, (8431/20000)⟩, ⟨568, true, (208307/500000)⟩, ⟨289, true, (762241/1000000)⟩, ⟨279, true, (421331/1000000)⟩, ⟨128, true, (288697/500000)⟩, ⟨258, true, (105149/200000)⟩, ⟨259, true, (128791/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [7, 57], ⟨579, true, (251939/1000000)⟩⟩, ⟨.polynomial 50, [32, 72], ⟨679, true, (3803/20000)⟩⟩, ⟨.polynomial 100, [33, 58], ⟨149, true, (3317/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [89, 26, 66, 109, 115, 106, 105], ⟨246, true, (31293/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [89, 49, 51, 110, 20, 17], ⟨68, true, (46221/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [90, 50, 52, 111, 118, 17, 15], ⟨236, true, (222877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [91, 51, 53, 112, 67, 28, 10], ⟨267, true, (1631/10000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [90, 7, 54, 2, 114, 98, 97], ⟨456, true, (27979/200000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (27979/200000)⟩, ⟨267, true, (1631/10000)⟩, ⟨236, true, (222877/1000000)⟩, ⟨68, true, (46221/200000)⟩, ⟨246, true, (31293/125000)⟩, ⟨149, true, (3317/25000)⟩, ⟨679, true, (3803/20000)⟩, ⟨579, true, (251939/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨456, true, (27979/200000)⟩, ⟨267, true, (1631/10000)⟩, ⟨236, true, (222877/1000000)⟩, ⟨68, true, (46221/200000)⟩, ⟨246, true, (31293/125000)⟩, ⟨149, true, (3317/25000)⟩, ⟨679, true, (3803/20000)⟩, ⟨579, true, (251939/1000000)⟩, ⟨689, true, (388401/1000000)⟩, ⟨189, true, (8431/20000)⟩, ⟨568, true, (208307/500000)⟩, ⟨289, true, (762241/1000000)⟩, ⟨128, true, (288697/500000)⟩, ⟨258, true, (105149/200000)⟩, ⟨489, true, (57549/200000)⟩, ⟨249, true, (325819/500000)⟩, ⟨239, true, (12631/25000)⟩, ⟨123, true, (423553/1000000)⟩, ⟨89, true, (754183/1000000)⟩, ⟨18, true, (513823/1000000)⟩, ⟨256, true, (1449/8000)⟩, ⟨137, true, (94873/500000)⟩, ⟨168, true, (152621/1000000)⟩, ⟨369, true, (210259/1000000)⟩, ⟨257, true, (38183/250000)⟩, ⟨156, true, (51581/250000)⟩, ⟨347, true, (53249/500000)⟩, ⟨126, true, (32143/250000)⟩, ⟨248, true, (256301/500000)⟩, ⟨179, true, (4711/20000)⟩, ⟨789, false, (159301/1000000)⟩, ⟨46, true, (121059/1000000)⟩, ⟨268, true, (296201/1000000)⟩, ⟨278, true, (29313/125000)⟩, ⟨578, true, (138509/1000000)⟩, ⟨78, true, (57691/250000)⟩, ⟨69, true, (657/5000)⟩, ⟨28, true, (106101/1000000)⟩, ⟨17, true, (174693/500000)⟩, ⟨279, false, (32669/62500)⟩, ⟨237, true, (1299/6250)⟩, ⟨79, false, (32851/62500)⟩, ⟨27, true, (22219/200000)⟩, ⟨457, true, (26057/250000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 23, 26, 27, 28, 29, 30, 31, 34, 36, 38, 39, 40, 43, 44, 49, 51, 52, 55, 56, 60, 65, 66, 67, 69, 75, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 121] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 1,9, true⟩, [54, 8, 36, 3, 73, 9], ⟨169, true, (104407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [54, 27, 71, 41, 80, 77, 76], ⟨57, true, (258259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [54, 69, 26, 42, 30, 70, 63], ⟨478, true, (18103/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 69, 30, 5, 36, 68, 62], ⟨678, true, (112939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [55, 70, 31, 6, 15, 67, 13], ⟨689, true, (12351/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [55, 2, 38, 75, 82, 36, 8], ⟨67, true, (12243/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [56, 3, 39, 76, 26, 6, 16], ⟨567, true, (37587/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [46, 13, 76, 8, 85, 45, 80], ⟨16, true, (17327/125000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (17327/125000)⟩, ⟨567, true, (37587/200000)⟩, ⟨67, true, (12243/100000)⟩, ⟨689, true, (12351/31250)⟩, ⟨678, true, (112939/1000000)⟩, ⟨478, true, (18103/125000)⟩, ⟨57, true, (258259/1000000)⟩, ⟨169, true, (104407/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [47, 14, 77, 9, 80, 73, 71], ⟨368, true, (151037/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 8,9, true⟩, [48, 15, 78, 10, 57, 39], ⟨689, false, (475397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [58, 5, 79, 42, 52, 45, 51], ⟨67, false, (158253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,5, true⟩, [59, 6, 80, 43, 24, 60], ⟨256, false, (277769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [60, 7, 81, 44, 60], ⟨268, false, (388263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,9, false⟩, [61, 8, 82, 45, 28, 27], ⟨469, true, (32437/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 74, 35, 81, 94, 93, 92], ⟨27, true, (28467/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [61, 22, 79, 82, 81, 40, 14], ⟨167, true, (21681/200000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (21681/200000)⟩, ⟨27, true, (28467/250000)⟩, ⟨469, true, (32437/100000)⟩, ⟨268, false, (388263/1000000)⟩, ⟨256, false, (277769/1000000)⟩, ⟨67, false, (158253/1000000)⟩, ⟨689, false, (475397/1000000)⟩, ⟨368, true, (151037/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨167, true, (21681/200000)⟩, ⟨27, true, (28467/250000)⟩, ⟨469, true, (32437/100000)⟩, ⟨268, false, (388263/1000000)⟩, ⟨256, false, (277769/1000000)⟩, ⟨67, false, (158253/1000000)⟩, ⟨689, false, (475397/1000000)⟩, ⟨368, true, (151037/1000000)⟩, ⟨16, true, (17327/125000)⟩, ⟨567, true, (37587/200000)⟩, ⟨67, true, (12243/100000)⟩, ⟨678, true, (112939/1000000)⟩, ⟨57, true, (258259/1000000)⟩, ⟨267, true, (1631/10000)⟩, ⟨236, true, (222877/1000000)⟩, ⟨68, true, (46221/200000)⟩, ⟨246, true, (31293/125000)⟩, ⟨149, true, (3317/25000)⟩, ⟨679, true, (3803/20000)⟩, ⟨579, true, (251939/1000000)⟩, ⟨189, true, (8431/20000)⟩, ⟨289, true, (762241/1000000)⟩, ⟨128, true, (288697/500000)⟩, ⟨239, true, (12631/25000)⟩, ⟨123, true, (423553/1000000)⟩, ⟨89, true, (754183/1000000)⟩, ⟨18, true, (513823/1000000)⟩, ⟨168, true, (152621/1000000)⟩, ⟨369, true, (210259/1000000)⟩, ⟨179, true, (4711/20000)⟩, ⟨268, true, (296201/1000000)⟩, ⟨578, true, (138509/1000000)⟩, ⟨69, true, (657/5000)⟩, ⟨28, true, (106101/1000000)⟩, ⟨79, false, (32851/62500)⟩, ⟨457, true, (26057/250000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 32, 33, 34, 35, 38, 39, 45, 48, 50, 52, 53, 57, 59, 60, 61, 64, 66, 67, 70, 71, 72, 73, 74, 75, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [36, 45, 29, 46, 26, 25], ⟨78, true, (241017/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [37, 46, 30, 47, 25, 56, 24], ⟨237, true, (234187/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,8, false⟩, [38, 47, 31, 48, 24, 23], ⟨278, true, (31829/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,1, true⟩, [39, 48, 32, 49, 40, 20], ⟨147, false, (441519/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 3,8, false⟩, [10, 49, 22, 15, 11, 52], ⟨378, true, (23957/250000)⟩⟩, ⟨.polynomial 57, [17, 4, 36], ⟨58, true, (127557/200000)⟩⟩, ⟨.polynomial 58, [14, 16, 6], ⟨17, true, (369451/1000000)⟩⟩, ⟨.polynomial 101, [15, 22, 34], ⟨18, true, (261171/500000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (261171/500000)⟩, ⟨17, true, (369451/1000000)⟩, ⟨58, true, (127557/200000)⟩, ⟨378, true, (23957/250000)⟩, ⟨147, false, (441519/1000000)⟩, ⟨278, true, (31829/125000)⟩, ⟨237, true, (234187/1000000)⟩, ⟨78, true, (241017/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [18, 40, 26], ⟨79, true, (22199/50000)⟩⟩, ⟨.polynomial 102, [8, 0, 54], ⟨89, true, (777997/1000000)⟩⟩, ⟨.polynomial 2, [24, 62, 38], ⟨239, true, (65767/125000)⟩⟩, ⟨.polynomial 61, [27, 63, 13], ⟨249, true, (333857/500000)⟩⟩, ⟨.polynomial 62, [25, 64, 30], ⟨279, true, (357/800)⟩⟩, ⟨.polynomial 103, [10, 0, 58], ⟨289, true, (396941/500000)⟩⟩, ⟨.polynomial 103, [52, 1, 59], ⟨278, false, (67449/200000)⟩⟩, ⟨.polynomial 104, [10, 64, 60], ⟨389, true, (70457/250000)⟩⟩]
def state24 : List Endpoint := [⟨389, true, (70457/250000)⟩, ⟨278, false, (67449/200000)⟩, ⟨289, true, (396941/500000)⟩, ⟨279, true, (357/800)⟩, ⟨249, true, (333857/500000)⟩, ⟨239, true, (65767/125000)⟩, ⟨89, true, (777997/1000000)⟩, ⟨79, true, (22199/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [25, 47, 27], ⟨568, true, (439383/1000000)⟩⟩, ⟨.polynomial 66, [28, 35, 62], ⟨689, true, (396089/1000000)⟩⟩, ⟨.polynomial 105, [77, 30, 19, 75, 23], ⟨25, true, (109343/500000)⟩⟩, ⟨.polynomial 106, [79, 9, 52, 75, 61], ⟨29, true, (109193/1000000)⟩⟩, ⟨.polynomial 107, [74, 55, 73, 67, 16], ⟨245, true, (11573/62500)⟩⟩, ⟨.polynomial 108, [80, 30, 78, 34, 26], ⟨256, true, (206291/1000000)⟩⟩, ⟨.polynomial 70, [81, 5, 79, 52, 26], ⟨68, true, (246281/1000000)⟩⟩, ⟨.polynomial 71, [82, 5, 0, 75, 26], ⟨69, true, (30773/200000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (30773/200000)⟩, ⟨68, true, (246281/1000000)⟩, ⟨256, true, (206291/1000000)⟩, ⟨245, true, (11573/62500)⟩, ⟨29, true, (109193/1000000)⟩, ⟨25, true, (109343/500000)⟩, ⟨689, true, (396089/1000000)⟩, ⟨568, true, (439383/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨69, true, (30773/200000)⟩, ⟨256, true, (206291/1000000)⟩, ⟨245, true, (11573/62500)⟩, ⟨29, true, (109193/1000000)⟩, ⟨25, true, (109343/500000)⟩, ⟨689, true, (396089/1000000)⟩, ⟨568, true, (439383/1000000)⟩, ⟨389, true, (70457/250000)⟩, ⟨278, false, (67449/200000)⟩, ⟨289, true, (396941/500000)⟩, ⟨279, true, (357/800)⟩, ⟨249, true, (333857/500000)⟩, ⟨239, true, (65767/125000)⟩, ⟨18, true, (261171/500000)⟩, ⟨17, true, (369451/1000000)⟩, ⟨58, true, (127557/200000)⟩, ⟨237, true, (234187/1000000)⟩, ⟨268, false, (388263/1000000)⟩, ⟨67, true, (12243/100000)⟩, ⟨678, true, (112939/1000000)⟩, ⟨57, true, (258259/1000000)⟩, ⟨267, true, (1631/10000)⟩, ⟨246, true, (31293/125000)⟩, ⟨579, true, (251939/1000000)⟩, ⟨189, true, (8431/20000)⟩, ⟨128, true, (288697/500000)⟩, ⟨369, true, (210259/1000000)⟩, ⟨79, false, (32851/62500)⟩, ⟨457, true, (26057/250000)⟩, ⟨189, false, (122808756178559/251000000000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 27, 34, 35, 36, 37, 40, 43, 44, 46, 52, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 73, [1, 5, 41, 6, 17], ⟨569, true, (315693/1000000)⟩⟩, ⟨.polynomial 109, [22, 38, 11, 20, 9], ⟨679, true, (9721/50000)⟩⟩, ⟨.polynomial 110, [46, 26, 27, 9, 33], ⟨138, true, (230383/1000000)⟩⟩, ⟨.polynomial 12, [28, 40, 12, 41, 32], ⟨278, true, (130323/500000)⟩⟩, ⟨.polynomial 111, [1, 41, 11, 42, 33], ⟨378, true, (97359/1000000)⟩⟩, ⟨.polynomial 77, [8, 29, 50, 14, 39], ⟨129, true, (547/4000)⟩⟩, ⟨.polynomial 78, [51, 11, 6, 30, 40], ⟨169, true, (29007/250000)⟩⟩, ⟨.polynomial 112, [19, 31, 1, 14, 38], ⟨139, true, (59403/200000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (59403/200000)⟩, ⟨169, true, (29007/250000)⟩, ⟨129, true, (547/4000)⟩, ⟨378, true, (97359/1000000)⟩, ⟨278, true, (130323/500000)⟩, ⟨138, true, (230383/1000000)⟩, ⟨679, true, (9721/50000)⟩, ⟨569, true, (315693/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 18, [34, 12, 49, 55, 20, 54, 43], ⟨236, true, (59097/250000)⟩⟩, ⟨.polynomial 79, [7, 13, 19, 55, 50, 29, 44], ⟨267, true, (163693/1000000)⟩⟩, ⟨.polynomial 19, [15, 14, 19, 56, 51, 25, 27], ⟨59, true, (283009/500000)⟩⟩, ⟨.polynomial 20, [50, 0, 4, 58, 3, 57, 47], ⟨369, true, (59279/250000)⟩⟩, ⟨.polynomial 23, [50, 23, 49, 55, 36, 54, 44], ⟨179, true, (24849/100000)⟩⟩, ⟨.polynomial 24, [32, 24, 50, 35, 18, 55, 45], ⟨679, true, (4107/20000)⟩⟩, ⟨.polynomial 83, [28, 55, 1, 62, 59, 4, 41], ⟨126, true, (69149/500000)⟩⟩, ⟨.polynomial 113, [35, 39, 38, 28, 4, 53, 42], ⟨158, true, (139411/250000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (139411/250000)⟩, ⟨126, true, (69149/500000)⟩, ⟨679, true, (4107/20000)⟩, ⟨179, true, (24849/100000)⟩, ⟨369, true, (59279/250000)⟩, ⟨59, true, (283009/500000)⟩, ⟨267, true, (163693/1000000)⟩, ⟨236, true, (59097/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨158, true, (139411/250000)⟩, ⟨126, true, (69149/500000)⟩, ⟨679, true, (4107/20000)⟩, ⟨369, true, (59279/250000)⟩, ⟨236, true, (59097/250000)⟩, ⟨378, true, (97359/1000000)⟩, ⟨278, true, (130323/500000)⟩, ⟨569, true, (315693/1000000)⟩, ⟨69, true, (30773/200000)⟩, ⟨245, true, (11573/62500)⟩, ⟨237, true, (234187/1000000)⟩, ⟨67, true, (12243/100000)⟩, ⟨57, true, (258259/1000000)⟩, ⟨128, true, (288697/500000)⟩, ⟨79, false, (32851/62500)⟩, ⟨457, true, (26057/250000)⟩, ⟨148, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 7, 11, 12, 15, 16, 18, 32, 34, 36, 41, 43, 44, 46, 49, 50, 51, 53, 54, 55, 56, 57, 58, 62, 65] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 114, [9, 21, 15, 13, 25, 0, 16], ⟨257, true, (34333/200000)⟩⟩, ⟨.polynomial 39, [12, 9, 3], ⟨79, true, (96329/200000)⟩⟩, ⟨.polynomial 92, [0, 20, 22], ⟨78, false, (6037/20000)⟩⟩, ⟨.polynomial 40, [13, 2, 26], ⟨235, true, (124713/250000)⟩⟩, ⟨.polynomial 42, [8, 28, 7], ⟨239, true, (70813/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,7, false⟩, [24, 12, 13, 31, 17, 3], ⟨67, true, (128077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [25, 13, 14, 32, 33, 2, 1], ⟨236, true, (254339/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 7,8, false⟩, [21, 9, 15, 1, 4, 27], ⟨678, false, (29319/250000)⟩⟩]
def state28 : List Endpoint := [⟨678, false, (29319/250000)⟩, ⟨236, true, (254339/1000000)⟩, ⟨67, true, (128077/1000000)⟩, ⟨239, true, (70813/125000)⟩, ⟨235, true, (124713/250000)⟩, ⟨78, false, (6037/20000)⟩, ⟨79, true, (96329/200000)⟩, ⟨257, true, (34333/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [25, 30, 9, 1, 14, 13, 29], ⟨678, true, (3673/31250)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (3673/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 0) (u := 1) (low := (3673/31250)) (high := (29319/250000))
    hstate29 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmpmmpppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmp
