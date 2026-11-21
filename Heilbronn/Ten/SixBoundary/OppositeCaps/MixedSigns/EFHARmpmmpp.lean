module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHABoundsRmpmmp

/-! The scalar contradiction of the HA/EF route Rmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmpp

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

open MixedSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-213215450229/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    apply Bracket.fact_intro (0,5,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 6 false
            [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((8082101871/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((9546931077/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-13355251731/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-283840413087/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-28172292663/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-40052072763/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-54604836327/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-35413848291/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53900738237/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-19425570621/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-242284611551/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-334216949771/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-454203/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1211/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-109772950779/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-68681978631/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,7,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-18325391041/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,1,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5764126727/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (4,6,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-78401261997/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((5757769263/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (5,7,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-8707684887/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,6,8) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-37226047971/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb23 := (Bracket.fact (1,7,8) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-25637956329/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb24 := (Bracket.fact (6,8,9) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((23765641111/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb25 := (Bracket.fact (7,8,9) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨589, false, (30968202261/50000000000)⟩, ⟨569, false, (183802328193/500000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨135, false, (206667/250000)⟩, ⟨345, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨236, false, (45963620703/125000000000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨234, false, (117110921763/250000000000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨14, false, (367281/500000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨34, false, (2940089787/5000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (78401261997/200000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (31579960833/62500000000)⟩, ⟨156, true, (60153063927/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (5764126727/20000000000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (122747/250000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (454203/1000000)⟩, ⟨135, true, (360909/500000)⟩, ⟨349, true, (219702912389/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨345, true, (43333/250000)⟩, ⟨289, true, (632884307569/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨128, true, (143220937083/250000000000)⟩, ⟨126, true, (99960837689/1000000000000)⟩, ⟨259, true, (112330938803/250000000000)⟩, ⟨258, true, (481021641883/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨249, true, (28616399803/40000000000)⟩, ⟨246, true, (40052072763/125000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨245, true, (185285140623/500000000000)⟩, ⟨239, true, (456908561299/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (308265066251/1000000000000)⟩, ⟨236, true, (233316421203/1000000000000)⟩, ⟨234, true, (229395855183/1000000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (542760805737/1000000000000)⟩, ⟨16, true, (2615661617/20000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (1241730037/2000000000)⟩, ⟨14, true, (595687/1000000)⟩, ⟨45, true, (2059910213/5000000000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨36, true, (120892558509/500000000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨27, true, (70454889583/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (30968202261/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((30968202261/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (183802328193/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((183802328193/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (188068131393/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((188068131393/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (179912300301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((179912300301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (192662108907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((192662108907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (41466143799/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((41466143799/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (59488333311/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((59488333311/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (350031/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((350031/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (139091/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((139091/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (206667/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((206667/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (139091/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((139091/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (49654156747/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((49654156747/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (373739571867/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((373739571867/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (436697/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((436697/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (148869849649/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((148869849649/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (350031/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((350031/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (45963620703/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((45963620703/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (151767491073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((151767491073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (350031/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((350031/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (117110921763/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((117110921763/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (49081/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((49081/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (367281/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((367281/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (75903872319/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((75903872319/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (216849/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((216849/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (75904862427/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((75904862427/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (412534984161/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((412534984161/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (367281/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((367281/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (313041429483/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((313041429483/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (93457187231/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((93457187231/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (90019089081/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((90019089081/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (75904862427/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((75904862427/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (206667/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((206667/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2940089787/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2940089787/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (78401261997/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-78401261997/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (31579960833/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-31579960833/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (60153063927/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-60153063927/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (5764126727/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5764126727/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (122747/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-122747/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (454203/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-454203/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (360909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-360909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (219702912389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-219702912389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (68669239281/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-68669239281/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (65511666689/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-65511666689/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (43333/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-43333/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (632884307569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-632884307569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (19425570621/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-19425570621/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (58871853303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-58871853303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (143220937083/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-143220937083/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (99960837689/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-99960837689/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,9) true (112330938803/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 9 false
              [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1])] ((-112330938803/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (481021641883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-481021641883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (150215200749/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-150215200749/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (28616399803/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-28616399803/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (40052072763/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-40052072763/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (360371309773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-360371309773/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (185285140623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-185285140623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (456908561299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-456908561299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (308265066251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-308265066251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (233316421203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-233316421203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (229395855183/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-229395855183/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (542760805737/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-542760805737/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (2615661617/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-2615661617/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (1241730037/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-1241730037/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (595687/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-595687/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (2059910213/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2059910213/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (30205566801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-30205566801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (120892558509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-120892558509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (360909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-360909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (186958570517/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-186958570517/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (58871853303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-58871853303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (30205566801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-30205566801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (70454889583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-70454889583/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (87465015839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-87465015839/500000000000))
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
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(-1,[23, 56]), (1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (-1,[357, 249]), (-1,[257, 349]), (1,[237, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (-1,[578, 249]), (1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [[(-1,[135, 479]), (-1,[157, 349]), (1,[137, 459]), (-1,[357, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(-1,[356, 479]), (-1,[567, 349]), (1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(1,[235, 567]), (-1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(-1,[478, 259]), (1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(1,[247, 359]), (-1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [[(-1,[26, 137]), (1,[267, 13]), (-1,[67, 123]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 9 2 3 5 8
def clause : Clause := [[(1,[235, 689]), (-1,[358, 269]), (-1,[258, 369]), (-1,[238, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(1,[247, 489]), (-1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 5 2 7 8 9
def clause : Clause := [[(1,[278, 359]), (-1,[789, 235]), (-1,[289, 357]), (-1,[279, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨4,0,7,8,9⟩
def clause : Clause := [[(1,[47, 489]), (-1,[48, 479]), (-1,[49, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(-1,[134, 67]), (-1,[147, 36]), (1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [[(-1,[147, 568]), (1,[178, 456]), (-1,[478, 156]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 6 4 7 8 9
def clause : Clause := [[(-1,[478, 569]), (1,[789, 456]), (-1,[489, 567]), (-1,[479, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 1 6 0 3 7 9
def clause : Clause := [[(-1,[37, 169]), (-1,[379, 16]), (-1,[79, 136]), (1,[39, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(1,[135, 68]), (-1,[158, 36]), (-1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [[(-1,[47, 139]), (-1,[479, 13]), (-1,[79, 134]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 4 9 0 3 5 8
def clause : Clause := [[(-1,[35, 489]), (-1,[358, 49]), (1,[58, 349]), (-1,[38, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (-1,[479, 356]), (1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,2,5,6,8⟩
def clause : Clause := [[(1,[25, 68]), (-1,[26, 58]), (-1,[28, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨2,3,4,5,8⟩
def clause : Clause := [[(1,[234, 258]), (-1,[235, 248]), (-1,[238, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(1,[135, 369]), (-1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨4,6,7,8,9⟩
def clause : Clause := [[(1,[467, 489]), (-1,[468, 479]), (-1,[469, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(-1,[256, 578]), (-1,[257, 568]), (1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨8,2,3,5,6⟩
def clause : Clause := [[(-1,[238, 568]), (1,[258, 368]), (-1,[268, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(1,[139, 679]), (-1,[369, 179]), (-1,[379, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(-1,[478, 59]), (1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(1,[134, 68]), (-1,[148, 36]), (-1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 0 9 3 4 1 8
def clause : Clause := [[(1,[134, 89]), (-1,[148, 39]), (-1,[138, 49]), (-1,[348, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 2 3 5 7 8 9
def clause : Clause := [[(-1,[578, 239]), (-1,[789, 235]), (1,[589, 237]), (-1,[579, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (-1,[568, 24]), (-1,[68, 245]), (1,[58, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (-1,[178, 34]), (1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 3 4 0 7 8 9
def clause : Clause := [[(1,[78, 349]), (-1,[789, 34]), (-1,[89, 347]), (-1,[79, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (-1,[167, 345]), (1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(1,[467, 359]), (-1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 3 1 0 7 8 9
def clause : Clause := [[(-1,[78, 139]), (-1,[789, 13]), (1,[89, 137]), (-1,[79, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (-1,[78, 136]), (1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 3 7 2 4 5 8
def clause : Clause := [[(-1,[245, 378]), (-1,[458, 237]), (1,[258, 347]), (-1,[248, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 3 8 4 5 1 7
def clause : Clause := [[(1,[145, 378]), (-1,[157, 348]), (-1,[147, 358]), (-1,[457, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(-1,[35, 467]), (-1,[357, 46]), (-1,[57, 346]), (1,[37, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 4 6 2 3 5 7
def clause : Clause := [[(-1,[235, 467]), (-1,[357, 246]), (-1,[257, 346]), (1,[237, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 4 6 2 5 7 8
def clause : Clause := [[(-1,[257, 468]), (-1,[578, 246]), (1,[278, 456]), (-1,[258, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C219

namespace C220
def rel : Relation := Relation.six 4 7 0 3 1 6
def clause : Clause := [[(1,[13, 467]), (-1,[136, 47]), (-1,[16, 347]), (-1,[36, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C220

namespace C221
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(-1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C221

namespace C222
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C222

namespace C223
def rel : Relation := Relation.six 4 7 0 1 6 8
def clause : Clause := [[(-1,[16, 478]), (-1,[168, 47]), (-1,[68, 147]), (1,[18, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C223

namespace C224
def rel : Relation := Relation.six 4 7 2 3 1 6
def clause : Clause := [[(1,[123, 467]), (-1,[136, 247]), (-1,[126, 347]), (-1,[236, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C224

namespace C225
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(1,[135, 467]), (-1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C225

namespace C226
def rel : Relation := Relation.six 4 7 3 5 6 8
def clause : Clause := [[(-1,[356, 478]), (1,[568, 347]), (-1,[368, 457]), (-1,[358, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C226

namespace C227
def rel : Relation := Relation.six 4 7 3 5 6 9
def clause : Clause := [[(-1,[356, 479]), (-1,[569, 347]), (-1,[369, 457]), (1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C227

namespace C228
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(-1,[156, 479]), (-1,[169, 457]), (1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C228

namespace C229
def rel : Relation := Relation.six 4 7 5 6 8 9
def clause : Clause := [[(-1,[568, 479]), (-1,[689, 457]), (1,[589, 467]), (-1,[569, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C229

namespace C230
def rel : Relation := Relation.six 4 8 0 3 5 7
def clause : Clause := [[(1,[35, 478]), (-1,[357, 48]), (-1,[57, 348]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C230

namespace C231
def rel : Relation := Relation.six 4 8 2 3 5 7
def clause : Clause := [[(1,[235, 478]), (-1,[357, 248]), (-1,[257, 348]), (-1,[237, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C231

namespace C232
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C232

namespace C233
def rel : Relation := Relation.six 4 8 3 5 6 7
def clause : Clause := [[(1,[356, 478]), (-1,[567, 348]), (-1,[367, 458]), (-1,[357, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C233

namespace C234
def rel : Relation := Relation.six 4 8 5 1 6 9
def clause : Clause := [[(1,[156, 489]), (-1,[169, 458]), (-1,[569, 148]), (1,[159, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C234

namespace C235
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C235

namespace C236
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (-1,[357, 49]), (-1,[57, 349]), (1,[37, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C236

namespace C237
def rel : Relation := Relation.six 4 9 0 3 1 7
def clause : Clause := [[(-1,[13, 479]), (1,[137, 49]), (-1,[17, 349]), (-1,[37, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C237

namespace C238
def rel : Relation := Relation.six 4 9 0 3 7 8
def clause : Clause := [[(-1,[37, 489]), (-1,[378, 49]), (1,[78, 349]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C238

namespace C239
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (-1,[578, 49]), (1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C239

namespace C240
def rel : Relation := Relation.six 4 9 2 3 5 1
def clause : Clause := [[(-1,[235, 149]), (1,[135, 249]), (-1,[125, 349]), (-1,[123, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C240

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause, C220.clause, C221.clause, C222.clause, C223.clause, C224.clause, C225.clause, C226.clause, C227.clause, C228.clause, C229.clause, C230.clause, C231.clause, C232.clause, C233.clause, C234.clause, C235.clause, C236.clause, C237.clause, C238.clause, C239.clause, C240.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C104.terms (by
      have h := p.upper_area.2
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel false (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel false (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel false (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel true (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel false (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel true (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel true (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel true (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel true (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel true (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel false (by decide) (by decide +kernel)),
    (by rw [← C220.index_eq]; exact equation_clause hs C220.rel true (by decide) (by decide +kernel)),
    (by rw [← C221.index_eq]; exact equation_clause hs C221.rel false (by decide) (by decide +kernel)),
    (by rw [← C222.index_eq]; exact equation_clause hs C222.rel true (by decide) (by decide +kernel)),
    (by rw [← C223.index_eq]; exact equation_clause hs C223.rel true (by decide) (by decide +kernel)),
    (by rw [← C224.index_eq]; exact equation_clause hs C224.rel true (by decide) (by decide +kernel)),
    (by rw [← C225.index_eq]; exact equation_clause hs C225.rel true (by decide) (by decide +kernel)),
    (by rw [← C226.index_eq]; exact equation_clause hs C226.rel false (by decide) (by decide +kernel)),
    (by rw [← C227.index_eq]; exact equation_clause hs C227.rel false (by decide) (by decide +kernel)),
    (by rw [← C228.index_eq]; exact equation_clause hs C228.rel false (by decide) (by decide +kernel)),
    (by rw [← C229.index_eq]; exact equation_clause hs C229.rel false (by decide) (by decide +kernel)),
    (by rw [← C230.index_eq]; exact equation_clause hs C230.rel false (by decide) (by decide +kernel)),
    (by rw [← C231.index_eq]; exact equation_clause hs C231.rel false (by decide) (by decide +kernel)),
    (by rw [← C232.index_eq]; exact equation_clause hs C232.rel false (by decide) (by decide +kernel)),
    (by rw [← C233.index_eq]; exact equation_clause hs C233.rel false (by decide) (by decide +kernel)),
    (by rw [← C234.index_eq]; exact equation_clause hs C234.rel false (by decide) (by decide +kernel)),
    (by rw [← C235.index_eq]; exact equation_clause hs C235.rel false (by decide) (by decide +kernel)),
    (by rw [← C236.index_eq]; exact equation_clause hs C236.rel true (by decide) (by decide +kernel)),
    (by rw [← C237.index_eq]; exact equation_clause hs C237.rel true (by decide) (by decide +kernel)),
    (by rw [← C238.index_eq]; exact equation_clause hs C238.rel false (by decide) (by decide +kernel)),
    (by rw [← C239.index_eq]; exact equation_clause hs C239.rel true (by decide) (by decide +kernel)),
    (by rw [← C240.index_eq]; exact equation_clause hs C240.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 78, 47], ⟨13, true, (14549/31250)⟩⟩, ⟨.polynomial 1, [80, 79, 40], ⟨15, true, (92879/200000)⟩⟩, ⟨.polynomial 2, [75, 67, 51], ⟨235, true, (98853/200000)⟩⟩, ⟨.polynomial 3, [77, 65, 50], ⟨123, true, (426277/1000000)⟩⟩, ⟨.polynomial 4, [18, 69, 48], ⟨247, false, (10237/25000)⟩⟩, ⟨.polynomial 5, [9, 49, 45], ⟨579, false, (7973/40000)⟩⟩, ⟨.polynomial 6, [99, 85, 96, 91, 35], ⟨25, true, (4209/20000)⟩⟩, ⟨.polynomial 7, [89, 85, 88, 86, 31], ⟨46, true, (4499/25000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (4499/25000)⟩, ⟨25, true, (4209/20000)⟩, ⟨579, false, (7973/40000)⟩, ⟨247, false, (10237/25000)⟩, ⟨123, true, (426277/1000000)⟩, ⟨235, true, (98853/200000)⟩, ⟨15, true, (92879/200000)⟩, ⟨13, true, (14549/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 66, 76, 68, 21], ⟨126, true, (119941/1000000)⟩⟩, ⟨.polynomial 9, [94, 62, 92, 65, 41], ⟨358, true, (9361/62500)⟩⟩, ⟨.polynomial 10, [9, 0, 93, 61, 41], ⟨138, true, (189849/1000000)⟩⟩, ⟨.polynomial 11, [83, 63, 82, 64, 30], ⟨389, true, (35589/200000)⟩⟩, ⟨.polynomial 12, [87, 55, 82, 65, 22], ⟨248, true, (3134/15625)⟩⟩, ⟨.polynomial 13, [83, 53, 80, 57, 17], ⟨247, true, (131053/500000)⟩⟩, ⟨.polynomial 14, [69, 57, 67, 60, 24], ⟨148, true, (67121/250000)⟩⟩, ⟨.polynomial 15, [69, 58, 68, 60, 25], ⟨468, true, (104029/500000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (104029/500000)⟩, ⟨148, true, (67121/250000)⟩, ⟨247, true, (131053/500000)⟩, ⟨248, true, (3134/15625)⟩, ⟨389, true, (35589/200000)⟩, ⟨138, true, (189849/1000000)⟩, ⟨358, true, (9361/62500)⟩, ⟨126, true, (119941/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 56, 68, 60, 20], ⟨347, true, (147887/1000000)⟩⟩, ⟨.polynomial 17, [70, 59, 69, 60, 27], ⟨489, true, (60043/250000)⟩⟩, ⟨.polynomial 18, [11, 67, 103, 83, 36], ⟨57, true, (123847/1000000)⟩⟩, ⟨.polynomial 19, [85, 68, 84, 70, 37], ⟨157, true, (175711/1000000)⟩⟩, ⟨.polynomial 20, [85, 68, 83, 69, 38], ⟨579, true, (31229/250000)⟩⟩, ⟨.polynomial 21, [12, 10, 82, 68, 38], ⟨168, true, (125271/1000000)⟩⟩, ⟨.polynomial 22, [73, 55, 69, 59, 25], ⟨139, true, (210597/1000000)⟩⟩, ⟨.polynomial 23, [61, 56, 60, 1, 26], ⟨189, true, (162971/1000000)⟩⟩]
def state2 : List Endpoint := [⟨189, true, (162971/1000000)⟩, ⟨139, true, (210597/1000000)⟩, ⟨168, true, (125271/1000000)⟩, ⟨579, true, (31229/250000)⟩, ⟨157, true, (175711/1000000)⟩, ⟨57, true, (123847/1000000)⟩, ⟨489, true, (60043/250000)⟩, ⟨347, true, (147887/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 57, 65, 61, 25], ⟨149, true, (143497/1000000)⟩⟩, ⟨.polynomial 25, [72, 105, 58, 111, 2, 17, 51], ⟨369, true, (177539/1000000)⟩⟩, ⟨.polynomial 26, [0, 19, 84, 111, 97, 105, 48], ⟨236, true, (242057/1000000)⟩⟩, ⟨.polynomial 26, [1, 20, 85, 112, 98, 106, 43], ⟨59, true, (39973/100000)⟩⟩, ⟨.polynomial 27, [61, 21, 86, 26, 88, 107, 50], ⟨126, true, (30347/250000)⟩⟩, ⟨.polynomial 28, [76, 1, 62, 114, 6, 108, 53], ⟨369, true, (10201/50000)⟩⟩, ⟨.polynomial 29, [115, 88, 80, 117, 109, 101, 59], ⟨259, true, (226481/500000)⟩⟩, ⟨.polynomial 30, [86, 89, 78, 98, 85, 91, 46], ⟨146, true, (222409/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (222409/1000000)⟩, ⟨259, true, (226481/500000)⟩, ⟨369, true, (10201/50000)⟩, ⟨126, true, (30347/250000)⟩, ⟨59, true, (39973/100000)⟩, ⟨236, true, (242057/1000000)⟩, ⟨369, true, (177539/1000000)⟩, ⟨149, true, (143497/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [25, 79, 111, 28, 122, 83, 62], ⟨256, true, (3251/15625)⟩⟩, ⟨.polynomial 32, [123, 10, 91, 32, 120, 80, 50], ⟨69, true, (60811/500000)⟩⟩, ⟨.polynomial 33, [102, 11, 92, 89, 101, 81, 51], ⟨469, true, (3763/12500)⟩⟩, ⟨.polynomial 34, [2, 12, 93, 86, 4, 82, 52], ⟨569, true, (252149/1000000)⟩⟩, ⟨.polynomial 35, [95, 13, 93, 83, 94, 25, 53], ⟨689, true, (11693/50000)⟩⟩, ⟨.polynomial 36, [88, 77, 74, 20, 14, 81, 44], ⟨147, true, (143513/1000000)⟩⟩, ⟨.polynomial 37, [35, 78, 87, 105, 103, 90, 42], ⟨237, true, (199007/500000)⟩⟩, ⟨.polynomial 38, [104, 21, 73, 106, 103, 79, 43], ⟨278, true, (346731/1000000)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (346731/1000000)⟩, ⟨237, true, (199007/500000)⟩, ⟨147, true, (143513/1000000)⟩, ⟨689, true, (11693/50000)⟩, ⟨569, true, (252149/1000000)⟩, ⟨469, true, (3763/12500)⟩, ⟨69, true, (60811/500000)⟩, ⟨256, true, (3251/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [91, 80, 20, 92, 89, 15, 44], ⟨137, true, (20461/50000)⟩⟩, ⟨.polynomial 40, [91, 81, 77, 93, 90, 6, 45], ⟨367, true, (144167/500000)⟩⟩, ⟨.polynomial 41, [78, 24, 76, 7, 77, 82, 46], ⟨678, true, (225237/1000000)⟩⟩, ⟨.polynomial 42, [26, 80, 83, 94, 95, 23, 49], ⟨379, true, (332189/1000000)⟩⟩, ⟨.polynomial 43, [87, 3, 34, 6, 97, 24, 54], ⟨178, true, (272819/1000000)⟩⟩, ⟨.polynomial 44, [6, 110, 94], ⟨235, true, (292007/500000)⟩⟩, ⟨.polynomial 45, [19, 104, 16], ⟨239, true, (539077/1000000)⟩⟩, ⟨.polynomial 46, [33, 112, 91], ⟨245, true, (224053/500000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (224053/500000)⟩, ⟨239, true, (539077/1000000)⟩, ⟨235, true, (292007/500000)⟩, ⟨178, true, (272819/1000000)⟩, ⟨379, true, (332189/1000000)⟩, ⟨678, true, (225237/1000000)⟩, ⟨367, true, (144167/500000)⟩, ⟨137, true, (20461/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨245, true, (224053/500000)⟩, ⟨239, true, (539077/1000000)⟩, ⟨235, true, (292007/500000)⟩, ⟨178, true, (272819/1000000)⟩, ⟨379, true, (332189/1000000)⟩, ⟨678, true, (225237/1000000)⟩, ⟨367, true, (144167/500000)⟩, ⟨137, true, (20461/50000)⟩, ⟨278, true, (346731/1000000)⟩, ⟨237, true, (199007/500000)⟩, ⟨147, true, (143513/1000000)⟩, ⟨689, true, (11693/50000)⟩, ⟨569, true, (252149/1000000)⟩, ⟨469, true, (3763/12500)⟩, ⟨69, true, (60811/500000)⟩, ⟨256, true, (3251/15625)⟩, ⟨146, true, (222409/1000000)⟩, ⟨369, true, (10201/50000)⟩, ⟨126, true, (30347/250000)⟩, ⟨189, true, (162971/1000000)⟩, ⟨139, true, (210597/1000000)⟩, ⟨579, true, (31229/250000)⟩, ⟨157, true, (175711/1000000)⟩, ⟨57, true, (123847/1000000)⟩, ⟨347, true, (147887/1000000)⟩, ⟨468, true, (104029/500000)⟩, ⟨148, true, (67121/250000)⟩, ⟨247, true, (131053/500000)⟩, ⟨248, true, (3134/15625)⟩, ⟨389, true, (35589/200000)⟩, ⟨138, true, (189849/1000000)⟩, ⟨358, true, (9361/62500)⟩, ⟨25, true, (4209/20000)⟩, ⟨579, false, (7973/40000)⟩, ⟨247, false, (10237/25000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨135, false, (206667/250000)⟩, ⟨345, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (60153063927/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (360909/500000)⟩, ⟨349, true, (219702912389/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨345, true, (43333/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨128, true, (143220937083/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨249, true, (28616399803/40000000000)⟩, ⟨246, true, (40052072763/125000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (542760805737/1000000000000)⟩, ⟨16, true, (2615661617/20000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (1241730037/2000000000)⟩, ⟨14, true, (595687/1000000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨36, true, (120892558509/500000000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨27, true, (70454889583/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 91, 92, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 113, 114, 115, 116, 117, 120, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [87, 34, 10], ⟨127, true, (18191/40000)⟩⟩, ⟨.polynomial 48, [16, 80, 13], ⟨259, true, (553213/1000000)⟩⟩, ⟨.polynomial 49, [85, 10, 66], ⟨258, true, (532731/1000000)⟩⟩, ⟨.polynomial 50, [86, 1, 36], ⟨279, true, (55861/125000)⟩⟩, ⟨.polynomial 51, [84, 83, 15], ⟨289, true, (637669/1000000)⟩⟩, ⟨.polynomial 52, [77, 11, 70], ⟨356, true, (237167/500000)⟩⟩, ⟨.polynomial 53, [78, 10, 27], ⟨359, true, (110021/200000)⟩⟩, ⟨.polynomial 54, [77, 17, 29], ⟨145, true, (6441/15625)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (6441/15625)⟩, ⟨359, true, (110021/200000)⟩, ⟨356, true, (237167/500000)⟩, ⟨289, true, (637669/1000000)⟩, ⟨279, true, (55861/125000)⟩, ⟨258, true, (532731/1000000)⟩, ⟨259, true, (553213/1000000)⟩, ⟨127, true, (18191/40000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [30, 72, 11], ⟨158, true, (54153/100000)⟩⟩, ⟨.polynomial 56, [74, 73, 14], ⟨568, true, (411237/1000000)⟩⟩, ⟨.polynomial 57, [12, 58], ⟨234, true, (7627/31250)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (9184/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [68, 79, 103, 104, 113, 95, 11], ⟨267, true, (16739/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [67, 25, 27, 105, 118, 15, 14], ⟨236, true, (259663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [65, 86, 97, 23, 118, 112, 72], ⟨47, false, (386827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 87, 98, 24, 117, 111, 107], ⟨67, true, (22553/200000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (22553/200000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨236, true, (259663/1000000)⟩, ⟨267, true, (16739/100000)⟩, ⟨134, false, (9184/15625)⟩, ⟨234, true, (7627/31250)⟩, ⟨568, true, (411237/1000000)⟩, ⟨158, true, (54153/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [67, 88, 99, 25, 5, 64], ⟨247, false, (101211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [68, 89, 100, 26, 105, 62], ⟨278, false, (57103/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [69, 90, 101, 27, 16, 11], ⟨579, true, (14657/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,8, true⟩, [70, 91, 102, 28, 101, 49, 55], ⟨178, false, (112769/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [71, 92, 103, 29, 101, 40, 86], ⟨179, true, (111909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [71, 92, 39, 7, 48, 45, 31], ⟨467, true, (32511/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [72, 93, 40, 8, 20, 15, 88], ⟨569, true, (254903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 94, 41, 9, 19, 27, 2], ⟨679, true, (25909/125000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (25909/125000)⟩, ⟨569, true, (254903/1000000)⟩, ⟨467, true, (32511/200000)⟩, ⟨179, true, (111909/1000000)⟩, ⟨178, false, (112769/250000)⟩, ⟨579, true, (14657/100000)⟩, ⟨278, false, (57103/100000)⟩, ⟨247, false, (101211/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [74, 95, 42, 10, 19, 53, 43], ⟨689, true, (119343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 38, 104, 111, 128, 119, 114], ⟨16, true, (73263/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 48, 33, 98, 101, 95, 52], ⟨478, true, (112741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [67, 49, 37, 97, 102, 58, 57], ⟨378, true, (129047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [66, 9, 96, 98, 132, 60, 127], ⟨27, true, (161871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [67, 10, 97, 99, 29, 114], ⟨247, true, (14041/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [68, 11, 98, 100, 58, 27, 25], ⟨278, true, (386237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [69, 12, 99, 101, 108, 104, 51], ⟨137, true, (45323/100000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (45323/100000)⟩, ⟨278, true, (386237/1000000)⟩, ⟨247, true, (14041/50000)⟩, ⟨27, true, (161871/1000000)⟩, ⟨378, true, (129047/1000000)⟩, ⟨478, true, (112741/1000000)⟩, ⟨16, true, (73263/500000)⟩, ⟨689, true, (119343/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨137, true, (45323/100000)⟩, ⟨278, true, (386237/1000000)⟩, ⟨247, true, (14041/50000)⟩, ⟨27, true, (161871/1000000)⟩, ⟨378, true, (129047/1000000)⟩, ⟨478, true, (112741/1000000)⟩, ⟨16, true, (73263/500000)⟩, ⟨689, true, (119343/500000)⟩, ⟨679, true, (25909/125000)⟩, ⟨569, true, (254903/1000000)⟩, ⟨467, true, (32511/200000)⟩, ⟨179, true, (111909/1000000)⟩, ⟨178, false, (112769/250000)⟩, ⟨579, true, (14657/100000)⟩, ⟨278, false, (57103/100000)⟩, ⟨247, false, (101211/250000)⟩, ⟨67, true, (22553/200000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨236, true, (259663/1000000)⟩, ⟨267, true, (16739/100000)⟩, ⟨134, false, (9184/15625)⟩, ⟨568, true, (411237/1000000)⟩, ⟨158, true, (54153/100000)⟩, ⟨145, true, (6441/15625)⟩, ⟨356, true, (237167/500000)⟩, ⟨235, true, (292007/500000)⟩, ⟨379, true, (332189/1000000)⟩, ⟨69, true, (60811/500000)⟩, ⟨256, true, (3251/15625)⟩, ⟨146, true, (222409/1000000)⟩, ⟨369, true, (10201/50000)⟩, ⟨126, true, (30347/250000)⟩, ⟨189, true, (162971/1000000)⟩, ⟨157, true, (175711/1000000)⟩, ⟨57, true, (123847/1000000)⟩, ⟨468, true, (104029/500000)⟩, ⟨148, true, (67121/250000)⟩, ⟨25, true, (4209/20000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨345, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (60153063927/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (219702912389/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨345, true, (43333/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨249, true, (28616399803/40000000000)⟩, ⟨246, true, (40052072763/125000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (542760805737/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (1241730037/2000000000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨36, true, (120892558509/500000000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 34, 36, 46, 47, 48, 49, 50, 51, 54, 55, 57, 58, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [41, 13, 70, 72, 77, 24, 30], ⟨367, true, (161129/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [42, 14, 71, 73, 37, 23, 33], ⟨178, true, (294473/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [43, 15, 72, 74, 37, 23, 9], ⟨678, true, (33061/125000)⟩⟩, ⟨.polynomial 0, [97, 9, 76], ⟨13, true, (481311/1000000)⟩⟩, ⟨.polynomial 1, [95, 10, 73], ⟨15, true, (240069/500000)⟩⟩, ⟨.polynomial 59, [96, 32, 14], ⟨59, true, (18781/40000)⟩⟩, ⟨.polynomial 60, [22, 33, 14], ⟨79, true, (441659/1000000)⟩⟩, ⟨.polynomial 3, [25, 38, 80], ⟨123, true, (474051/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (474051/1000000)⟩, ⟨79, true, (441659/1000000)⟩, ⟨59, true, (18781/40000)⟩, ⟨15, true, (240069/500000)⟩, ⟨13, true, (481311/1000000)⟩, ⟨678, true, (33061/125000)⟩, ⟨178, true, (294473/1000000)⟩, ⟨367, true, (161129/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [26, 88, 38], ⟨239, true, (556683/1000000)⟩⟩, ⟨.polynomial 4, [11, 92, 81], ⟨245, true, (23341/50000)⟩⟩, ⟨.polynomial 62, [93, 11, 76], ⟨258, true, (572237/1000000)⟩⟩, ⟨.polynomial 63, [39, 91, 20], ⟨259, true, (555967/1000000)⟩⟩, ⟨.polynomial 64, [31, 92, 20], ⟨279, true, (233831/500000)⟩⟩, ⟨.polynomial 65, [87, 13, 46], ⟨135, true, (721941/1000000)⟩⟩, ⟨.polynomial 66, [88, 13, 81], ⟨356, true, (254129/500000)⟩⟩, ⟨.polynomial 67, [89, 41, 28], ⟨359, true, (571759/1000000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (571759/1000000)⟩, ⟨356, true, (254129/500000)⟩, ⟨135, true, (721941/1000000)⟩, ⟨279, true, (233831/500000)⟩, ⟨259, true, (555967/1000000)⟩, ⟨258, true, (572237/1000000)⟩, ⟨245, true, (23341/50000)⟩, ⟨239, true, (556683/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [88, 26, 83], ⟨456, true, (69711/200000)⟩⟩, ⟨.polynomial 5, [89, 87, 30], ⟨459, true, (33257/100000)⟩⟩, ⟨.polynomial 69, [51, 84, 16], ⟨158, true, (35199/62500)⟩⟩, ⟨.polynomial 70, [72, 39, 11, 98, 5], ⟨234, false, (114037/250000)⟩⟩, ⟨.polynomial 71, [45, 96, 108, 99, 65], ⟨234, true, (25319/100000)⟩⟩, ⟨.polynomial 72, [13, 97, 109, 99, 1], ⟨138, true, (101751/500000)⟩⟩, ⟨.polynomial 11, [110, 97, 13, 98, 2], ⟨389, true, (203083/1000000)⟩⟩, ⟨.polynomial 73, [102, 1, 99, 9, 43], ⟨358, true, (174239/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (174239/1000000)⟩, ⟨389, true, (203083/1000000)⟩, ⟨138, true, (101751/500000)⟩, ⟨234, true, (25319/100000)⟩, ⟨234, false, (114037/250000)⟩, ⟨158, true, (35199/62500)⟩, ⟨459, true, (33257/100000)⟩, ⟨456, true, (69711/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [3, 95, 14, 100, 70], ⟨248, true, (240709/1000000)⟩⟩, ⟨.polynomial 14, [103, 96, 101, 48, 71], ⟨148, true, (313023/1000000)⟩⟩, ⟨.polynomial 15, [103, 97, 102, 9, 72], ⟨468, true, (231311/1000000)⟩⟩, ⟨.polynomial 17, [103, 9, 102, 98, 73], ⟨489, true, (258081/1000000)⟩⟩, ⟨.polynomial 19, [112, 102, 111, 14, 81], ⟨157, true, (10983/62500)⟩⟩, ⟨.polynomial 74, [57, 103, 112, 14, 82], ⟨567, true, (2379/25000)⟩⟩, ⟨.polynomial 20, [113, 14, 18, 104, 83], ⟨579, true, (149813/1000000)⟩⟩, ⟨.polynomial 75, [17, 102, 7, 54, 70], ⟨345, true, (23091/125000)⟩⟩]
def state13 : List Endpoint := [⟨345, true, (23091/125000)⟩, ⟨579, true, (149813/1000000)⟩, ⟨567, true, (2379/25000)⟩, ⟨157, true, (10983/62500)⟩, ⟨489, true, (258081/1000000)⟩, ⟨468, true, (231311/1000000)⟩, ⟨148, true, (313023/1000000)⟩, ⟨248, true, (240709/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [38, 10, 122, 105, 95], ⟨168, true, (132229/1000000)⟩⟩, ⟨.polynomial 22, [19, 98, 106, 101, 73], ⟨139, true, (210629/1000000)⟩⟩, ⟨.polynomial 77, [57, 99, 63, 102, 74], ⟨149, true, (82013/500000)⟩⟩, ⟨.polynomial 23, [16, 100, 103, 2, 75], ⟨189, true, (35947/200000)⟩⟩, ⟨.polynomial 26, [66, 73, 116, 131, 27, 127, 92], ⟨236, true, (53303/200000)⟩⟩, ⟨.polynomial 27, [102, 74, 117, 32, 119, 128, 93], ⟨126, true, (123799/1000000)⟩⟩, ⟨.polynomial 28, [111, 32, 103, 133, 4, 129, 96], ⟨369, true, (42943/200000)⟩⟩, ⟨.polynomial 78, [64, 45, 25, 138, 31, 130, 87], ⟨36, true, (52657/200000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (52657/200000)⟩, ⟨369, true, (42943/200000)⟩, ⟨126, true, (123799/1000000)⟩, ⟨236, true, (53303/200000)⟩, ⟨189, true, (35947/200000)⟩, ⟨149, true, (82013/500000)⟩, ⟨139, true, (210629/1000000)⟩, ⟨168, true, (132229/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨36, true, (52657/200000)⟩, ⟨369, true, (42943/200000)⟩, ⟨126, true, (123799/1000000)⟩, ⟨236, true, (53303/200000)⟩, ⟨189, true, (35947/200000)⟩, ⟨149, true, (82013/500000)⟩, ⟨139, true, (210629/1000000)⟩, ⟨345, true, (23091/125000)⟩, ⟨579, true, (149813/1000000)⟩, ⟨567, true, (2379/25000)⟩, ⟨157, true, (10983/62500)⟩, ⟨489, true, (258081/1000000)⟩, ⟨468, true, (231311/1000000)⟩, ⟨148, true, (313023/1000000)⟩, ⟨248, true, (240709/1000000)⟩, ⟨358, true, (174239/1000000)⟩, ⟨389, true, (203083/1000000)⟩, ⟨138, true, (101751/500000)⟩, ⟨359, true, (571759/1000000)⟩, ⟨135, true, (721941/1000000)⟩, ⟨279, true, (233831/500000)⟩, ⟨259, true, (555967/1000000)⟩, ⟨258, true, (572237/1000000)⟩, ⟨245, true, (23341/50000)⟩, ⟨123, true, (474051/1000000)⟩, ⟨79, true, (441659/1000000)⟩, ⟨59, true, (18781/40000)⟩, ⟨13, true, (481311/1000000)⟩, ⟨678, true, (33061/125000)⟩, ⟨367, true, (161129/500000)⟩, ⟨137, true, (45323/100000)⟩, ⟨27, true, (161871/1000000)⟩, ⟨378, true, (129047/1000000)⟩, ⟨478, true, (112741/1000000)⟩, ⟨16, true, (73263/500000)⟩, ⟨679, true, (25909/125000)⟩, ⟨179, true, (111909/1000000)⟩, ⟨178, false, (112769/250000)⟩, ⟨278, false, (57103/100000)⟩, ⟨247, false, (101211/250000)⟩, ⟨67, true, (22553/200000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨134, false, (9184/15625)⟩, ⟨145, true, (6441/15625)⟩, ⟨235, true, (292007/500000)⟩, ⟨57, true, (123847/1000000)⟩, ⟨25, true, (4209/20000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨345, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (219702912389/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨249, true, (28616399803/40000000000)⟩, ⟨246, true, (40052072763/125000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (1241730037/2000000000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 39, 40, 43, 44, 45, 46, 48, 51, 52, 54, 55, 56, 57, 60, 63, 65, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [23, 34, 43, 102, 92, 95, 57], ⟨46, true, (23247/100000)⟩⟩, ⟨.polynomial 80, [34, 22, 12, 89, 77, 23, 60], ⟨789, true, (29367/125000)⟩⟩, ⟨.polynomial 81, [78, 100, 27, 9, 98, 82, 55], ⟨47, true, (294911/1000000)⟩⟩, ⟨.polynomial 82, [79, 47, 23, 10, 93, 83, 56], ⟨247, true, (148013/500000)⟩⟩, ⟨.polynomial 83, [40, 11, 80, 23, 9, 84, 57], ⟨147, true, (73613/500000)⟩⟩, ⟨.polynomial 31, [51, 84, 100, 29, 107, 24, 77], ⟨256, true, (215399/1000000)⟩⟩, ⟨.polynomial 84, [108, 36, 46, 30, 37, 85, 78], ⟨267, true, (36447/200000)⟩⟩, ⟨.polynomial 32, [109, 13, 92, 34, 107, 86, 68], ⟨69, true, (124039/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (124039/1000000)⟩, ⟨267, true, (36447/200000)⟩, ⟨256, true, (215399/1000000)⟩, ⟨147, true, (73613/500000)⟩, ⟨247, true, (148013/500000)⟩, ⟨47, true, (294911/1000000)⟩, ⟨789, true, (29367/125000)⟩, ⟨46, true, (23247/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [99, 14, 93, 92, 98, 87, 69], ⟨469, true, (301057/1000000)⟩⟩, ⟨.polynomial 34, [3, 15, 94, 28, 30, 88, 70], ⟨569, true, (270503/1000000)⟩⟩, ⟨.polynomial 85, [54, 5, 90, 102, 98, 94, 62], ⟨237, true, (423931/1000000)⟩⟩, ⟨.polynomial 86, [55, 24, 26, 103, 104, 54, 53], ⟨258, true, (294949/500000)⟩⟩, ⟨.polynomial 87, [1, 25, 44, 104, 105, 7, 54], ⟨278, true, (407301/1000000)⟩⟩, ⟨.polynomial 88, [32, 46, 30, 91, 28, 8, 61], ⟨347, true, (167453/1000000)⟩⟩, ⟨.polynomial 89, [27, 94, 31, 92, 96, 24, 56], ⟨578, true, (10953/100000)⟩⟩, ⟨.polynomial 90, [113, 89, 33, 49, 41, 94, 85], ⟨156, true, (130121/500000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (130121/500000)⟩, ⟨578, true, (10953/100000)⟩, ⟨347, true, (167453/1000000)⟩, ⟨278, true, (407301/1000000)⟩, ⟨258, true, (294949/500000)⟩, ⟨237, true, (423931/1000000)⟩, ⟨569, true, (270503/1000000)⟩, ⟨469, true, (301057/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [31, 18, 4, 95, 109, 0, 78], ⟨168, true, (143749/1000000)⟩⟩, ⟨.polynomial 43, [94, 47, 32, 12, 99, 27, 54], ⟨345, true, (11659/62500)⟩⟩, ⟨.polynomial 43, [95, 48, 33, 13, 100, 28, 73], ⟨178, true, (75621/250000)⟩⟩, ⟨.polynomial 92, [34, 104, 7, 20, 112, 9, 81], ⟨689, true, (30001/125000)⟩⟩, ⟨.polynomial 93, [2, 56, 39, 96, 104, 28, 72], ⟨379, true, (174963/500000)⟩⟩, ⟨.polynomial 94, [21, 55, 100], ⟨13, true, (502811/1000000)⟩⟩, ⟨.polynomial 95, [22, 14, 23], ⟨39, true, (602039/1000000)⟩⟩, ⟨.polynomial 96, [22, 15, 14], ⟨49, true, (328783/500000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (328783/500000)⟩, ⟨39, true, (602039/1000000)⟩, ⟨13, true, (502811/1000000)⟩, ⟨379, true, (174963/500000)⟩, ⟨689, true, (30001/125000)⟩, ⟨178, true, (75621/250000)⟩, ⟨345, true, (11659/62500)⟩, ⟨168, true, (143749/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [119, 16, 14], ⟨59, true, (243771/500000)⟩⟩, ⟨.polynomial 98, [65, 17, 60], ⟨79, true, (111019/250000)⟩⟩, ⟨.polynomial 44, [15, 114, 106], ⟨235, true, (609931/1000000)⟩⟩, ⟨.polynomial 99, [30, 29, 106], ⟨123, true, (241657/500000)⟩⟩, ⟨.polynomial 46, [24, 116, 106], ⟨245, true, (241013/500000)⟩⟩, ⟨.polynomial 48, [23, 114, 19], ⟨259, true, (289451/500000)⟩⟩, ⟨.polynomial 49, [118, 17, 15], ⟨258, true, (609831/1000000)⟩⟩, ⟨.polynomial 100, [33, 117, 14], ⟨128, true, (578357/1000000)⟩⟩]
def state18 : List Endpoint := [⟨128, true, (578357/1000000)⟩, ⟨258, true, (609831/1000000)⟩, ⟨259, true, (289451/500000)⟩, ⟨245, true, (241013/500000)⟩, ⟨123, true, (241657/500000)⟩, ⟨235, true, (609931/1000000)⟩, ⟨79, true, (111019/250000)⟩, ⟨59, true, (243771/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [25, 117, 67], ⟨279, true, (482507/1000000)⟩⟩, ⟨.polynomial 51, [119, 118, 13], ⟨289, true, (643817/1000000)⟩⟩, ⟨.polynomial 102, [114, 64, 44], ⟨135, true, (360979/500000)⟩⟩, ⟨.polynomial 52, [115, 64, 44], ⟨356, true, (255209/500000)⟩⟩, ⟨.polynomial 53, [116, 15, 44], ⟨359, true, (592739/1000000)⟩⟩, ⟨.polynomial 54, [115, 32, 47], ⟨145, true, (207977/500000)⟩⟩, ⟨.polynomial 55, [48, 23, 19], ⟨158, true, (293871/500000)⟩⟩, ⟨.polynomial 56, [48, 24, 67], ⟨568, true, (234589/500000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (234589/500000)⟩, ⟨158, true, (293871/500000)⟩, ⟨145, true, (207977/500000)⟩, ⟨359, true, (592739/1000000)⟩, ⟨356, true, (255209/500000)⟩, ⟨135, true, (360979/500000)⟩, ⟨289, true, (643817/1000000)⟩, ⟨279, true, (482507/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨568, true, (234589/500000)⟩, ⟨158, true, (293871/500000)⟩, ⟨145, true, (207977/500000)⟩, ⟨359, true, (592739/1000000)⟩, ⟨356, true, (255209/500000)⟩, ⟨135, true, (360979/500000)⟩, ⟨289, true, (643817/1000000)⟩, ⟨279, true, (482507/1000000)⟩, ⟨128, true, (578357/1000000)⟩, ⟨258, true, (609831/1000000)⟩, ⟨259, true, (289451/500000)⟩, ⟨245, true, (241013/500000)⟩, ⟨123, true, (241657/500000)⟩, ⟨235, true, (609931/1000000)⟩, ⟨79, true, (111019/250000)⟩, ⟨59, true, (243771/500000)⟩, ⟨49, true, (328783/500000)⟩, ⟨39, true, (602039/1000000)⟩, ⟨13, true, (502811/1000000)⟩, ⟨379, true, (174963/500000)⟩, ⟨345, true, (11659/62500)⟩, ⟨168, true, (143749/1000000)⟩, ⟨156, true, (130121/500000)⟩, ⟨578, true, (10953/100000)⟩, ⟨347, true, (167453/1000000)⟩, ⟨237, true, (423931/1000000)⟩, ⟨69, true, (124039/1000000)⟩, ⟨256, true, (215399/1000000)⟩, ⟨147, true, (73613/500000)⟩, ⟨47, true, (294911/1000000)⟩, ⟨789, true, (29367/125000)⟩, ⟨46, true, (23247/100000)⟩, ⟨36, true, (52657/200000)⟩, ⟨369, true, (42943/200000)⟩, ⟨126, true, (123799/1000000)⟩, ⟨189, true, (35947/200000)⟩, ⟨149, true, (82013/500000)⟩, ⟨139, true, (210629/1000000)⟩, ⟨468, true, (231311/1000000)⟩, ⟨148, true, (313023/1000000)⟩, ⟨248, true, (240709/1000000)⟩, ⟨358, true, (174239/1000000)⟩, ⟨389, true, (203083/1000000)⟩, ⟨138, true, (101751/500000)⟩, ⟨137, true, (45323/100000)⟩, ⟨27, true, (161871/1000000)⟩, ⟨16, true, (73263/500000)⟩, ⟨179, true, (111909/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨247, false, (101211/250000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨57, true, (123847/1000000)⟩, ⟨25, true, (4209/20000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (219702912389/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 29, 32, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 52, 53, 54, 55, 56, 57, 70, 71, 74, 76, 78, 79, 81, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [25, 49], ⟨234, true, (256163/1000000)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (292023/500000)⟩⟩, ⟨.polynomial 104, [22], ⟨135, false, (50841/62500)⟩⟩, ⟨.polynomial 104, [8], ⟨345, false, (139021/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [81, 88, 50, 36, 33, 28, 32], ⟨467, true, (6989/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [82, 89, 51, 37, 21, 91, 41], ⟨469, true, (306061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [83, 90, 52, 38, 21, 9, 86], ⟨569, true, (274011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 91, 53, 39, 21, 26, 54], ⟨679, true, (110107/500000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (110107/500000)⟩, ⟨569, true, (274011/1000000)⟩, ⟨469, true, (306061/1000000)⟩, ⟨467, true, (6989/40000)⟩, ⟨345, false, (139021/500000)⟩, ⟨135, false, (50841/62500)⟩, ⟨134, false, (292023/500000)⟩, ⟨234, true, (256163/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [80, 30, 54, 106, 115, 21, 20], ⟨236, true, (34689/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [81, 31, 55, 107, 115, 20, 104], ⟨246, true, (20789/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [80, 3, 36, 108, 55, 103, 17], ⟨267, true, (45933/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [78, 96, 104, 36, 115, 43, 109], ⟨67, true, (115621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [79, 97, 105, 37, 11, 76], ⟨247, false, (100809/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [80, 98, 106, 38, 25, 10], ⟨137, false, (533123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [81, 99, 107, 39, 108, 19], ⟨157, true, (17573/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,6, false⟩, [82, 100, 108, 40, 42, 19], ⟨567, true, (96421/1000000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (96421/1000000)⟩, ⟨157, true, (17573/100000)⟩, ⟨137, false, (533123/1000000)⟩, ⟨247, false, (100809/250000)⟩, ⟨67, true, (115621/1000000)⟩, ⟨267, true, (45933/250000)⟩, ⟨246, true, (20789/62500)⟩, ⟨236, true, (34689/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [83, 101, 109, 41, 26, 19], ⟨579, true, (155647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,8, true⟩, [84, 102, 110, 42, 25, 60, 71], ⟨178, false, (89707/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [85, 103, 111, 43, 110, 55, 98], ⟨179, true, (111913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 53, 10, 25, 61, 54], ⟨689, true, (255591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [85, 53, 110, 11, 125, 38, 117], ⟨16, true, (147441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 6, 65, 106, 108, 103, 60], ⟨478, true, (59077/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [78, 5, 103, 105, 128, 74, 124], ⟨27, true, (81609/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [79, 6, 104, 106, 124, 123, 40], ⟨37, true, (512943/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (512943/1000000)⟩, ⟨27, true, (81609/500000)⟩, ⟨478, true, (59077/500000)⟩, ⟨16, true, (147441/1000000)⟩, ⟨689, true, (255591/1000000)⟩, ⟨179, true, (111913/1000000)⟩, ⟨178, false, (89707/200000)⟩, ⟨579, true, (155647/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [80, 7, 105, 107, 64, 33, 30], ⟨278, true, (42709/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [81, 8, 106, 108, 114, 30, 62], ⟨137, true, (23033/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [82, 9, 107, 109, 114, 30, 59], ⟨367, true, (338043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [83, 10, 108, 110, 66, 28, 62], ⟨178, true, (332049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [84, 11, 109, 111, 66, 28, 8], ⟨678, true, (294581/1000000)⟩⟩, ⟨.polynomial 105, [5, 80, 114], ⟨35, true, (72979/100000)⟩⟩, ⟨.polynomial 0, [62, 9, 114], ⟨13, true, (251863/500000)⟩⟩, ⟨.polynomial 106, [62, 57, 25], ⟨49, true, (66257/100000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (66257/100000)⟩, ⟨13, true, (251863/500000)⟩, ⟨35, true, (72979/100000)⟩, ⟨678, true, (294581/1000000)⟩, ⟨178, true, (332049/1000000)⟩, ⟨367, true, (338043/1000000)⟩, ⟨137, true, (23033/50000)⟩, ⟨278, true, (42709/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨49, true, (66257/100000)⟩, ⟨13, true, (251863/500000)⟩, ⟨35, true, (72979/100000)⟩, ⟨678, true, (294581/1000000)⟩, ⟨178, true, (332049/1000000)⟩, ⟨367, true, (338043/1000000)⟩, ⟨137, true, (23033/50000)⟩, ⟨278, true, (42709/100000)⟩, ⟨37, true, (512943/1000000)⟩, ⟨27, true, (81609/500000)⟩, ⟨478, true, (59077/500000)⟩, ⟨16, true, (147441/1000000)⟩, ⟨689, true, (255591/1000000)⟩, ⟨179, true, (111913/1000000)⟩, ⟨178, false, (89707/200000)⟩, ⟨579, true, (155647/1000000)⟩, ⟨567, true, (96421/1000000)⟩, ⟨157, true, (17573/100000)⟩, ⟨137, false, (533123/1000000)⟩, ⟨247, false, (100809/250000)⟩, ⟨67, true, (115621/1000000)⟩, ⟨267, true, (45933/250000)⟩, ⟨246, true, (20789/62500)⟩, ⟨236, true, (34689/125000)⟩, ⟨679, true, (110107/500000)⟩, ⟨569, true, (274011/1000000)⟩, ⟨469, true, (306061/1000000)⟩, ⟨467, true, (6989/40000)⟩, ⟨345, false, (139021/500000)⟩, ⟨135, false, (50841/62500)⟩, ⟨134, false, (292023/500000)⟩, ⟨128, true, (578357/1000000)⟩, ⟨245, true, (241013/500000)⟩, ⟨235, true, (609931/1000000)⟩, ⟨379, true, (174963/500000)⟩, ⟨345, true, (11659/62500)⟩, ⟨168, true, (143749/1000000)⟩, ⟨156, true, (130121/500000)⟩, ⟨578, true, (10953/100000)⟩, ⟨69, true, (124039/1000000)⟩, ⟨256, true, (215399/1000000)⟩, ⟨147, true, (73613/500000)⟩, ⟨789, true, (29367/125000)⟩, ⟨369, true, (42943/200000)⟩, ⟨126, true, (123799/1000000)⟩, ⟨139, true, (210629/1000000)⟩, ⟨148, true, (313023/1000000)⟩, ⟨358, true, (174239/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (150215200749/250000000000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 40, 43, 45, 51, 52, 53, 54, 55, 58, 59, 60, 62, 65, 66, 69, 71, 73, 80, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [94, 11, 37], ⟨15, true, (500683/1000000)⟩⟩, ⟨.polynomial 59, [95, 40, 26], ⟨59, true, (9821/20000)⟩⟩, ⟨.polynomial 60, [22, 41, 26], ⟨79, true, (229937/500000)⟩⟩, ⟨.polynomial 3, [26, 47, 84], ⟨123, true, (494311/1000000)⟩⟩, ⟨.polynomial 61, [27, 90, 47], ⟨239, true, (585227/1000000)⟩⟩, ⟨.polynomial 107, [27, 91, 31], ⟨249, true, (146337/200000)⟩⟩, ⟨.polynomial 62, [95, 13, 44], ⟨258, true, (31481/50000)⟩⟩, ⟨.polynomial 63, [47, 93, 32], ⟨259, true, (58241/100000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (58241/100000)⟩, ⟨258, true, (31481/50000)⟩, ⟨249, true, (146337/200000)⟩, ⟨239, true, (585227/1000000)⟩, ⟨123, true, (494311/1000000)⟩, ⟨79, true, (229937/500000)⟩, ⟨59, true, (9821/20000)⟩, ⟨15, true, (500683/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [29, 94, 32], ⟨279, true, (248473/500000)⟩⟩, ⟨.polynomial 108, [96, 95, 21], ⟨289, true, (3297/5000)⟩⟩, ⟨.polynomial 65, [92, 16, 27], ⟨135, true, (72939/100000)⟩⟩, ⟨.polynomial 66, [93, 16, 27], ⟨356, true, (65933/125000)⟩⟩, ⟨.polynomial 67, [94, 46, 27], ⟨359, true, (598573/1000000)⟩⟩, ⟨.polynomial 109, [93, 54, 30], ⟨145, true, (103989/250000)⟩⟩, ⟨.polynomial 68, [94, 41, 30], ⟨456, true, (182073/500000)⟩⟩, ⟨.polynomial 69, [32, 53, 19], ⟨158, true, (617309/1000000)⟩⟩]
def state25 : List Endpoint := [⟨158, true, (617309/1000000)⟩, ⟨456, true, (182073/500000)⟩, ⟨145, true, (103989/250000)⟩, ⟨359, true, (598573/1000000)⟩, ⟨356, true, (65933/125000)⟩, ⟨135, true, (72939/100000)⟩, ⟨289, true, (3297/5000)⟩, ⟨279, true, (248473/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 110, [32, 54, 19], ⟨568, true, (125133/250000)⟩⟩, ⟨.polynomial 111, [55, 32, 59], ⟨589, true, (500113/1000000)⟩⟩, ⟨.polynomial 6, [120, 112, 117, 20, 91], ⟨25, true, (212509/1000000)⟩⟩, ⟨.polynomial 71, [52, 102, 111, 54, 76], ⟨234, true, (8321/31250)⟩⟩, ⟨.polynomial 112, [16, 67, 112, 9, 84], ⟨138, true, (8797/40000)⟩⟩, ⟨.polynomial 113, [113, 8, 16, 68, 85], ⟨389, true, (9007/40000)⟩⟩, ⟨.polynomial 73, [57, 1, 105, 11, 52], ⟨358, true, (186387/1000000)⟩⟩, ⟨.polynomial 114, [3, 69, 114, 106, 53], ⟨248, true, (64369/250000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (64369/250000)⟩, ⟨358, true, (186387/1000000)⟩, ⟨389, true, (9007/40000)⟩, ⟨138, true, (8797/40000)⟩, ⟨234, true, (8321/31250)⟩, ⟨25, true, (212509/1000000)⟩, ⟨589, true, (500113/1000000)⟩, ⟨568, true, (125133/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 115, [0, 102, 18, 34, 43], ⟨489, true, (273777/1000000)⟩⟩, ⟨.polynomial 14, [110, 104, 108, 11, 53], ⟨148, true, (314429/1000000)⟩⟩, ⟨.polynomial 15, [110, 105, 109, 11, 54], ⟨468, true, (236643/1000000)⟩⟩, ⟨.polynomial 18, [8, 109, 29, 116, 91], ⟨57, true, (6259/50000)⟩⟩, ⟨.polynomial 19, [118, 110, 117, 17, 92], ⟨157, true, (176717/1000000)⟩⟩, ⟨.polynomial 74, [69, 111, 118, 17, 93], ⟨567, true, (19737/200000)⟩⟩, ⟨.polynomial 20, [119, 17, 22, 112, 94], ⟨579, true, (19611/125000)⟩⟩, ⟨.polynomial 75, [20, 110, 8, 17, 82], ⟨345, true, (19323/100000)⟩⟩]
def state27 : List Endpoint := [⟨345, true, (19323/100000)⟩, ⟨579, true, (19611/125000)⟩, ⟨567, true, (19737/200000)⟩, ⟨157, true, (176717/1000000)⟩, ⟨57, true, (6259/50000)⟩, ⟨468, true, (236643/1000000)⟩, ⟨148, true, (314429/1000000)⟩, ⟨489, true, (273777/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 116, [117, 45, 77, 73, 50], ⟨149, true, (21023/125000)⟩⟩, ⟨.polynomial 22, [22, 109, 114, 110, 85], ⟨139, true, (106277/500000)⟩⟩, ⟨.polynomial 23, [18, 110, 111, 70, 86], ⟨189, true, (98351/500000)⟩⟩, ⟨.polynomial 27, [111, 16, 121, 34, 123, 129, 102], ⟨126, true, (127261/1000000)⟩⟩, ⟨.polynomial 28, [117, 34, 112, 38, 2, 130, 105], ⟨369, true, (219527/1000000)⟩⟩, ⟨.polynomial 78, [70, 48, 26, 136, 33, 131, 96], ⟨36, true, (3407/12500)⟩⟩, ⟨.polynomial 79, [70, 49, 24, 137, 129, 132, 97], ⟨46, true, (118253/500000)⟩⟩, ⟨.polynomial 117, [23, 138, 70, 133, 32, 50, 98], ⟨68, true, (54591/200000)⟩⟩]
def state28 : List Endpoint := [⟨68, true, (54591/200000)⟩, ⟨46, true, (118253/500000)⟩, ⟨36, true, (3407/12500)⟩, ⟨369, true, (219527/1000000)⟩, ⟨126, true, (127261/1000000)⟩, ⟨189, true, (98351/500000)⟩, ⟨139, true, (106277/500000)⟩, ⟨149, true, (21023/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨68, true, (54591/200000)⟩, ⟨46, true, (118253/500000)⟩, ⟨36, true, (3407/12500)⟩, ⟨369, true, (219527/1000000)⟩, ⟨126, true, (127261/1000000)⟩, ⟨189, true, (98351/500000)⟩, ⟨139, true, (106277/500000)⟩, ⟨149, true, (21023/125000)⟩, ⟨345, true, (19323/100000)⟩, ⟨579, true, (19611/125000)⟩, ⟨567, true, (19737/200000)⟩, ⟨157, true, (176717/1000000)⟩, ⟨57, true, (6259/50000)⟩, ⟨468, true, (236643/1000000)⟩, ⟨148, true, (314429/1000000)⟩, ⟨489, true, (273777/1000000)⟩, ⟨248, true, (64369/250000)⟩, ⟨358, true, (186387/1000000)⟩, ⟨389, true, (9007/40000)⟩, ⟨138, true, (8797/40000)⟩, ⟨25, true, (212509/1000000)⟩, ⟨589, true, (500113/1000000)⟩, ⟨568, true, (125133/250000)⟩, ⟨145, true, (103989/250000)⟩, ⟨359, true, (598573/1000000)⟩, ⟨135, true, (72939/100000)⟩, ⟨289, true, (3297/5000)⟩, ⟨279, true, (248473/500000)⟩, ⟨259, true, (58241/100000)⟩, ⟨258, true, (31481/50000)⟩, ⟨249, true, (146337/200000)⟩, ⟨123, true, (494311/1000000)⟩, ⟨79, true, (229937/500000)⟩, ⟨59, true, (9821/20000)⟩, ⟨49, true, (66257/100000)⟩, ⟨13, true, (251863/500000)⟩, ⟨35, true, (72979/100000)⟩, ⟨678, true, (294581/1000000)⟩, ⟨178, true, (332049/1000000)⟩, ⟨367, true, (338043/1000000)⟩, ⟨137, true, (23033/50000)⟩, ⟨37, true, (512943/1000000)⟩, ⟨27, true, (81609/500000)⟩, ⟨478, true, (59077/500000)⟩, ⟨16, true, (147441/1000000)⟩, ⟨179, true, (111913/1000000)⟩, ⟨178, false, (89707/200000)⟩, ⟨67, true, (115621/1000000)⟩, ⟨236, true, (34689/125000)⟩, ⟨679, true, (110107/500000)⟩, ⟨135, false, (50841/62500)⟩, ⟨134, false, (292023/500000)⟩, ⟨235, true, (609931/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (30205566801/250000000000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 60, 63, 64, 69, 70, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 80, [43, 28, 15, 94, 83, 29, 66], ⟨789, true, (5133/20000)⟩⟩, ⟨.polynomial 81, [84, 37, 33, 9, 35, 88, 62], ⟨47, true, (155951/500000)⟩⟩, ⟨.polynomial 82, [85, 54, 29, 10, 32, 89, 63], ⟨247, true, (315393/1000000)⟩⟩, ⟨.polynomial 118, [2, 55, 29, 90, 30, 20, 64], ⟨278, true, (443513/1000000)⟩⟩, ⟨.polynomial 83, [49, 12, 87, 29, 11, 91, 65], ⟨147, true, (9383/62500)⟩⟩, ⟨.polynomial 31, [25, 91, 103, 36, 108, 30, 84], ⟨256, true, (109979/500000)⟩⟩, ⟨.polynomial 84, [109, 46, 53, 37, 48, 92, 85], ⟨267, true, (189667/1000000)⟩⟩, ⟨.polynomial 32, [110, 13, 98, 42, 108, 93, 75], ⟨69, true, (15971/125000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (15971/125000)⟩, ⟨267, true, (189667/1000000)⟩, ⟨256, true, (109979/500000)⟩, ⟨147, true, (9383/62500)⟩, ⟨278, true, (443513/1000000)⟩, ⟨247, true, (315393/1000000)⟩, ⟨47, true, (155951/500000)⟩, ⟨789, true, (5133/20000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [2, 14, 99, 33, 36, 94, 76], ⟨569, true, (11119/40000)⟩⟩, ⟨.polynomial 119, [31, 15, 30, 95, 0, 28, 59], ⟨689, true, (263117/1000000)⟩⟩, ⟨.polynomial 85, [62, 5, 97, 105, 104, 100, 70], ⟨237, true, (108917/250000)⟩⟩, ⟨.polynomial 120, [47, 54, 28, 9, 110, 96, 84], ⟨347, true, (35877/200000)⟩⟩, ⟨.polynomial 89, [26, 99, 31, 97, 100, 23, 63], ⟨578, true, (56613/500000)⟩⟩, ⟨.polynomial 90, [49, 94, 37, 57, 46, 99, 90], ⟨156, true, (269899/1000000)⟩⟩, ⟨.polynomial 91, [31, 18, 43, 100, 110, 0, 83], ⟨168, true, (153379/1000000)⟩⟩, ⟨.polynomial 43, [99, 55, 32, 10, 103, 26, 61], ⟨345, true, (194539/1000000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (194539/1000000)⟩, ⟨168, true, (153379/1000000)⟩, ⟨156, true, (269899/1000000)⟩, ⟨578, true, (56613/500000)⟩, ⟨347, true, (35877/200000)⟩, ⟨237, true, (108917/250000)⟩, ⟨689, true, (263117/1000000)⟩, ⟨569, true, (11119/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 121, [0, 97, 39, 19, 106, 7, 66], ⟨469, true, (78397/250000)⟩⟩, ⟨.polynomial 93, [1, 62, 42, 100, 107, 26, 77], ⟨379, true, (72211/200000)⟩⟩, ⟨.polynomial 122, [59, 30, 105], ⟨35, true, (731123/1000000)⟩⟩, ⟨.polynomial 94, [21, 63, 105], ⟨13, true, (513001/1000000)⟩⟩, ⟨.polynomial 95, [22, 12, 23], ⟨39, true, (123971/200000)⟩⟩, ⟨.polynomial 96, [22, 13, 4], ⟨49, true, (338931/500000)⟩⟩, ⟨.polynomial 97, [120, 14, 13], ⟨59, true, (498743/1000000)⟩⟩, ⟨.polynomial 98, [70, 15, 72], ⟨79, true, (463603/1000000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (463603/1000000)⟩, ⟨59, true, (498743/1000000)⟩, ⟨49, true, (338931/500000)⟩, ⟨39, true, (123971/200000)⟩, ⟨13, true, (513001/1000000)⟩, ⟨35, true, (731123/1000000)⟩, ⟨379, true, (72211/200000)⟩, ⟨469, true, (78397/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 123, [24, 16, 14], ⟨89, true, (4149/6250)⟩⟩, ⟨.polynomial 44, [14, 119, 112], ⟨235, true, (155417/250000)⟩⟩, ⟨.polynomial 99, [74, 30, 112], ⟨123, true, (497773/1000000)⟩⟩, ⟨.polynomial 46, [24, 121, 112], ⟨245, true, (501393/1000000)⟩⟩, ⟨.polynomial 124, [22, 32, 14], ⟨125, true, (308559/500000)⟩⟩, ⟨.polynomial 48, [23, 120, 20], ⟨259, true, (590933/1000000)⟩⟩, ⟨.polynomial 49, [124, 26, 17], ⟨258, true, (649739/1000000)⟩⟩, ⟨.polynomial 100, [35, 123, 16], ⟨128, true, (591449/1000000)⟩⟩]
def state32 : List Endpoint := [⟨128, true, (591449/1000000)⟩, ⟨258, true, (649739/1000000)⟩, ⟨259, true, (590933/1000000)⟩, ⟨125, true, (308559/500000)⟩, ⟨245, true, (501393/1000000)⟩, ⟨123, true, (497773/1000000)⟩, ⟨235, true, (155417/250000)⟩, ⟨89, true, (4149/6250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨128, true, (591449/1000000)⟩, ⟨258, true, (649739/1000000)⟩, ⟨259, true, (590933/1000000)⟩, ⟨125, true, (308559/500000)⟩, ⟨245, true, (501393/1000000)⟩, ⟨123, true, (497773/1000000)⟩, ⟨235, true, (155417/250000)⟩, ⟨89, true, (4149/6250)⟩, ⟨79, true, (463603/1000000)⟩, ⟨59, true, (498743/1000000)⟩, ⟨49, true, (338931/500000)⟩, ⟨39, true, (123971/200000)⟩, ⟨13, true, (513001/1000000)⟩, ⟨35, true, (731123/1000000)⟩, ⟨379, true, (72211/200000)⟩, ⟨469, true, (78397/250000)⟩, ⟨345, true, (194539/1000000)⟩, ⟨168, true, (153379/1000000)⟩, ⟨156, true, (269899/1000000)⟩, ⟨578, true, (56613/500000)⟩, ⟨347, true, (35877/200000)⟩, ⟨237, true, (108917/250000)⟩, ⟨689, true, (263117/1000000)⟩, ⟨69, true, (15971/125000)⟩, ⟨267, true, (189667/1000000)⟩, ⟨256, true, (109979/500000)⟩, ⟨147, true, (9383/62500)⟩, ⟨47, true, (155951/500000)⟩, ⟨789, true, (5133/20000)⟩, ⟨36, true, (3407/12500)⟩, ⟨369, true, (219527/1000000)⟩, ⟨126, true, (127261/1000000)⟩, ⟨189, true, (98351/500000)⟩, ⟨139, true, (106277/500000)⟩, ⟨579, true, (19611/125000)⟩, ⟨567, true, (19737/200000)⟩, ⟨157, true, (176717/1000000)⟩, ⟨468, true, (236643/1000000)⟩, ⟨148, true, (314429/1000000)⟩, ⟨248, true, (64369/250000)⟩, ⟨358, true, (186387/1000000)⟩, ⟨389, true, (9007/40000)⟩, ⟨138, true, (8797/40000)⟩, ⟨25, true, (212509/1000000)⟩, ⟨678, true, (294581/1000000)⟩, ⟨178, true, (332049/1000000)⟩, ⟨367, true, (338043/1000000)⟩, ⟨137, true, (23033/50000)⟩, ⟨16, true, (147441/1000000)⟩, ⟨179, true, (111913/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨158, false, (188068131393/250000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (19425570621/62500000000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 38, 41, 42, 43, 45, 46, 48, 49, 50, 51, 52, 69, 70, 71, 72, 76, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [89, 88, 22], ⟨289, true, (333463/500000)⟩⟩, ⟨.polynomial 102, [85, 48, 37], ⟨135, true, (730377/1000000)⟩⟩, ⟨.polynomial 52, [86, 48, 37], ⟨356, true, (8277/15625)⟩⟩, ⟨.polynomial 53, [87, 17, 37], ⟨359, true, (610943/1000000)⟩⟩, ⟨.polynomial 54, [86, 30, 40], ⟨145, true, (83969/200000)⟩⟩, ⟨.polynomial 55, [41, 24, 50], ⟨158, true, (77749/125000)⟩⟩, ⟨.polynomial 56, [41, 25, 50], ⟨568, true, (126623/250000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (116031/200000)⟩⟩]
def state33 : List Endpoint := [⟨134, false, (116031/200000)⟩, ⟨568, true, (126623/250000)⟩, ⟨158, true, (77749/125000)⟩, ⟨145, true, (83969/200000)⟩, ⟨359, true, (610943/1000000)⟩, ⟨356, true, (8277/15625)⟩, ⟨135, true, (730377/1000000)⟩, ⟨289, true, (333463/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [24], ⟨135, false, (805461/1000000)⟩⟩, ⟨.polynomial 104, [7], ⟨345, false, (269623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [86, 93, 58, 39, 37, 30, 36], ⟨467, true, (182007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [87, 94, 59, 40, 20, 7, 90], ⟨569, true, (280899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 95, 60, 41, 20, 26, 61], ⟨679, true, (56567/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 96, 61, 42, 20, 54, 45], ⟨689, true, (137579/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [85, 32, 62, 109, 116, 20, 19], ⟨236, true, (56671/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 33, 63, 110, 116, 19, 107], ⟨246, true, (337789/1000000)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (337789/1000000)⟩, ⟨236, true, (56671/200000)⟩, ⟨689, true, (137579/500000)⟩, ⟨679, true, (56567/250000)⟩, ⟨569, true, (280899/1000000)⟩, ⟨467, true, (182007/1000000)⟩, ⟨345, false, (269623/1000000)⟩, ⟨135, false, (805461/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [87, 34, 64, 111, 114, 17, 16], ⟨268, true, (321323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [83, 101, 108, 38, 60, 30], ⟨57, true, (125357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [84, 102, 109, 39, 117, 47, 113], ⟨67, true, (116853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [85, 103, 110, 40, 24, 10], ⟨137, false, (525331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [86, 104, 111, 41, 23, 18], ⟨157, true, (2797/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,6, false⟩, [87, 105, 112, 42, 46, 18], ⟨567, true, (12449/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [88, 106, 113, 43, 24, 18], ⟨579, true, (159663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,8, true⟩, [89, 107, 114, 44, 23, 65, 76], ⟨178, false, (222307/500000)⟩⟩]
def state35 : List Endpoint := [⟨178, false, (222307/500000)⟩, ⟨579, true, (159663/1000000)⟩, ⟨567, true, (12449/125000)⟩, ⟨157, true, (2797/15625)⟩, ⟨137, false, (525331/1000000)⟩, ⟨67, true, (116853/1000000)⟩, ⟨57, true, (125357/1000000)⟩, ⟨268, true, (321323/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [88, 54, 112, 9, 124, 36, 118], ⟨16, true, (29759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,5, true⟩, [87, 40, 113, 9, 91, 41, 83], ⟨356, false, (151201/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [17, 5, 73, 110, 111, 107, 64], ⟨478, true, (59283/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [18, 6, 74, 111, 67, 21], ⟨578, true, (113239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [2, 6, 74, 112, 61, 107, 106], ⟨179, true, (56343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [84, 6, 109, 111, 125, 42, 40], ⟨37, true, (519489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [85, 7, 110, 112, 69, 31, 29], ⟨278, true, (450973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [86, 8, 111, 113, 118, 29, 64], ⟨137, true, (233311/500000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (233311/500000)⟩, ⟨278, true, (450973/1000000)⟩, ⟨37, true, (519489/1000000)⟩, ⟨179, true, (56343/500000)⟩, ⟨578, true, (113239/1000000)⟩, ⟨478, true, (59283/500000)⟩, ⟨356, false, (151201/250000)⟩, ⟨16, true, (29759/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨137, true, (233311/500000)⟩, ⟨278, true, (450973/1000000)⟩, ⟨37, true, (519489/1000000)⟩, ⟨179, true, (56343/500000)⟩, ⟨578, true, (113239/1000000)⟩, ⟨478, true, (59283/500000)⟩, ⟨16, true, (29759/200000)⟩, ⟨178, false, (222307/500000)⟩, ⟨579, true, (159663/1000000)⟩, ⟨567, true, (12449/125000)⟩, ⟨157, true, (2797/15625)⟩, ⟨137, false, (525331/1000000)⟩, ⟨67, true, (116853/1000000)⟩, ⟨57, true, (125357/1000000)⟩, ⟨268, true, (321323/1000000)⟩, ⟨246, true, (337789/1000000)⟩, ⟨236, true, (56671/200000)⟩, ⟨689, true, (137579/500000)⟩, ⟨679, true, (56567/250000)⟩, ⟨569, true, (280899/1000000)⟩, ⟨467, true, (182007/1000000)⟩, ⟨345, false, (269623/1000000)⟩, ⟨135, false, (805461/1000000)⟩, ⟨134, false, (116031/200000)⟩, ⟨568, true, (126623/250000)⟩, ⟨158, true, (77749/125000)⟩, ⟨356, true, (8277/15625)⟩, ⟨125, true, (308559/500000)⟩, ⟨235, true, (155417/250000)⟩, ⟨49, true, (338931/500000)⟩, ⟨39, true, (123971/200000)⟩, ⟨379, true, (72211/200000)⟩, ⟨469, true, (78397/250000)⟩, ⟨345, true, (194539/1000000)⟩, ⟨168, true, (153379/1000000)⟩, ⟨156, true, (269899/1000000)⟩, ⟨347, true, (35877/200000)⟩, ⟨69, true, (15971/125000)⟩, ⟨267, true, (189667/1000000)⟩, ⟨256, true, (109979/500000)⟩, ⟨147, true, (9383/62500)⟩, ⟨47, true, (155951/500000)⟩, ⟨789, true, (5133/20000)⟩, ⟨36, true, (3407/12500)⟩, ⟨369, true, (219527/1000000)⟩, ⟨126, true, (127261/1000000)⟩, ⟨189, true, (98351/500000)⟩, ⟨139, true, (106277/500000)⟩, ⟨468, true, (236643/1000000)⟩, ⟨148, true, (314429/1000000)⟩, ⟨358, true, (186387/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 35, 38, 42, 43, 46, 47, 48, 49, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 69, 70, 72, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [55, 8, 80, 82, 86, 26, 44], ⟨367, true, (345701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 9, 81, 83, 50, 26, 47], ⟨178, true, (348129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [57, 10, 82, 84, 50, 26, 19], ⟨678, true, (77767/250000)⟩⟩, ⟨.polynomial 105, [5, 16, 87], ⟨35, true, (368923/500000)⟩⟩, ⟨.polynomial 0, [47, 10, 87], ⟨13, true, (102871/200000)⟩⟩, ⟨.polynomial 125, [46, 18, 87], ⟨45, true, (530259/1000000)⟩⟩, ⟨.polynomial 1, [100, 12, 41], ⟨15, true, (255847/500000)⟩⟩, ⟨.polynomial 59, [101, 44, 26], ⟨59, true, (501667/1000000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (501667/1000000)⟩, ⟨15, true, (255847/500000)⟩, ⟨45, true, (530259/1000000)⟩, ⟨13, true, (102871/200000)⟩, ⟨35, true, (368923/500000)⟩, ⟨678, true, (77767/250000)⟩, ⟨178, true, (348129/1000000)⟩, ⟨367, true, (345701/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [20, 45, 26], ⟨79, true, (470889/1000000)⟩⟩, ⟨.polynomial 3, [25, 54, 92], ⟨123, true, (7869/15625)⟩⟩, ⟨.polynomial 61, [26, 98, 54], ⟨239, true, (297941/500000)⟩⟩, ⟨.polynomial 107, [26, 99, 43], ⟨249, true, (744377/1000000)⟩⟩, ⟨.polynomial 62, [102, 13, 16], ⟨258, true, (164303/250000)⟩⟩, ⟨.polynomial 63, [52, 101, 32], ⟨259, true, (593857/1000000)⟩⟩, ⟨.polynomial 126, [59, 28, 48], ⟨128, true, (601963/1000000)⟩⟩, ⟨.polynomial 64, [53, 103, 33], ⟨279, true, (101787/200000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (101787/200000)⟩, ⟨128, true, (601963/1000000)⟩, ⟨259, true, (593857/1000000)⟩, ⟨258, true, (164303/250000)⟩, ⟨249, true, (744377/1000000)⟩, ⟨239, true, (297941/500000)⟩, ⟨123, true, (7869/15625)⟩, ⟨79, true, (470889/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [100, 16, 26], ⟨135, true, (73863/100000)⟩⟩, ⟨.polynomial 66, [101, 16, 26], ⟨356, true, (538293/1000000)⟩⟩, ⟨.polynomial 67, [102, 49, 26], ⟨359, true, (306859/500000)⟩⟩, ⟨.polynomial 109, [101, 59, 29], ⟨145, true, (52767/125000)⟩⟩, ⟨.polynomial 68, [102, 40, 29], ⟨456, true, (374599/1000000)⟩⟩, ⟨.polynomial 5, [103, 101, 29], ⟨459, true, (345663/1000000)⟩⟩, ⟨.polynomial 69, [32, 26, 20], ⟨158, true, (80047/125000)⟩⟩, ⟨.polynomial 110, [32, 27, 20], ⟨568, true, (523899/1000000)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (523899/1000000)⟩, ⟨158, true, (80047/125000)⟩, ⟨459, true, (345663/1000000)⟩, ⟨456, true, (374599/1000000)⟩, ⟨145, true, (52767/125000)⟩, ⟨359, true, (306859/500000)⟩, ⟨356, true, (538293/1000000)⟩, ⟨135, true, (73863/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 111, [28, 32, 66], ⟨589, true, (33097/62500)⟩⟩, ⟨.polynomial 6, [126, 119, 123, 21, 100], ⟨25, true, (214589/1000000)⟩⟩, ⟨.polynomial 127, [127, 76, 22, 118, 92], ⟨38, true, (6139/50000)⟩⟩, ⟨.polynomial 112, [17, 77, 119, 10, 93], ⟨138, true, (14513/62500)⟩⟩, ⟨.polynomial 113, [120, 9, 17, 78, 94], ⟨389, true, (240179/1000000)⟩⟩, ⟨.polynomial 73, [62, 1, 114, 12, 52], ⟨358, true, (49067/250000)⟩⟩, ⟨.polynomial 128, [125, 111, 24, 115, 51], ⟨48, true, (311873/1000000)⟩⟩, ⟨.polynomial 129, [0, 111, 60, 36, 83], ⟨489, true, (1131/4000)⟩⟩]
def state40 : List Endpoint := [⟨489, true, (1131/4000)⟩, ⟨48, true, (311873/1000000)⟩, ⟨358, true, (49067/250000)⟩, ⟨389, true, (240179/1000000)⟩, ⟨138, true, (14513/62500)⟩, ⟨38, true, (6139/50000)⟩, ⟨25, true, (214589/1000000)⟩, ⟨589, true, (33097/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨489, true, (1131/4000)⟩, ⟨358, true, (49067/250000)⟩, ⟨389, true, (240179/1000000)⟩, ⟨138, true, (14513/62500)⟩, ⟨38, true, (6139/50000)⟩, ⟨25, true, (214589/1000000)⟩, ⟨589, true, (33097/62500)⟩, ⟨568, true, (523899/1000000)⟩, ⟨158, true, (80047/125000)⟩, ⟨459, true, (345663/1000000)⟩, ⟨456, true, (374599/1000000)⟩, ⟨145, true, (52767/125000)⟩, ⟨359, true, (306859/500000)⟩, ⟨356, true, (538293/1000000)⟩, ⟨135, true, (73863/100000)⟩, ⟨279, true, (101787/200000)⟩, ⟨128, true, (601963/1000000)⟩, ⟨259, true, (593857/1000000)⟩, ⟨258, true, (164303/250000)⟩, ⟨249, true, (744377/1000000)⟩, ⟨123, true, (7869/15625)⟩, ⟨79, true, (470889/1000000)⟩, ⟨59, true, (501667/1000000)⟩, ⟨15, true, (255847/500000)⟩, ⟨45, true, (530259/1000000)⟩, ⟨13, true, (102871/200000)⟩, ⟨35, true, (368923/500000)⟩, ⟨678, true, (77767/250000)⟩, ⟨367, true, (345701/1000000)⟩, ⟨137, true, (233311/500000)⟩, ⟨37, true, (519489/1000000)⟩, ⟨179, true, (56343/500000)⟩, ⟨478, true, (59283/500000)⟩, ⟨16, true, (29759/200000)⟩, ⟨178, false, (222307/500000)⟩, ⟨137, false, (525331/1000000)⟩, ⟨67, true, (116853/1000000)⟩, ⟨236, true, (56671/200000)⟩, ⟨679, true, (56567/250000)⟩, ⟨345, false, (269623/1000000)⟩, ⟨135, false, (805461/1000000)⟩, ⟨134, false, (116031/200000)⟩, ⟨125, true, (308559/500000)⟩, ⟨235, true, (155417/250000)⟩, ⟨39, true, (123971/200000)⟩, ⟨379, true, (72211/200000)⟩, ⟨168, true, (153379/1000000)⟩, ⟨156, true, (269899/1000000)⟩, ⟨347, true, (35877/200000)⟩, ⟨256, true, (109979/500000)⟩, ⟨147, true, (9383/62500)⟩, ⟨139, true, (106277/500000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 43, 44, 48, 50, 53, 54, 55, 59, 60, 62, 63, 66, 67, 68, 71, 72, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 14, [87, 82, 85, 11, 39], ⟨148, true, (326379/1000000)⟩⟩, ⟨.polynomial 15, [87, 83, 86, 11, 40], ⟨468, true, (123819/500000)⟩⟩, ⟨.polynomial 18, [7, 86, 28, 92, 69], ⟨57, true, (63263/500000)⟩⟩, ⟨.polynomial 130, [29, 85, 27, 4, 74], ⟨345, true, (199093/1000000)⟩⟩, ⟨.polynomial 19, [46, 88, 94, 18, 71], ⟨157, true, (22513/125000)⟩⟩, ⟨.polynomial 74, [54, 89, 95, 18, 72], ⟨567, true, (10073/100000)⟩⟩, ⟨.polynomial 20, [96, 18, 23, 90, 73], ⟨579, true, (8021/50000)⟩⟩, ⟨.polynomial 131, [3, 2, 91, 18, 47], ⟨457, true, (46629/500000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (46629/500000)⟩, ⟨579, true, (8021/50000)⟩, ⟨567, true, (10073/100000)⟩, ⟨157, true, (22513/125000)⟩, ⟨345, true, (199093/1000000)⟩, ⟨57, true, (63263/500000)⟩, ⟨468, true, (123819/500000)⟩, ⟨148, true, (326379/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 132, [9, 17, 20, 90, 62], ⟨345, true, (25211/125000)⟩⟩, ⟨.polynomial 116, [96, 40, 60, 59, 44], ⟨149, true, (173163/1000000)⟩⟩, ⟨.polynomial 22, [24, 89, 93, 90, 65], ⟨139, true, (107471/500000)⟩⟩, ⟨.polynomial 23, [19, 90, 91, 57, 66], ⟨189, true, (205153/1000000)⟩⟩, ⟨.polynomial 27, [91, 17, 100, 35, 101, 106, 82], ⟨126, true, (64633/500000)⟩⟩, ⟨.polynomial 28, [96, 35, 92, 39, 2, 107, 85], ⟨369, true, (222753/1000000)⟩⟩, ⟨.polynomial 78, [57, 47, 28, 112, 34, 108, 76], ⟨36, true, (69577/250000)⟩⟩, ⟨.polynomial 117, [23, 113, 31, 109, 33, 48, 77], ⟨68, true, (57079/200000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (57079/200000)⟩, ⟨36, true, (69577/250000)⟩, ⟨369, true, (222753/1000000)⟩, ⟨126, true, (64633/500000)⟩, ⟨189, true, (205153/1000000)⟩, ⟨139, true, (107471/500000)⟩, ⟨149, true, (173163/1000000)⟩, ⟨345, true, (25211/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 133, [103, 52, 66, 1, 64, 49, 51], ⟨46, true, (246921/1000000)⟩⟩, ⟨.polynomial 134, [104, 38, 67, 61, 65, 110, 52], ⟨49, true, (678677/1000000)⟩⟩, ⟨.polynomial 81, [99, 44, 39, 9, 0, 102, 77], ⟨47, true, (323841/1000000)⟩⟩, ⟨.polynomial 82, [100, 62, 34, 10, 38, 103, 78], ⟨247, true, (328097/1000000)⟩⟩, ⟨.polynomial 83, [51, 11, 101, 34, 10, 104, 79], ⟨147, true, (19199/125000)⟩⟩, ⟨.polynomial 31, [26, 104, 115, 41, 119, 35, 98], ⟨256, true, (223117/1000000)⟩⟩, ⟨.polynomial 32, [120, 11, 110, 47, 118, 105, 88], ⟨69, true, (64881/500000)⟩⟩, ⟨.polynomial 34, [1, 12, 111, 37, 40, 106, 89], ⟨569, true, (35391/125000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (35391/125000)⟩, ⟨69, true, (64881/500000)⟩, ⟨256, true, (223117/1000000)⟩, ⟨147, true, (19199/125000)⟩, ⟨247, true, (328097/1000000)⟩, ⟨47, true, (323841/1000000)⟩, ⟨49, true, (678677/1000000)⟩, ⟨46, true, (246921/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 119, [31, 13, 30, 107, 0, 27, 64], ⟨689, true, (70643/250000)⟩⟩, ⟨.polynomial 85, [68, 4, 109, 116, 115, 112, 83], ⟨237, true, (88779/200000)⟩⟩, ⟨.polynomial 120, [52, 58, 27, 7, 30, 18, 97], ⟨347, true, (93667/500000)⟩⟩, ⟨.polynomial 135, [6, 34, 59, 74, 26, 21, 84], ⟨178, true, (350511/1000000)⟩⟩, ⟨.polynomial 136, [60, 4, 28, 22, 109, 35, 85], ⟨789, true, (267141/1000000)⟩⟩, ⟨.polynomial 89, [28, 113, 32, 21, 114, 24, 70], ⟨578, true, (29629/250000)⟩⟩, ⟨.polynomial 90, [56, 109, 42, 63, 52, 113, 105], ⟨156, true, (1727/6250)⟩⟩, ⟨.polynomial 137, [61, 110, 76, 64, 52, 114, 106], ⟨167, true, (97523/500000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (97523/500000)⟩, ⟨156, true, (1727/6250)⟩, ⟨578, true, (29629/250000)⟩, ⟨789, true, (267141/1000000)⟩, ⟨178, true, (350511/1000000)⟩, ⟨347, true, (93667/500000)⟩, ⟨237, true, (88779/200000)⟩, ⟨689, true, (70643/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨167, true, (97523/500000)⟩, ⟨156, true, (1727/6250)⟩, ⟨578, true, (29629/250000)⟩, ⟨789, true, (267141/1000000)⟩, ⟨178, true, (350511/1000000)⟩, ⟨347, true, (93667/500000)⟩, ⟨237, true, (88779/200000)⟩, ⟨689, true, (70643/250000)⟩, ⟨569, true, (35391/125000)⟩, ⟨69, true, (64881/500000)⟩, ⟨256, true, (223117/1000000)⟩, ⟨147, true, (19199/125000)⟩, ⟨247, true, (328097/1000000)⟩, ⟨47, true, (323841/1000000)⟩, ⟨46, true, (246921/1000000)⟩, ⟨68, true, (57079/200000)⟩, ⟨36, true, (69577/250000)⟩, ⟨369, true, (222753/1000000)⟩, ⟨126, true, (64633/500000)⟩, ⟨189, true, (205153/1000000)⟩, ⟨139, true, (107471/500000)⟩, ⟨457, true, (46629/500000)⟩, ⟨579, true, (8021/50000)⟩, ⟨567, true, (10073/100000)⟩, ⟨157, true, (22513/125000)⟩, ⟨57, true, (63263/500000)⟩, ⟨468, true, (123819/500000)⟩, ⟨148, true, (326379/1000000)⟩, ⟨358, true, (49067/250000)⟩, ⟨389, true, (240179/1000000)⟩, ⟨38, true, (6139/50000)⟩, ⟨25, true, (214589/1000000)⟩, ⟨145, true, (52767/125000)⟩, ⟨135, true, (73863/100000)⟩, ⟨678, true, (77767/250000)⟩, ⟨367, true, (345701/1000000)⟩, ⟨137, true, (233311/500000)⟩, ⟨37, true, (519489/1000000)⟩, ⟨179, true, (56343/500000)⟩, ⟨16, true, (29759/200000)⟩, ⟨178, false, (222307/500000)⟩, ⟨67, true, (116853/1000000)⟩, ⟨236, true, (56671/200000)⟩, ⟨679, true, (56567/250000)⟩, ⟨135, false, (805461/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 43, 46, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 43, [75, 36, 28, 11, 78, 24, 40], ⟨345, true, (50769/250000)⟩⟩, ⟨.polynomial 121, [0, 73, 33, 18, 81, 9, 45], ⟨469, true, (162207/500000)⟩⟩, ⟨.polynomial 93, [1, 40, 35, 76, 82, 24, 53], ⟨379, true, (5767/15625)⟩⟩, ⟨.polynomial 122, [40, 28, 80], ⟨35, true, (147803/200000)⟩⟩, ⟨.polynomial 94, [20, 43, 80], ⟨13, true, (520103/1000000)⟩⟩, ⟨.polynomial 95, [21, 14, 22], ⟨39, true, (630823/1000000)⟩⟩, ⟨.polynomial 96, [20, 15, 4], ⟨49, true, (701097/1000000)⟩⟩, ⟨.polynomial 97, [94, 16, 15], ⟨59, true, (50589/100000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (50589/100000)⟩, ⟨49, true, (701097/1000000)⟩, ⟨39, true, (630823/1000000)⟩, ⟨13, true, (520103/1000000)⟩, ⟨35, true, (147803/200000)⟩, ⟨379, true, (5767/15625)⟩, ⟨469, true, (162207/500000)⟩, ⟨345, true, (50769/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 98, [49, 17, 51], ⟨79, true, (472883/1000000)⟩⟩, ⟨.polynomial 123, [24, 18, 16], ⟨89, true, (697729/1000000)⟩⟩, ⟨.polynomial 44, [16, 93, 87], ⟨235, true, (125979/200000)⟩⟩, ⟨.polynomial 99, [53, 29, 87], ⟨123, true, (505621/1000000)⟩⟩, ⟨.polynomial 46, [24, 95, 33], ⟨245, true, (102871/200000)⟩⟩, ⟨.polynomial 124, [23, 31, 14], ⟨125, true, (628703/1000000)⟩⟩, ⟨.polynomial 48, [24, 95, 22], ⟨259, true, (119849/200000)⟩⟩, ⟨.polynomial 102, [92, 51, 39], ⟨135, true, (369863/500000)⟩⟩]
def state46 : List Endpoint := [⟨135, true, (369863/500000)⟩, ⟨259, true, (119849/200000)⟩, ⟨125, true, (628703/1000000)⟩, ⟨245, true, (102871/200000)⟩, ⟨123, true, (505621/1000000)⟩, ⟨235, true, (125979/200000)⟩, ⟨89, true, (697729/1000000)⟩, ⟨79, true, (472883/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [93, 51, 39], ⟨356, true, (539431/1000000)⟩⟩, ⟨.polynomial 53, [94, 14, 39], ⟨359, true, (155627/250000)⟩⟩, ⟨.polynomial 54, [39, 29, 42], ⟨145, true, (213477/500000)⟩⟩, ⟨.polynomial 55, [43, 21, 23], ⟨158, true, (649131/1000000)⟩⟩, ⟨.polynomial 56, [43, 22, 54], ⟨568, true, (265157/500000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (286523/500000)⟩⟩, ⟨.polynomial 104, [21], ⟨135, false, (199231/250000)⟩⟩, ⟨.polynomial 104, [7], ⟨345, false, (130137/500000)⟩⟩]
def state47 : List Endpoint := [⟨345, false, (130137/500000)⟩, ⟨135, false, (199231/250000)⟩, ⟨134, false, (286523/500000)⟩, ⟨568, true, (265157/500000)⟩, ⟨158, true, (649131/1000000)⟩, ⟨145, true, (213477/500000)⟩, ⟨359, true, (155627/250000)⟩, ⟨356, true, (539431/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [94, 100, 63, 40, 37, 29, 35], ⟨467, true, (187933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [95, 101, 64, 41, 17, 7, 98], ⟨569, true, (285983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [96, 102, 65, 42, 17, 23, 64], ⟨679, true, (115339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [97, 103, 66, 43, 17, 56, 46], ⟨689, true, (144587/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [93, 29, 67, 115, 122, 17, 16], ⟨236, true, (35969/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [94, 30, 68, 116, 122, 16, 113], ⟨246, true, (341693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [90, 107, 113, 36, 61, 26], ⟨57, true, (126681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [91, 108, 114, 37, 122, 47, 118], ⟨67, true, (117617/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (117617/1000000)⟩, ⟨57, true, (126681/1000000)⟩, ⟨246, true, (341693/1000000)⟩, ⟨236, true, (35969/125000)⟩, ⟨689, true, (144587/500000)⟩, ⟨679, true, (115339/500000)⟩, ⟨569, true, (285983/1000000)⟩, ⟨467, true, (187933/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [92, 109, 115, 38, 122, 62, 96], ⟨78, false, (18893/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [93, 110, 116, 39, 21, 10], ⟨137, false, (25901/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [94, 111, 117, 40, 20, 18], ⟨157, true, (181789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,6, false⟩, [95, 112, 118, 41, 45, 18], ⟨567, true, (1013/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [96, 113, 119, 42, 21, 18], ⟨579, true, (2536/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [95, 54, 118, 8, 129, 32, 123], ⟨16, true, (74869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,5, true⟩, [94, 36, 119, 8, 98, 37, 90], ⟨356, false, (120779/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 4, 75, 116, 38, 20], ⟨457, true, (96149/1000000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (96149/1000000)⟩, ⟨356, false, (120779/200000)⟩, ⟨16, true, (74869/500000)⟩, ⟨579, true, (2536/15625)⟩, ⟨567, true, (1013/10000)⟩, ⟨157, true, (181789/1000000)⟩, ⟨137, false, (25901/50000)⟩, ⟨78, false, (18893/31250)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨457, true, (96149/1000000)⟩, ⟨356, false, (120779/200000)⟩, ⟨16, true, (74869/500000)⟩, ⟨579, true, (2536/15625)⟩, ⟨567, true, (1013/10000)⟩, ⟨157, true, (181789/1000000)⟩, ⟨137, false, (25901/50000)⟩, ⟨78, false, (18893/31250)⟩, ⟨67, true, (117617/1000000)⟩, ⟨57, true, (126681/1000000)⟩, ⟨236, true, (35969/125000)⟩, ⟨689, true, (144587/500000)⟩, ⟨679, true, (115339/500000)⟩, ⟨569, true, (285983/1000000)⟩, ⟨467, true, (187933/1000000)⟩, ⟨345, false, (130137/500000)⟩, ⟨135, false, (199231/250000)⟩, ⟨134, false, (286523/500000)⟩, ⟨568, true, (265157/500000)⟩, ⟨158, true, (649131/1000000)⟩, ⟨356, true, (539431/1000000)⟩, ⟨135, true, (369863/500000)⟩, ⟨125, true, (628703/1000000)⟩, ⟨235, true, (125979/200000)⟩, ⟨49, true, (701097/1000000)⟩, ⟨39, true, (630823/1000000)⟩, ⟨35, true, (147803/200000)⟩, ⟨379, true, (5767/15625)⟩, ⟨345, true, (50769/250000)⟩, ⟨167, true, (97523/500000)⟩, ⟨156, true, (1727/6250)⟩, ⟨789, true, (267141/1000000)⟩, ⟨347, true, (93667/500000)⟩, ⟨69, true, (64881/500000)⟩, ⟨256, true, (223117/1000000)⟩, ⟨147, true, (19199/125000)⟩, ⟨247, true, (328097/1000000)⟩, ⟨47, true, (323841/1000000)⟩, ⟨36, true, (69577/250000)⟩, ⟨369, true, (222753/1000000)⟩, ⟨126, true, (64633/500000)⟩, ⟨189, true, (205153/1000000)⟩, ⟨139, true, (107471/500000)⟩, ⟨468, true, (123819/500000)⟩, ⟨148, true, (326379/1000000)⟩, ⟨358, true, (49067/250000)⟩, ⟨389, true, (240179/1000000)⟩, ⟨25, true, (214589/1000000)⟩, ⟨367, true, (345701/1000000)⟩, ⟨137, true, (233311/500000)⟩, ⟨278, false, (57103/100000)⟩, ⟨47, false, (386827/1000000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨358, false, (139091/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 33, 34, 36, 37, 39, 40, 41, 43, 45, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 66, 67, 68, 69, 71, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [16, 5, 49, 82, 83, 80, 44], ⟨478, true, (24047/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [17, 6, 50, 83, 46, 20], ⟨578, true, (30131/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 8,9, false⟩, [18, 7, 51, 84, 48, 54, 43], ⟨789, false, (327071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [4, 7, 51, 85, 45, 81, 80], ⟨179, true, (22691/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [59, 8, 18, 4, 102, 51, 100], ⟨27, true, (168121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [59, 8, 84, 5, 98, 31, 30], ⟨37, true, (26307/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [60, 9, 85, 6, 91, 27, 48], ⟨137, true, (23591/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [61, 10, 86, 7, 91, 27, 46], ⟨367, true, (17499/50000)⟩⟩]
def state50 : List Endpoint := [⟨367, true, (17499/50000)⟩, ⟨137, true, (23591/50000)⟩, ⟨37, true, (26307/50000)⟩, ⟨27, true, (168121/1000000)⟩, ⟨179, true, (22691/200000)⟩, ⟨789, false, (327071/1000000)⟩, ⟨578, true, (30131/250000)⟩, ⟨478, true, (24047/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [62, 11, 87, 8, 52, 27, 49], ⟨178, true, (363371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [63, 12, 88, 9, 52, 27, 20], ⟨678, true, (326227/1000000)⟩⟩, ⟨.polynomial 105, [4, 19, 92], ⟨35, true, (745821/1000000)⟩⟩, ⟨.polynomial 0, [49, 13, 92], ⟨13, true, (260523/500000)⟩⟩, ⟨.polynomial 125, [49, 21, 12], ⟨45, true, (546671/1000000)⟩⟩, ⟨.polynomial 1, [105, 15, 43], ⟨15, true, (259529/500000)⟩⟩, ⟨.polynomial 59, [106, 47, 27], ⟨59, true, (101749/200000)⟩⟩, ⟨.polynomial 138, [17, 23, 44], ⟨17, true, (462401/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (462401/1000000)⟩, ⟨59, true, (101749/200000)⟩, ⟨15, true, (259529/500000)⟩, ⟨45, true, (546671/1000000)⟩, ⟨13, true, (260523/500000)⟩, ⟨35, true, (745821/1000000)⟩, ⟨678, true, (326227/1000000)⟩, ⟨178, true, (363371/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [24, 49, 28], ⟨79, true, (478057/1000000)⟩⟩, ⟨.polynomial 3, [27, 57, 98], ⟨123, true, (255009/500000)⟩⟩, ⟨.polynomial 61, [28, 104, 57], ⟨239, true, (120701/200000)⟩⟩, ⟨.polynomial 4, [55, 107, 19], ⟨245, true, (258623/500000)⟩⟩, ⟨.polynomial 63, [54, 106, 33], ⟨259, true, (6021/10000)⟩⟩, ⟨.polynomial 65, [103, 14, 26], ⟨135, true, (746609/1000000)⟩⟩, ⟨.polynomial 66, [104, 14, 26], ⟨356, true, (13607/25000)⟩⟩, ⟨.polynomial 67, [105, 50, 26], ⟨359, true, (78049/125000)⟩⟩]
def state52 : List Endpoint := [⟨359, true, (78049/125000)⟩, ⟨356, true, (13607/25000)⟩, ⟨135, true, (746609/1000000)⟩, ⟨259, true, (6021/10000)⟩, ⟨245, true, (258623/500000)⟩, ⟨239, true, (120701/200000)⟩, ⟨123, true, (255009/500000)⟩, ⟨79, true, (478057/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 109, [24, 59, 29], ⟨145, true, (43153/100000)⟩⟩, ⟨.polynomial 68, [25, 39, 29], ⟨456, true, (192691/500000)⟩⟩, ⟨.polynomial 5, [26, 105, 29], ⟨459, true, (351453/1000000)⟩⟩, ⟨.polynomial 69, [32, 25, 18], ⟨158, true, (166421/250000)⟩⟩, ⟨.polynomial 110, [32, 26, 18], ⟨568, true, (548051/1000000)⟩⟩, ⟨.polynomial 111, [27, 32, 60], ⟨589, true, (549969/1000000)⟩⟩, ⟨.polynomial 6, [129, 122, 126, 19, 104], ⟨25, true, (216649/1000000)⟩⟩, ⟨.polynomial 127, [130, 76, 20, 121, 96], ⟨38, true, (3911/31250)⟩⟩]
def state53 : List Endpoint := [⟨38, true, (3911/31250)⟩, ⟨25, true, (216649/1000000)⟩, ⟨589, true, (549969/1000000)⟩, ⟨568, true, (548051/1000000)⟩, ⟨158, true, (166421/250000)⟩, ⟨459, true, (351453/1000000)⟩, ⟨456, true, (192691/500000)⟩, ⟨145, true, (43153/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [55, 115, 122, 60, 90], ⟨234, true, (278473/1000000)⟩⟩, ⟨.polynomial 112, [15, 78, 123, 11, 98], ⟨138, true, (242171/1000000)⟩⟩, ⟨.polynomial 113, [124, 10, 15, 79, 99], ⟨389, true, (50429/200000)⟩⟩, ⟨.polynomial 73, [63, 1, 118, 13, 52], ⟨358, true, (51747/250000)⟩⟩, ⟨.polynomial 139, [68, 2, 119, 29, 53], ⟨378, true, (155739/1000000)⟩⟩, ⟨.polynomial 128, [130, 117, 24, 120, 52], ⟨48, true, (16447/50000)⟩⟩, ⟨.polynomial 129, [0, 117, 62, 37, 89], ⟨489, true, (297/1000)⟩⟩, ⟨.polynomial 12, [6, 119, 19, 122, 54], ⟨248, true, (142161/500000)⟩⟩]
def state54 : List Endpoint := [⟨248, true, (142161/500000)⟩, ⟨489, true, (297/1000)⟩, ⟨48, true, (16447/50000)⟩, ⟨378, true, (155739/1000000)⟩, ⟨358, true, (51747/250000)⟩, ⟨389, true, (50429/200000)⟩, ⟨138, true, (242171/1000000)⟩, ⟨234, true, (278473/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨248, true, (142161/500000)⟩, ⟨489, true, (297/1000)⟩, ⟨48, true, (16447/50000)⟩, ⟨378, true, (155739/1000000)⟩, ⟨358, true, (51747/250000)⟩, ⟨389, true, (50429/200000)⟩, ⟨138, true, (242171/1000000)⟩, ⟨234, true, (278473/1000000)⟩, ⟨38, true, (3911/31250)⟩, ⟨25, true, (216649/1000000)⟩, ⟨589, true, (549969/1000000)⟩, ⟨568, true, (548051/1000000)⟩, ⟨158, true, (166421/250000)⟩, ⟨459, true, (351453/1000000)⟩, ⟨456, true, (192691/500000)⟩, ⟨145, true, (43153/100000)⟩, ⟨359, true, (78049/125000)⟩, ⟨356, true, (13607/25000)⟩, ⟨135, true, (746609/1000000)⟩, ⟨259, true, (6021/10000)⟩, ⟨123, true, (255009/500000)⟩, ⟨79, true, (478057/1000000)⟩, ⟨17, true, (462401/1000000)⟩, ⟨59, true, (101749/200000)⟩, ⟨15, true, (259529/500000)⟩, ⟨45, true, (546671/1000000)⟩, ⟨13, true, (260523/500000)⟩, ⟨35, true, (745821/1000000)⟩, ⟨678, true, (326227/1000000)⟩, ⟨367, true, (17499/50000)⟩, ⟨137, true, (23591/50000)⟩, ⟨37, true, (26307/50000)⟩, ⟨27, true, (168121/1000000)⟩, ⟨179, true, (22691/200000)⟩, ⟨789, false, (327071/1000000)⟩, ⟨478, true, (24047/200000)⟩, ⟨16, true, (74869/500000)⟩, ⟨137, false, (25901/50000)⟩, ⟨78, false, (18893/31250)⟩, ⟨67, true, (117617/1000000)⟩, ⟨236, true, (35969/125000)⟩, ⟨679, true, (115339/500000)⟩, ⟨345, false, (130137/500000)⟩, ⟨135, false, (199231/250000)⟩, ⟨134, false, (286523/500000)⟩, ⟨125, true, (628703/1000000)⟩, ⟨235, true, (125979/200000)⟩, ⟨39, true, (630823/1000000)⟩, ⟨156, true, (1727/6250)⟩, ⟨256, true, (223117/1000000)⟩, ⟨147, true, (19199/125000)⟩, ⟨47, true, (323841/1000000)⟩, ⟨139, true, (107471/500000)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨123, false, (151767491073/250000000000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨59, false, (75903872319/125000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨29, true, (58871853303/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 42, 46, 47, 48, 50, 52, 55, 56, 57, 62, 63, 65, 70, 74, 75, 77, 82, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 14, [86, 81, 84, 15, 42], ⟨148, true, (341459/1000000)⟩⟩, ⟨.polynomial 15, [86, 82, 85, 15, 43], ⟨468, true, (130193/500000)⟩⟩, ⟨.polynomial 18, [11, 85, 29, 91, 68], ⟨57, true, (127859/1000000)⟩⟩, ⟨.polynomial 130, [30, 84, 28, 7, 73], ⟨345, true, (210417/1000000)⟩⟩, ⟨.polynomial 19, [49, 87, 93, 22, 70], ⟨157, true, (182703/1000000)⟩⟩, ⟨.polynomial 74, [54, 88, 94, 22, 71], ⟨567, true, (20389/200000)⟩⟩, ⟨.polynomial 20, [95, 22, 25, 89, 72], ⟨579, true, (162933/1000000)⟩⟩, ⟨.polynomial 131, [3, 2, 90, 22, 50], ⟨457, true, (98599/1000000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (98599/1000000)⟩, ⟨579, true, (162933/1000000)⟩, ⟨567, true, (20389/200000)⟩, ⟨157, true, (182703/1000000)⟩, ⟨345, true, (210417/1000000)⟩, ⟨57, true, (127859/1000000)⟩, ⟨468, true, (130193/500000)⟩, ⟨148, true, (341459/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 140, [34, 23, 32, 94, 51], ⟨14, true, (623499/1000000)⟩⟩, ⟨.polynomial 141, [95, 57, 91, 24, 52], ⟨146, true, (232079/1000000)⟩⟩, ⟨.polynomial 116, [96, 43, 62, 60, 47], ⟨149, true, (35703/200000)⟩⟩, ⟨.polynomial 142, [93, 23, 17, 59, 54], ⟨168, true, (161653/1000000)⟩⟩, ⟨.polynomial 22, [30, 90, 94, 91, 67], ⟨139, true, (54251/250000)⟩⟩, ⟨.polynomial 23, [25, 91, 92, 1, 68], ⟨189, true, (26729/125000)⟩⟩, ⟨.polynomial 143, [45, 49, 65, 17, 52], ⟨347, true, (188057/1000000)⟩⟩, ⟨.polynomial 27, [93, 24, 102, 39, 103, 108, 84], ⟨126, true, (130709/1000000)⟩⟩]
def state56 : List Endpoint := [⟨126, true, (130709/1000000)⟩, ⟨347, true, (188057/1000000)⟩, ⟨189, true, (26729/125000)⟩, ⟨139, true, (54251/250000)⟩, ⟨168, true, (161653/1000000)⟩, ⟨149, true, (35703/200000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨14, true, (623499/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 28, [98, 39, 94, 43, 3, 109, 87], ⟨369, true, (112687/500000)⟩⟩, ⟨.polynomial 78, [63, 53, 35, 114, 37, 110, 78], ⟨36, true, (28253/100000)⟩⟩, ⟨.polynomial 133, [104, 57, 68, 0, 3, 54, 55], ⟨46, true, (2057/8000)⟩⟩, ⟨.polynomial 144, [31, 1, 25, 112, 23, 55, 62], ⟨68, true, (60631/200000)⟩⟩, ⟨.polynomial 145, [101, 51, 24, 71, 104, 17, 58], ⟨345, true, (8459/40000)⟩⟩, ⟨.polynomial 146, [33, 61, 27, 70, 25, 5, 64], ⟨268, true, (171057/500000)⟩⟩, ⟨.polynomial 147, [13, 105, 72, 49, 44, 1, 65], ⟨47, true, (339209/1000000)⟩⟩, ⟨.polynomial 83, [56, 2, 103, 41, 12, 106, 82], ⟨147, true, (15717/100000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (15717/100000)⟩, ⟨47, true, (339209/1000000)⟩, ⟨268, true, (171057/500000)⟩, ⟨345, true, (8459/40000)⟩, ⟨68, true, (60631/200000)⟩, ⟨46, true, (2057/8000)⟩, ⟨36, true, (28253/100000)⟩, ⟨369, true, (112687/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 31, [33, 106, 117, 44, 121, 42, 100], ⟨256, true, (45127/200000)⟩⟩, ⟨.polynomial 84, [122, 55, 64, 45, 57, 107, 101], ⟨267, true, (98397/500000)⟩⟩, ⟨.polynomial 32, [123, 13, 113, 52, 121, 108, 91], ⟨69, true, (131103/1000000)⟩⟩, ⟨.polynomial 148, [4, 14, 107, 53, 48, 113, 64], ⟨49, true, (719303/1000000)⟩⟩, ⟨.polynomial 34, [3, 15, 115, 46, 47, 110, 93], ⟨569, true, (287271/1000000)⟩⟩, ⟨.polynomial 119, [40, 16, 39, 111, 0, 35, 72], ⟨689, true, (37589/125000)⟩⟩, ⟨.polynomial 85, [76, 6, 113, 120, 119, 116, 88], ⟨237, true, (225643/500000)⟩⟩, ⟨.polynomial 86, [77, 30, 35, 121, 122, 46, 75], ⟨258, true, (705703/1000000)⟩⟩]
def state58 : List Endpoint := [⟨258, true, (705703/1000000)⟩, ⟨237, true, (225643/500000)⟩, ⟨689, true, (37589/125000)⟩, ⟨569, true, (287271/1000000)⟩, ⟨49, true, (719303/1000000)⟩, ⟨69, true, (131103/1000000)⟩, ⟨267, true, (98397/500000)⟩, ⟨256, true, (45127/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 120, [59, 67, 36, 9, 40, 24, 102], ⟨347, true, (39711/200000)⟩⟩, ⟨.polynomial 149, [79, 9, 78, 0, 53, 25, 76], ⟨247, true, (85993/250000)⟩⟩, ⟨.polynomial 150, [61, 35, 38, 6, 42, 47, 104], ⟨349, true, (477729/1000000)⟩⟩, ⟨.polynomial 151, [2, 6, 115, 52, 0, 29, 92], ⟨379, true, (94269/250000)⟩⟩, ⟨.polynomial 135, [12, 47, 71, 84, 35, 30, 93], ⟨178, true, (185899/500000)⟩⟩, ⟨.polynomial 136, [72, 8, 38, 31, 117, 48, 94], ⟨789, true, (279231/1000000)⟩⟩, ⟨.polynomial 89, [37, 121, 44, 30, 122, 33, 82], ⟨578, true, (63367/500000)⟩⟩, ⟨.polynomial 90, [66, 117, 55, 75, 62, 121, 113], ⟨156, true, (17569/62500)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (17569/62500)⟩, ⟨578, true, (63367/500000)⟩, ⟨789, true, (279231/1000000)⟩, ⟨178, true, (185899/500000)⟩, ⟨379, true, (94269/250000)⟩, ⟨349, true, (477729/1000000)⟩, ⟨247, true, (85993/250000)⟩, ⟨347, true, (39711/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨156, true, (17569/62500)⟩, ⟨578, true, (63367/500000)⟩, ⟨789, true, (279231/1000000)⟩, ⟨178, true, (185899/500000)⟩, ⟨379, true, (94269/250000)⟩, ⟨247, true, (85993/250000)⟩, ⟨347, true, (39711/200000)⟩, ⟨258, true, (705703/1000000)⟩, ⟨237, true, (225643/500000)⟩, ⟨689, true, (37589/125000)⟩, ⟨569, true, (287271/1000000)⟩, ⟨49, true, (719303/1000000)⟩, ⟨69, true, (131103/1000000)⟩, ⟨267, true, (98397/500000)⟩, ⟨256, true, (45127/200000)⟩, ⟨147, true, (15717/100000)⟩, ⟨47, true, (339209/1000000)⟩, ⟨268, true, (171057/500000)⟩, ⟨68, true, (60631/200000)⟩, ⟨46, true, (2057/8000)⟩, ⟨36, true, (28253/100000)⟩, ⟨369, true, (112687/500000)⟩, ⟨126, true, (130709/1000000)⟩, ⟨189, true, (26729/125000)⟩, ⟨139, true, (54251/250000)⟩, ⟨149, true, (35703/200000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨457, true, (98599/1000000)⟩, ⟨579, true, (162933/1000000)⟩, ⟨567, true, (20389/200000)⟩, ⟨157, true, (182703/1000000)⟩, ⟨57, true, (127859/1000000)⟩, ⟨468, true, (130193/500000)⟩, ⟨148, true, (341459/1000000)⟩, ⟨248, true, (142161/500000)⟩, ⟨48, true, (16447/50000)⟩, ⟨378, true, (155739/1000000)⟩, ⟨358, true, (51747/250000)⟩, ⟨389, true, (50429/200000)⟩, ⟨234, true, (278473/1000000)⟩, ⟨38, true, (3911/31250)⟩, ⟨25, true, (216649/1000000)⟩, ⟨123, true, (255009/500000)⟩, ⟨79, true, (478057/1000000)⟩, ⟨15, true, (259529/500000)⟩, ⟨13, true, (260523/500000)⟩, ⟨35, true, (745821/1000000)⟩, ⟨678, true, (326227/1000000)⟩, ⟨367, true, (17499/50000)⟩, ⟨137, true, (23591/50000)⟩, ⟨37, true, (26307/50000)⟩, ⟨179, true, (22691/200000)⟩, ⟨789, false, (327071/1000000)⟩, ⟨478, true, (24047/200000)⟩, ⟨16, true, (74869/500000)⟩, ⟨137, false, (25901/50000)⟩, ⟨78, false, (18893/31250)⟩, ⟨67, true, (117617/1000000)⟩, ⟨236, true, (35969/125000)⟩, ⟨679, true, (115339/500000)⟩, ⟨135, false, (199231/250000)⟩, ⟨125, true, (628703/1000000)⟩, ⟨235, true, (125979/200000)⟩, ⟨39, true, (630823/1000000)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨39, false, (93457187231/125000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 60, 61, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 137, [50, 87, 4, 54, 43, 91, 83], ⟨167, true, (200429/1000000)⟩⟩, ⟨.polynomial 91, [38, 23, 8, 92, 101, 1, 77], ⟨168, true, (169739/1000000)⟩⟩, ⟨.polynomial 152, [97, 61, 17, 23, 8, 89, 57], ⟨469, true, (5272/15625)⟩⟩, ⟨.polynomial 153, [106, 5, 14, 39, 66, 56, 59], ⟨349, true, (96689/200000)⟩⟩, ⟨.polynomial 154, [50, 7, 48, 40, 49, 5, 64], ⟨78, true, (266127/500000)⟩⟩, ⟨.polynomial 155, [67, 8, 66, 41, 47, 6, 65], ⟨278, true, (124461/250000)⟩⟩, ⟨.polynomial 156, [52, 8, 43, 49, 46, 34, 85], ⟨379, true, (377681/1000000)⟩⟩, ⟨.polynomial 157, [97, 0, 44, 96, 100, 35, 59], ⟨345, true, (106287/500000)⟩⟩]
def state60 : List Endpoint := [⟨345, true, (106287/500000)⟩, ⟨379, true, (377681/1000000)⟩, ⟨278, true, (124461/250000)⟩, ⟨78, true, (266127/500000)⟩, ⟨349, true, (96689/200000)⟩, ⟨469, true, (5272/15625)⟩, ⟨168, true, (169739/1000000)⟩, ⟨167, true, (200429/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 122, [58, 39, 100], ⟨35, true, (746999/1000000)⟩⟩, ⟨.polynomial 95, [29, 21, 30], ⟨39, true, (639007/1000000)⟩⟩, ⟨.polynomial 158, [29, 64, 36], ⟨14, true, (319471/500000)⟩⟩, ⟨.polynomial 96, [30, 23, 8], ⟨49, true, (181409/250000)⟩⟩, ⟨.polynomial 97, [114, 24, 22], ⟨59, true, (255687/500000)⟩⟩, ⟨.polynomial 159, [44, 8, 14], ⟨58, true, (786847/1000000)⟩⟩, ⟨.polynomial 98, [71, 26, 73], ⟨79, true, (239699/500000)⟩⟩, ⟨.polynomial 123, [33, 27, 24], ⟨89, true, (73497/100000)⟩⟩]
def state61 : List Endpoint := [⟨89, true, (73497/100000)⟩, ⟨79, true, (239699/500000)⟩, ⟨58, true, (786847/1000000)⟩, ⟨59, true, (255687/500000)⟩, ⟨49, true, (181409/250000)⟩, ⟨14, true, (319471/500000)⟩, ⟨39, true, (639007/1000000)⟩, ⟨35, true, (746999/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 44, [24, 114, 108], ⟨235, true, (318643/500000)⟩⟩, ⟨.polynomial 99, [75, 39, 108], ⟨123, true, (511461/1000000)⟩⟩, ⟨.polynomial 45, [76, 114, 39], ⟨239, true, (303063/500000)⟩⟩, ⟨.polynomial 46, [24, 117, 46], ⟨245, true, (535571/1000000)⟩⟩, ⟨.polynomial 124, [34, 42, 20], ⟨125, true, (79681/125000)⟩⟩, ⟨.polynomial 48, [35, 117, 31], ⟨259, true, (302953/500000)⟩⟩, ⟨.polynomial 49, [120, 16, 23], ⟨258, true, (358789/500000)⟩⟩, ⟨.polynomial 100, [45, 40, 21], ⟨128, true, (321281/500000)⟩⟩]
def state62 : List Endpoint := [⟨128, true, (321281/500000)⟩, ⟨258, true, (358789/500000)⟩, ⟨259, true, (302953/500000)⟩, ⟨125, true, (79681/125000)⟩, ⟨245, true, (535571/1000000)⟩, ⟨239, true, (303063/500000)⟩, ⟨123, true, (511461/1000000)⟩, ⟨235, true, (318643/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [41, 120, 33], ⟨289, true, (367913/500000)⟩⟩, ⟨.polynomial 102, [117, 74, 55], ⟨135, true, (747523/1000000)⟩⟩, ⟨.polynomial 52, [118, 74, 55], ⟨356, true, (21797/40000)⟩⟩, ⟨.polynomial 53, [119, 20, 55], ⟨359, true, (316807/500000)⟩⟩, ⟨.polynomial 54, [55, 43, 58], ⟨145, true, (54809/125000)⟩⟩, ⟨.polynomial 55, [59, 30, 32], ⟨158, true, (136247/200000)⟩⟩, ⟨.polynomial 56, [59, 31, 77], ⟨568, true, (277453/500000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (70191/125000)⟩⟩]
def state63 : List Endpoint := [⟨134, false, (70191/125000)⟩, ⟨568, true, (277453/500000)⟩, ⟨158, true, (136247/200000)⟩, ⟨145, true, (54809/125000)⟩, ⟨359, true, (316807/500000)⟩, ⟨356, true, (21797/40000)⟩, ⟨135, true, (747523/1000000)⟩, ⟨289, true, (367913/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨134, false, (70191/125000)⟩, ⟨568, true, (277453/500000)⟩, ⟨158, true, (136247/200000)⟩, ⟨145, true, (54809/125000)⟩, ⟨359, true, (316807/500000)⟩, ⟨356, true, (21797/40000)⟩, ⟨135, true, (747523/1000000)⟩, ⟨289, true, (367913/500000)⟩, ⟨128, true, (321281/500000)⟩, ⟨258, true, (358789/500000)⟩, ⟨259, true, (302953/500000)⟩, ⟨125, true, (79681/125000)⟩, ⟨245, true, (535571/1000000)⟩, ⟨239, true, (303063/500000)⟩, ⟨123, true, (511461/1000000)⟩, ⟨235, true, (318643/500000)⟩, ⟨89, true, (73497/100000)⟩, ⟨79, true, (239699/500000)⟩, ⟨58, true, (786847/1000000)⟩, ⟨59, true, (255687/500000)⟩, ⟨49, true, (181409/250000)⟩, ⟨14, true, (319471/500000)⟩, ⟨39, true, (639007/1000000)⟩, ⟨35, true, (746999/1000000)⟩, ⟨345, true, (106287/500000)⟩, ⟨379, true, (377681/1000000)⟩, ⟨278, true, (124461/250000)⟩, ⟨349, true, (96689/200000)⟩, ⟨168, true, (169739/1000000)⟩, ⟨167, true, (200429/1000000)⟩, ⟨156, true, (17569/62500)⟩, ⟨578, true, (63367/500000)⟩, ⟨247, true, (85993/250000)⟩, ⟨347, true, (39711/200000)⟩, ⟨237, true, (225643/500000)⟩, ⟨69, true, (131103/1000000)⟩, ⟨267, true, (98397/500000)⟩, ⟨256, true, (45127/200000)⟩, ⟨147, true, (15717/100000)⟩, ⟨47, true, (339209/1000000)⟩, ⟨68, true, (60631/200000)⟩, ⟨46, true, (2057/8000)⟩, ⟨36, true, (28253/100000)⟩, ⟨369, true, (112687/500000)⟩, ⟨126, true, (130709/1000000)⟩, ⟨189, true, (26729/125000)⟩, ⟨139, true, (54251/250000)⟩, ⟨149, true, (35703/200000)⟩, ⟨468, true, (130193/500000)⟩, ⟨148, true, (341459/1000000)⟩, ⟨248, true, (142161/500000)⟩, ⟨48, true, (16447/50000)⟩, ⟨358, true, (51747/250000)⟩, ⟨389, true, (50429/200000)⟩, ⟨234, true, (278473/1000000)⟩, ⟨38, true, (3911/31250)⟩, ⟨25, true, (216649/1000000)⟩, ⟨367, true, (17499/50000)⟩, ⟨137, true, (23591/50000)⟩, ⟨179, true, (22691/200000)⟩, ⟨16, true, (74869/500000)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨249, false, (436697/500000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨18, false, (367281/500000)⟩, ⟨58, false, (216849/250000)⟩, ⟨15, false, (75904862427/125000000000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨13, false, (75904862427/125000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (360371309773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨28, true, (30205566801/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 37, 38, 40, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 64, 65, 66, 67, 69, 70, 71, 72, 73, 80, 81, 83, 86, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 104, [24], ⟨135, false, (393713/500000)⟩⟩, ⟨.polynomial 104, [7], ⟨345, false, (252477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [83, 89, 62, 44, 41, 35, 40], ⟨467, true, (97627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [84, 90, 63, 45, 23, 30, 50], ⟨469, true, (337499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [85, 91, 64, 46, 23, 8, 88], ⟨569, true, (290383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 92, 65, 47, 22, 30, 64], ⟨679, true, (46931/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 93, 66, 48, 22, 59, 51], ⟨689, true, (75773/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [84, 37, 67, 105, 111, 22, 21], ⟨236, true, (145651/500000)⟩⟩]
def state64 : List Endpoint := [⟨236, true, (145651/500000)⟩, ⟨689, true, (75773/250000)⟩, ⟨679, true, (46931/200000)⟩, ⟨569, true, (290383/1000000)⟩, ⟨469, true, (337499/1000000)⟩, ⟨467, true, (97627/500000)⟩, ⟨345, false, (252477/1000000)⟩, ⟨135, false, (393713/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 38, 68, 106, 111, 20, 103], ⟨246, true, (86863/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [86, 39, 69, 107, 109, 18, 17], ⟨268, true, (8697/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 3,5, true⟩, [85, 38, 50, 70, 92, 9, 62], ⟨356, false, (299883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [84, 99, 105, 45, 67, 34], ⟨57, true, (8001/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [85, 100, 106, 46, 112, 67, 88], ⟨78, false, (604261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [86, 101, 107, 47, 27, 12], ⟨137, false, (510269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [87, 102, 108, 48, 26, 38], ⟨457, true, (99387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [88, 103, 109, 49, 26, 21], ⟨157, true, (91993/500000)⟩⟩]
def state65 : List Endpoint := [⟨157, true, (91993/500000)⟩, ⟨457, true, (99387/1000000)⟩, ⟨137, false, (510269/1000000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨57, true, (8001/62500)⟩, ⟨356, false, (299883/500000)⟩, ⟨268, true, (8697/25000)⟩, ⟨246, true, (86863/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,6, false⟩, [89, 104, 110, 50, 53, 21], ⟨567, true, (20473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [90, 105, 111, 51, 27, 21], ⟨579, true, (20583/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [89, 3, 112, 50, 119, 59, 116], ⟨67, true, (14829/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [89, 15, 111, 10, 121, 40, 116], ⟨16, true, (37783/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,4, true⟩, [88, 51, 46, 114, 123, 99, 71], ⟨47, false, (38651/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,9, false⟩, [20, 5, 79, 109, 88, 67], ⟨379, false, (214089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [21, 6, 80, 110, 46, 25], ⟨457, true, (20291/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 7, 81, 111, 112, 109, 72], ⟨478, true, (15293/125000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (15293/125000)⟩, ⟨457, true, (20291/200000)⟩, ⟨379, false, (214089/500000)⟩, ⟨47, false, (38651/100000)⟩, ⟨16, true, (37783/250000)⟩, ⟨67, true, (14829/125000)⟩, ⟨579, true, (20583/125000)⟩, ⟨567, true, (20473/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [23, 8, 82, 112, 76, 26], ⟨578, true, (128821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 8,9, false⟩, [24, 9, 83, 113, 78, 87, 70], ⟨789, false, (158663/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 9, 83, 114, 72, 110, 109], ⟨179, true, (28541/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,6, false⟩, [92, 10, 24, 4, 92], ⟨467, false, (105421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [92, 10, 113, 5, 127, 51, 50], ⟨37, true, (533759/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [93, 11, 114, 6, 80, 47, 45], ⟨78, true, (109273/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [94, 12, 115, 7, 84, 45, 43], ⟨237, true, (28209/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [95, 13, 116, 8, 81, 40, 38], ⟨278, true, (50777/100000)⟩⟩]
def state67 : List Endpoint := [⟨278, true, (50777/100000)⟩, ⟨237, true, (28209/62500)⟩, ⟨78, true, (109273/200000)⟩, ⟨37, true, (533759/1000000)⟩, ⟨467, false, (105421/500000)⟩, ⟨179, true, (28541/250000)⟩, ⟨789, false, (158663/500000)⟩, ⟨578, true, (128821/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨278, true, (50777/100000)⟩, ⟨237, true, (28209/62500)⟩, ⟨78, true, (109273/200000)⟩, ⟨37, true, (533759/1000000)⟩, ⟨467, false, (105421/500000)⟩, ⟨179, true, (28541/250000)⟩, ⟨789, false, (158663/500000)⟩, ⟨578, true, (128821/1000000)⟩, ⟨478, true, (15293/125000)⟩, ⟨457, true, (20291/200000)⟩, ⟨379, false, (214089/500000)⟩, ⟨47, false, (38651/100000)⟩, ⟨16, true, (37783/250000)⟩, ⟨67, true, (14829/125000)⟩, ⟨579, true, (20583/125000)⟩, ⟨567, true, (20473/200000)⟩, ⟨157, true, (91993/500000)⟩, ⟨137, false, (510269/1000000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨57, true, (8001/62500)⟩, ⟨268, true, (8697/25000)⟩, ⟨236, true, (145651/500000)⟩, ⟨689, true, (75773/250000)⟩, ⟨679, true, (46931/200000)⟩, ⟨569, true, (290383/1000000)⟩, ⟨469, true, (337499/1000000)⟩, ⟨467, true, (97627/500000)⟩, ⟨345, false, (252477/1000000)⟩, ⟨135, false, (393713/500000)⟩, ⟨134, false, (70191/125000)⟩, ⟨568, true, (277453/500000)⟩, ⟨158, true, (136247/200000)⟩, ⟨356, true, (21797/40000)⟩, ⟨135, true, (747523/1000000)⟩, ⟨125, true, (79681/125000)⟩, ⟨39, true, (639007/1000000)⟩, ⟨345, true, (106287/500000)⟩, ⟨379, true, (377681/1000000)⟩, ⟨167, true, (200429/1000000)⟩, ⟨156, true, (17569/62500)⟩, ⟨247, true, (85993/250000)⟩, ⟨347, true, (39711/200000)⟩, ⟨69, true, (131103/1000000)⟩, ⟨267, true, (98397/500000)⟩, ⟨256, true, (45127/200000)⟩, ⟨147, true, (15717/100000)⟩, ⟨47, true, (339209/1000000)⟩, ⟨36, true, (28253/100000)⟩, ⟨369, true, (112687/500000)⟩, ⟨126, true, (130709/1000000)⟩, ⟨189, true, (26729/125000)⟩, ⟨139, true, (54251/250000)⟩, ⟨468, true, (130193/500000)⟩, ⟨148, true, (341459/1000000)⟩, ⟨248, true, (142161/500000)⟩, ⟨38, true, (3911/31250)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨235, false, (350031/500000)⟩, ⟨68, false, (49081/125000)⟩, ⟨58, false, (216849/250000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨36, false, (90019089081/250000000000)⟩, ⟨35, false, (206667/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 43, 54, 56, 57, 61, 62, 64, 65, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 80, 81, 82, 87, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 133, 135, 136] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [59, 14, 76, 9, 82, 33, 51], ⟨137, true, (238139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [60, 15, 77, 10, 82, 33, 49], ⟨367, true, (352913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [61, 16, 78, 11, 55, 33, 52], ⟨178, true, (190591/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [62, 17, 79, 12, 55, 33, 25], ⟨678, true, (171357/500000)⟩⟩, ⟨.polynomial 105, [7, 23, 83], ⟨35, true, (30191/40000)⟩⟩, ⟨.polynomial 0, [52, 17, 83], ⟨13, true, (263331/500000)⟩⟩, ⟨.polynomial 125, [52, 25, 15], ⟨45, true, (14217/25000)⟩⟩, ⟨.polynomial 1, [95, 19, 46], ⟨15, true, (131309/250000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (131309/250000)⟩, ⟨45, true, (14217/25000)⟩, ⟨13, true, (263331/500000)⟩, ⟨35, true, (30191/40000)⟩, ⟨678, true, (171357/500000)⟩, ⟨178, true, (190591/500000)⟩, ⟨367, true, (352913/1000000)⟩, ⟨137, true, (238139/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 160, [27, 10, 15], ⟨58, true, (401601/500000)⟩⟩, ⟨.polynomial 59, [97, 51, 33], ⟨59, true, (257243/500000)⟩⟩, ⟨.polynomial 138, [22, 23, 48], ⟨17, true, (470193/1000000)⟩⟩, ⟨.polynomial 60, [24, 53, 34], ⟨79, true, (48439/100000)⟩⟩, ⟨.polynomial 2, [13, 97, 91], ⟨235, true, (19917/31250)⟩⟩, ⟨.polynomial 3, [34, 62, 91], ⟨123, true, (515011/1000000)⟩⟩, ⟨.polynomial 61, [35, 97, 62], ⟨239, true, (152419/250000)⟩⟩, ⟨.polynomial 4, [55, 100, 24], ⟨245, true, (538427/1000000)⟩⟩]
def state69 : List Endpoint := [⟨245, true, (538427/1000000)⟩, ⟨239, true, (152419/250000)⟩, ⟨123, true, (515011/1000000)⟩, ⟨235, true, (19917/31250)⟩, ⟨79, true, (48439/100000)⟩, ⟨17, true, (470193/1000000)⟩, ⟨59, true, (257243/500000)⟩, ⟨58, true, (401601/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 62, [101, 16, 23], ⟨258, true, (729591/1000000)⟩⟩, ⟨.polynomial 63, [61, 100, 41], ⟨259, true, (304509/500000)⟩⟩, ⟨.polynomial 64, [61, 101, 41], ⟨279, true, (524449/1000000)⟩⟩, ⟨.polynomial 65, [98, 18, 35], ⟨135, true, (47079/62500)⟩⟩, ⟨.polynomial 66, [99, 18, 35], ⟨356, true, (274139/500000)⟩⟩, ⟨.polynomial 67, [100, 58, 35], ⟨359, true, (127069/200000)⟩⟩, ⟨.polynomial 109, [31, 67, 38], ⟨145, true, (442611/1000000)⟩⟩, ⟨.polynomial 68, [32, 49, 38], ⟨456, true, (199537/500000)⟩⟩]
def state70 : List Endpoint := [⟨456, true, (199537/500000)⟩, ⟨145, true, (442611/1000000)⟩, ⟨359, true, (127069/200000)⟩, ⟨356, true, (274139/500000)⟩, ⟨135, true, (47079/62500)⟩, ⟨279, true, (524449/1000000)⟩, ⟨259, true, (304509/500000)⟩, ⟨258, true, (729591/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 69, [40, 31, 21], ⟨158, true, (693989/1000000)⟩⟩, ⟨.polynomial 110, [40, 32, 21], ⟨568, true, (5739/10000)⟩⟩, ⟨.polynomial 6, [118, 114, 116, 21, 98], ⟨25, true, (109481/500000)⟩⟩, ⟨.polynomial 161, [119, 18, 0, 82, 100], ⟨28, true, (123509/1000000)⟩⟩, ⟨.polynomial 162, [118, 19, 0, 116, 96], ⟨25, true, (109747/500000)⟩⟩, ⟨.polynomial 163, [121, 12, 0, 115, 96], ⟨28, true, (126081/1000000)⟩⟩, ⟨.polynomial 164, [17, 84, 116, 14, 93], ⟨234, true, (291119/1000000)⟩⟩, ⟨.polynomial 70, [98, 60, 17, 67, 11], ⟨234, false, (37653/100000)⟩⟩]
def state71 : List Endpoint := [⟨234, false, (37653/100000)⟩, ⟨234, true, (291119/1000000)⟩, ⟨28, true, (126081/1000000)⟩, ⟨25, true, (109747/500000)⟩, ⟨28, true, (123509/1000000)⟩, ⟨25, true, (109481/500000)⟩, ⟨568, true, (5739/10000)⟩, ⟨158, true, (693989/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨234, false, (37653/100000)⟩, ⟨234, true, (291119/1000000)⟩, ⟨28, true, (126081/1000000)⟩, ⟨25, true, (109747/500000)⟩, ⟨568, true, (5739/10000)⟩, ⟨158, true, (693989/1000000)⟩, ⟨456, true, (199537/500000)⟩, ⟨145, true, (442611/1000000)⟩, ⟨359, true, (127069/200000)⟩, ⟨356, true, (274139/500000)⟩, ⟨135, true, (47079/62500)⟩, ⟨279, true, (524449/1000000)⟩, ⟨259, true, (304509/500000)⟩, ⟨245, true, (538427/1000000)⟩, ⟨239, true, (152419/250000)⟩, ⟨123, true, (515011/1000000)⟩, ⟨235, true, (19917/31250)⟩, ⟨79, true, (48439/100000)⟩, ⟨17, true, (470193/1000000)⟩, ⟨59, true, (257243/500000)⟩, ⟨58, true, (401601/500000)⟩, ⟨15, true, (131309/250000)⟩, ⟨45, true, (14217/25000)⟩, ⟨13, true, (263331/500000)⟩, ⟨35, true, (30191/40000)⟩, ⟨178, true, (190591/500000)⟩, ⟨367, true, (352913/1000000)⟩, ⟨137, true, (238139/500000)⟩, ⟨37, true, (533759/1000000)⟩, ⟨467, false, (105421/500000)⟩, ⟨179, true, (28541/250000)⟩, ⟨789, false, (158663/500000)⟩, ⟨578, true, (128821/1000000)⟩, ⟨478, true, (15293/125000)⟩, ⟨379, false, (214089/500000)⟩, ⟨47, false, (38651/100000)⟩, ⟨16, true, (37783/250000)⟩, ⟨67, true, (14829/125000)⟩, ⟨137, false, (510269/1000000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨268, true, (8697/25000)⟩, ⟨236, true, (145651/500000)⟩, ⟨679, true, (46931/200000)⟩, ⟨469, true, (337499/1000000)⟩, ⟨345, false, (252477/1000000)⟩, ⟨135, false, (393713/500000)⟩, ⟨134, false, (70191/125000)⟩, ⟨125, true, (79681/125000)⟩, ⟨39, true, (639007/1000000)⟩, ⟨345, true, (106287/500000)⟩, ⟨167, true, (200429/1000000)⟩, ⟨156, true, (17569/62500)⟩, ⟨347, true, (39711/200000)⟩, ⟨256, true, (45127/200000)⟩, ⟨147, true, (15717/100000)⟩, ⟨139, true, (54251/250000)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨156, false, (179912300301/500000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨235, false, (350031/500000)⟩, ⟨58, false, (216849/250000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨45, false, (313041429483/500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (68669239281/200000000000)⟩, ⟨134, true, (65511666689/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (186958570517/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 49, 50, 52, 53, 55, 57, 59, 60, 61, 66, 67, 68, 70, 71, 73, 76, 77, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [15, 77, 83, 79, 0], ⟨138, true, (5133/20000)⟩⟩, ⟨.polynomial 73, [50, 0, 78, 11, 47], ⟨358, true, (221913/1000000)⟩⟩, ⟨.polynomial 139, [54, 1, 79, 29, 48], ⟨378, true, (169631/1000000)⟩⟩, ⟨.polynomial 165, [12, 58, 11, 78, 48], ⟨369, true, (28267/125000)⟩⟩, ⟨.polynomial 128, [90, 78, 26, 81, 48], ⟨48, true, (173603/500000)⟩⟩, ⟨.polynomial 12, [6, 79, 18, 82, 49], ⟨248, true, (305563/1000000)⟩⟩, ⟨.polynomial 14, [85, 80, 83, 13, 50], ⟨148, true, (71217/200000)⟩⟩, ⟨.polynomial 15, [85, 81, 84, 13, 51], ⟨468, true, (27347/100000)⟩⟩]
def state72 : List Endpoint := [⟨468, true, (27347/100000)⟩, ⟨148, true, (71217/200000)⟩, ⟨248, true, (305563/1000000)⟩, ⟨48, true, (173603/500000)⟩, ⟨369, true, (28267/125000)⟩, ⟨378, true, (169631/1000000)⟩, ⟨358, true, (221913/1000000)⟩, ⟨138, true, (5133/20000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 166, [0, 81, 51, 41, 37], ⟨489, true, (158231/500000)⟩⟩, ⟨.polynomial 167, [12, 41, 29, 91, 72], ⟨57, true, (129613/1000000)⟩⟩, ⟨.polynomial 130, [34, 84, 32, 8, 78], ⟨345, true, (45283/200000)⟩⟩, ⟨.polynomial 168, [35, 16, 32, 9, 56], ⟨58, true, (406617/500000)⟩⟩, ⟨.polynomial 169, [28, 19, 59, 1, 57], ⟨245, true, (27077/50000)⟩⟩, ⟨.polynomial 19, [60, 89, 95, 23, 80], ⟨157, true, (184749/1000000)⟩⟩, ⟨.polynomial 170, [67, 46, 96, 18, 77], ⟨567, true, (51883/500000)⟩⟩, ⟨.polynomial 131, [4, 1, 91, 22, 60], ⟨457, true, (105397/1000000)⟩⟩]
def state73 : List Endpoint := [⟨457, true, (105397/1000000)⟩, ⟨567, true, (51883/500000)⟩, ⟨157, true, (184749/1000000)⟩, ⟨245, true, (27077/50000)⟩, ⟨58, true, (406617/500000)⟩, ⟨345, true, (45283/200000)⟩, ⟨57, true, (129613/1000000)⟩, ⟨489, true, (158231/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 171, [92, 21, 14, 2, 61], ⟨578, true, (13403/100000)⟩⟩, ⟨.polynomial 140, [40, 24, 38, 96, 62], ⟨14, true, (645621/1000000)⟩⟩, ⟨.polynomial 172, [41, 23, 39, 17, 63], ⟨18, true, (3971/6250)⟩⟩, ⟨.polynomial 116, [98, 49, 74, 73, 57], ⟨149, true, (184097/1000000)⟩⟩, ⟨.polynomial 142, [95, 25, 19, 71, 65], ⟨168, true, (86793/500000)⟩⟩, ⟨.polynomial 23, [26, 92, 93, 0, 79], ⟨189, true, (28029/125000)⟩⟩, ⟨.polynomial 173, [50, 76, 40, 74, 60], ⟨47, true, (69473/200000)⟩⟩, ⟨.polynomial 143, [51, 56, 0, 20, 62], ⟨347, true, (205583/1000000)⟩⟩]
def state74 : List Endpoint := [⟨347, true, (205583/1000000)⟩, ⟨47, true, (69473/200000)⟩, ⟨189, true, (28029/125000)⟩, ⟨168, true, (86793/500000)⟩, ⟨149, true, (184097/1000000)⟩, ⟨18, true, (3971/6250)⟩, ⟨14, true, (645621/1000000)⟩, ⟨578, true, (13403/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 174, [52, 97, 41, 0, 59], ⟨379, true, (15443/40000)⟩⟩, ⟨.polynomial 175, [53, 50, 43, 22, 63], ⟨78, true, (555037/1000000)⟩⟩, ⟨.polynomial 176, [0, 99, 43, 59, 57], ⟨47, true, (349421/1000000)⟩⟩, ⟨.polynomial 176, [1, 100, 44, 60, 62], ⟨789, true, (71719/250000)⟩⟩, ⟨.polynomial 177, [18, 53, 46, 11, 67], ⟨157, true, (37211/200000)⟩⟩, ⟨.polynomial 178, [111, 1, 40, 12, 85], ⟨579, true, (84909/500000)⟩⟩, ⟨.polynomial 179, [6, 60, 57, 103, 64], ⟨147, true, (158261/1000000)⟩⟩, ⟨.polynomial 180, [65, 60, 57, 104, 7], ⟨679, false, (69871/250000)⟩⟩]
def state75 : List Endpoint := [⟨679, false, (69871/250000)⟩, ⟨147, true, (158261/1000000)⟩, ⟨579, true, (84909/500000)⟩, ⟨157, true, (37211/200000)⟩, ⟨789, true, (71719/250000)⟩, ⟨47, true, (349421/1000000)⟩, ⟨78, true, (555037/1000000)⟩, ⟨379, true, (15443/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 181, [34, 30, 20, 115, 95], ⟨38, true, (65207/500000)⟩⟩, ⟨.polynomial 182, [0, 38, 14, 31, 101], ⟨138, true, (266891/1000000)⟩⟩, ⟨.polynomial 183, [117, 38, 74, 32, 97], ⟨368, true, (164351/1000000)⟩⟩, ⟨.polynomial 184, [31, 65, 10, 106, 3], ⟨139, true, (220841/1000000)⟩⟩, ⟨.polynomial 185, [115, 26, 5, 60, 12, 57, 74], ⟨45, true, (36177/62500)⟩⟩, ⟨.polynomial 186, [30, 61, 3, 0, 114, 58, 105], ⟨134, true, (136067/250000)⟩⟩, ⟨.polynomial 186, [31, 62, 4, 1, 115, 59, 84], ⟨58, true, (420367/500000)⟩⟩, ⟨.polynomial 187, [72, 58, 30, 29, 112, 0, 109], ⟨789, true, (36367/125000)⟩⟩]
def state76 : List Endpoint := [⟨789, true, (36367/125000)⟩, ⟨58, true, (420367/500000)⟩, ⟨134, true, (136067/250000)⟩, ⟨45, true, (36177/62500)⟩, ⟨139, true, (220841/1000000)⟩, ⟨368, true, (164351/1000000)⟩, ⟨138, true, (266891/1000000)⟩, ⟨38, true, (65207/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨789, true, (36367/125000)⟩, ⟨134, true, (136067/250000)⟩, ⟨45, true, (36177/62500)⟩, ⟨139, true, (220841/1000000)⟩, ⟨368, true, (164351/1000000)⟩, ⟨138, true, (266891/1000000)⟩, ⟨38, true, (65207/500000)⟩, ⟨147, true, (158261/1000000)⟩, ⟨579, true, (84909/500000)⟩, ⟨157, true, (37211/200000)⟩, ⟨47, true, (349421/1000000)⟩, ⟨347, true, (205583/1000000)⟩, ⟨189, true, (28029/125000)⟩, ⟨168, true, (86793/500000)⟩, ⟨149, true, (184097/1000000)⟩, ⟨18, true, (3971/6250)⟩, ⟨14, true, (645621/1000000)⟩, ⟨578, true, (13403/100000)⟩, ⟨457, true, (105397/1000000)⟩, ⟨567, true, (51883/500000)⟩, ⟨245, true, (27077/50000)⟩, ⟨57, true, (129613/1000000)⟩, ⟨489, true, (158231/500000)⟩, ⟨468, true, (27347/100000)⟩, ⟨148, true, (71217/200000)⟩, ⟨248, true, (305563/1000000)⟩, ⟨48, true, (173603/500000)⟩, ⟨378, true, (169631/1000000)⟩, ⟨358, true, (221913/1000000)⟩, ⟨28, true, (126081/1000000)⟩, ⟨25, true, (109747/500000)⟩, ⟨568, true, (5739/10000)⟩, ⟨456, true, (199537/500000)⟩, ⟨145, true, (442611/1000000)⟩, ⟨356, true, (274139/500000)⟩, ⟨135, true, (47079/62500)⟩, ⟨259, true, (304509/500000)⟩, ⟨239, true, (152419/250000)⟩, ⟨123, true, (515011/1000000)⟩, ⟨235, true, (19917/31250)⟩, ⟨79, true, (48439/100000)⟩, ⟨17, true, (470193/1000000)⟩, ⟨15, true, (131309/250000)⟩, ⟨13, true, (263331/500000)⟩, ⟨35, true, (30191/40000)⟩, ⟨37, true, (533759/1000000)⟩, ⟨467, false, (105421/500000)⟩, ⟨179, true, (28541/250000)⟩, ⟨478, true, (15293/125000)⟩, ⟨16, true, (37783/250000)⟩, ⟨67, true, (14829/125000)⟩, ⟨137, false, (510269/1000000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨236, true, (145651/500000)⟩, ⟨679, true, (46931/200000)⟩, ⟨135, false, (393713/500000)⟩, ⟨134, false, (70191/125000)⟩, ⟨125, true, (79681/125000)⟩, ⟨39, true, (639007/1000000)⟩, ⟨167, true, (200429/1000000)⟩, ⟨156, true, (17569/62500)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨125, false, (373739571867/500000000000)⟩, ⟨245, false, (148869849649/250000000000)⟩, ⟨239, false, (350031/500000)⟩, ⟨58, false, (216849/250000)⟩, ⟨49, false, (412534984161/500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (58871853303/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (87465015839/500000000000)⟩]
theorem retainChecked77 : references state76 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 32, 33, 34, 35, 37, 38, 42, 43, 44, 46, 47, 49, 50, 52, 54, 55, 56, 57, 58, 61, 63, 64, 68, 69, 70, 73, 76, 77, 78, 79, 81, 82, 85, 86, 87, 88, 90, 91, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 124, 125, 127, 128] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [39, 49, 35, 86, 38, 85, 68], ⟨36, true, (14333/50000)⟩⟩, ⟨.polynomial 133, [2, 51, 8, 0, 12, 50, 52], ⟨46, true, (138167/500000)⟩⟩, ⟨.polynomial 188, [26, 1, 7, 0, 81, 51, 58], ⟨68, true, (338151/1000000)⟩⟩, ⟨.polynomial 145, [79, 48, 31, 13, 82, 24, 55], ⟨345, true, (230421/1000000)⟩⟩, ⟨.polynomial 189, [28, 49, 9, 14, 83, 45, 60], ⟨78, true, (291213/500000)⟩⟩, ⟨.polynomial 189, [61, 57, 10, 15, 84, 46, 29], ⟨37, false, (568191/1000000)⟩⟩, ⟨.polynomial 190, [2, 3, 38, 12, 40, 32, 77], ⟨346, true, (369297/1000000)⟩⟩, ⟨.polynomial 191, [3, 2, 25, 13, 85, 33, 78], ⟨347, true, (12987/62500)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (12987/62500)⟩, ⟨346, true, (369297/1000000)⟩, ⟨37, false, (568191/1000000)⟩, ⟨78, true, (291213/500000)⟩, ⟨345, true, (230421/1000000)⟩, ⟨68, true, (338151/1000000)⟩, ⟨46, true, (138167/500000)⟩, ⟨36, true, (14333/50000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 134, [9, 48, 15, 66, 0, 92, 59], ⟨49, true, (30109/40000)⟩⟩, ⟨.polynomial 192, [33, 67, 14, 0, 88, 93, 65], ⟨89, true, (155677/200000)⟩⟩, ⟨.polynomial 193, [27, 47, 10, 49, 18, 93, 72], ⟨237, true, (228407/500000)⟩⟩, ⟨.polynomial 194, [96, 36, 42, 98, 8, 31, 82], ⟨246, true, (179809/500000)⟩⟩, ⟨.polynomial 195, [13, 94, 19, 51, 4, 69, 63], ⟨245, true, (139113/250000)⟩⟩, ⟨.polynomial 196, [37, 52, 18, 0, 92, 70, 80], ⟨134, true, (273607/500000)⟩⟩, ⟨.polynomial 196, [38, 53, 19, 1, 93, 71, 70], ⟨258, true, (387107/500000)⟩⟩, ⟨.polynomial 196, [71, 82, 20, 2, 94, 72, 39], ⟨235, false, (4183/6250)⟩⟩]
def state78 : List Endpoint := [⟨235, false, (4183/6250)⟩, ⟨258, true, (387107/500000)⟩, ⟨134, true, (273607/500000)⟩, ⟨245, true, (139113/250000)⟩, ⟨246, true, (179809/500000)⟩, ⟨237, true, (228407/500000)⟩, ⟨89, true, (155677/200000)⟩, ⟨49, true, (30109/40000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 197, [23, 1, 64, 73, 40, 98, 85], ⟨178, true, (196171/500000)⟩⟩, ⟨.polynomial 80, [65, 53, 39, 99, 92, 2, 86], ⟨789, true, (295463/1000000)⟩⟩, ⟨.polynomial 198, [34, 98, 32, 104, 102, 6, 90], ⟨126, true, (134059/1000000)⟩⟩, ⟨.polynomial 199, [15, 48, 21, 102, 63, 44, 86], ⟨34, true, (197311/500000)⟩⟩, ⟨.polynomial 200, [16, 101, 53, 57, 6, 56, 75], ⟨249, true, (800383/1000000)⟩⟩, ⟨.polynomial 30, [7, 101, 98, 0, 14, 102, 91], ⟨146, true, (120567/500000)⟩⟩, ⟨.polynomial 201, [63, 101, 5, 2, 37, 14, 78], ⟨78, true, (58871/100000)⟩⟩, ⟨.polynomial 201, [75, 79, 64, 102, 6, 3, 15], ⟨18, false, (677383/1000000)⟩⟩]
def state79 : List Endpoint := [⟨18, false, (677383/1000000)⟩, ⟨78, true, (58871/100000)⟩, ⟨146, true, (120567/500000)⟩, ⟨249, true, (800383/1000000)⟩, ⟨34, true, (197311/500000)⟩, ⟨126, true, (134059/1000000)⟩, ⟨789, true, (295463/1000000)⟩, ⟨178, true, (196171/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 201, [76, 80, 65, 103, 7, 4, 39], ⟨347, false, (6923/31250)⟩⟩, ⟨.polynomial 202, [7, 5, 15, 17, 65, 104, 77], ⟨349, true, (535177/1000000)⟩⟩, ⟨.polynomial 203, [67, 54, 9, 70, 41, 104, 78], ⟨135, true, (190133/250000)⟩⟩, ⟨.polynomial 204, [9, 71, 17, 105, 67, 55, 79], ⟨359, true, (166687/250000)⟩⟩, ⟨.polynomial 205, [74, 83, 6, 106, 87, 24, 62], ⟨147, false, (177673/1000000)⟩⟩, ⟨.polynomial 206, [7, 1, 102, 25, 43, 63, 84], ⟨469, true, (179789/500000)⟩⟩, ⟨.polynomial 83, [77, 26, 105, 3, 44, 108, 96], ⟨147, true, (32613/200000)⟩⟩, ⟨.polynomial 207, [85, 27, 106, 65, 1, 109, 97], ⟨467, true, (197839/1000000)⟩⟩]
def state80 : List Endpoint := [⟨467, true, (197839/1000000)⟩, ⟨147, true, (32613/200000)⟩, ⟨469, true, (179789/500000)⟩, ⟨147, false, (177673/1000000)⟩, ⟨359, true, (166687/250000)⟩, ⟨135, true, (190133/250000)⟩, ⟨349, true, (535177/1000000)⟩, ⟨347, false, (6923/31250)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨467, true, (197839/1000000)⟩, ⟨147, true, (32613/200000)⟩, ⟨469, true, (179789/500000)⟩, ⟨147, false, (177673/1000000)⟩, ⟨135, true, (190133/250000)⟩, ⟨349, true, (535177/1000000)⟩, ⟨347, false, (6923/31250)⟩, ⟨18, false, (677383/1000000)⟩, ⟨78, true, (58871/100000)⟩, ⟨126, true, (134059/1000000)⟩, ⟨789, true, (295463/1000000)⟩, ⟨178, true, (196171/500000)⟩, ⟨235, false, (4183/6250)⟩, ⟨258, true, (387107/500000)⟩, ⟨134, true, (273607/500000)⟩, ⟨245, true, (139113/250000)⟩, ⟨237, true, (228407/500000)⟩, ⟨346, true, (369297/1000000)⟩, ⟨37, false, (568191/1000000)⟩, ⟨68, true, (338151/1000000)⟩, ⟨46, true, (138167/500000)⟩, ⟨36, true, (14333/50000)⟩, ⟨139, true, (220841/1000000)⟩, ⟨368, true, (164351/1000000)⟩, ⟨138, true, (266891/1000000)⟩, ⟨38, true, (65207/500000)⟩, ⟨579, true, (84909/500000)⟩, ⟨157, true, (37211/200000)⟩, ⟨189, true, (28029/125000)⟩, ⟨168, true, (86793/500000)⟩, ⟨149, true, (184097/1000000)⟩, ⟨578, true, (13403/100000)⟩, ⟨457, true, (105397/1000000)⟩, ⟨567, true, (51883/500000)⟩, ⟨57, true, (129613/1000000)⟩, ⟨489, true, (158231/500000)⟩, ⟨468, true, (27347/100000)⟩, ⟨148, true, (71217/200000)⟩, ⟨248, true, (305563/1000000)⟩, ⟨48, true, (173603/500000)⟩, ⟨378, true, (169631/1000000)⟩, ⟨358, true, (221913/1000000)⟩, ⟨28, true, (126081/1000000)⟩, ⟨25, true, (109747/500000)⟩, ⟨456, true, (199537/500000)⟩, ⟨356, true, (274139/500000)⟩, ⟨123, true, (515011/1000000)⟩, ⟨235, true, (19917/31250)⟩, ⟨79, true, (48439/100000)⟩, ⟨17, true, (470193/1000000)⟩, ⟨15, true, (131309/250000)⟩, ⟨13, true, (263331/500000)⟩, ⟨35, true, (30191/40000)⟩, ⟨478, true, (15293/125000)⟩, ⟨16, true, (37783/250000)⟩, ⟨137, false, (510269/1000000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨236, true, (145651/500000)⟩, ⟨135, false, (393713/500000)⟩, ⟨134, false, (70191/125000)⟩, ⟨125, true, (79681/125000)⟩, ⟨156, true, (17569/62500)⟩, ⟨278, false, (57103/100000)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨456, false, (41466143799/100000000000)⟩, ⟨145, false, (59488333311/125000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨258, false, (49654156747/62500000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 29, 30, 31, 35, 36, 37, 38, 40, 41, 44, 45, 46, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 70, 71, 72, 73, 74, 75, 76, 80, 81, 83, 84, 85, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 103, 105, 106, 107, 108, 109, 110, 111, 114, 116] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 208, [8, 22, 10, 51, 48, 24, 55], ⟨89, true, (8131/10000)⟩⟩, ⟨.polynomial 209, [33, 23, 27, 15, 73, 5, 56], ⟨459, true, (18317/50000)⟩⟩, ⟨.polynomial 210, [38, 24, 37, 76, 4, 26, 61], ⟨689, true, (330869/1000000)⟩⟩, ⟨.polynomial 211, [52, 26, 14, 24, 11, 77, 10], ⟨367, true, (360941/1000000)⟩⟩, ⟨.polynomial 212, [32, 25, 3, 78, 82, 27, 11], ⟨369, true, (229089/1000000)⟩⟩, ⟨.polynomial 213, [20, 45, 78, 21, 43, 80, 73], ⟨347, true, (104027/500000)⟩⟩, ⟨.polynomial 214, [33, 82, 7, 47, 38, 30, 72], ⟨378, true, (171501/1000000)⟩⟩, ⟨.polynomial 215, [50, 43, 20, 27, 49, 51, 76], ⟨246, true, (373857/1000000)⟩⟩]
def state81 : List Endpoint := [⟨246, true, (373857/1000000)⟩, ⟨378, true, (171501/1000000)⟩, ⟨347, true, (104027/500000)⟩, ⟨369, true, (229089/1000000)⟩, ⟨367, true, (360941/1000000)⟩, ⟨689, true, (330869/1000000)⟩, ⟨459, true, (18317/50000)⟩, ⟨89, true, (8131/10000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 216, [60, 8, 83, 28, 42, 25, 73], ⟨37, true, (537519/1000000)⟩⟩, ⟨.polynomial 217, [56, 9, 84, 1, 86, 26, 74], ⟨237, true, (470757/1000000)⟩⟩, ⟨.polynomial 218, [72, 75, 87, 46, 41, 2, 23], ⟨467, false, (52067/250000)⟩⟩, ⟨.polynomial 219, [63, 12, 61, 5, 62, 43, 69], ⟨47, true, (14623/40000)⟩⟩, ⟨.polynomial 120, [64, 65, 53, 0, 37, 44, 18], ⟨58, true, (845069/1000000)⟩⟩, ⟨.polynomial 120, [65, 66, 54, 1, 38, 45, 82], ⟨347, true, (215833/1000000)⟩⟩, ⟨.polynomial 220, [88, 2, 68, 0, 35, 15, 3], ⟨13, true, (136077/250000)⟩⟩, ⟨.polynomial 221, [65, 87, 86, 3, 93, 47, 18], ⟨59, true, (65181/125000)⟩⟩]
def state82 : List Endpoint := [⟨59, true, (65181/125000)⟩, ⟨13, true, (136077/250000)⟩, ⟨347, true, (215833/1000000)⟩, ⟨58, true, (845069/1000000)⟩, ⟨47, true, (14623/40000)⟩, ⟨467, false, (52067/250000)⟩, ⟨237, true, (470757/1000000)⟩, ⟨37, true, (537519/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨59, true, (65181/125000)⟩, ⟨13, true, (136077/250000)⟩, ⟨347, true, (215833/1000000)⟩, ⟨58, true, (845069/1000000)⟩, ⟨467, false, (52067/250000)⟩, ⟨237, true, (470757/1000000)⟩, ⟨37, true, (537519/1000000)⟩, ⟨378, true, (171501/1000000)⟩, ⟨369, true, (229089/1000000)⟩, ⟨367, true, (360941/1000000)⟩, ⟨689, true, (330869/1000000)⟩, ⟨459, true, (18317/50000)⟩, ⟨89, true, (8131/10000)⟩, ⟨147, true, (32613/200000)⟩, ⟨349, true, (535177/1000000)⟩, ⟨347, false, (6923/31250)⟩, ⟨18, false, (677383/1000000)⟩, ⟨126, true, (134059/1000000)⟩, ⟨235, false, (4183/6250)⟩, ⟨37, false, (568191/1000000)⟩, ⟨68, true, (338151/1000000)⟩, ⟨368, true, (164351/1000000)⟩, ⟨38, true, (65207/500000)⟩, ⟨157, true, (37211/200000)⟩, ⟨168, true, (86793/500000)⟩, ⟨149, true, (184097/1000000)⟩, ⟨578, true, (13403/100000)⟩, ⟨457, true, (105397/1000000)⟩, ⟨567, true, (51883/500000)⟩, ⟨57, true, (129613/1000000)⟩, ⟨148, true, (71217/200000)⟩, ⟨248, true, (305563/1000000)⟩, ⟨48, true, (173603/500000)⟩, ⟨358, true, (221913/1000000)⟩, ⟨356, true, (274139/500000)⟩, ⟨123, true, (515011/1000000)⟩, ⟨235, true, (19917/31250)⟩, ⟨17, true, (470193/1000000)⟩, ⟨15, true, (131309/250000)⟩, ⟨478, true, (15293/125000)⟩, ⟨16, true, (37783/250000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨236, true, (145651/500000)⟩, ⟨135, false, (393713/500000)⟩, ⟨125, true, (79681/125000)⟩, ⟨156, true, (17569/62500)⟩, ⟨589, false, (30968202261/50000000000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨359, false, (350031/500000)⟩, ⟨58, false, (216849/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 21, 22, 23, 25, 28, 34, 35, 39, 41, 43, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 61, 62, 63, 65, 66, 69, 70, 72, 73, 74, 76, 77, 79, 80, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 222, [3, 52, 12, 27, 0, 39, 46], ⟨47, true, (368257/1000000)⟩⟩, ⟨.polynomial 223, [41, 40, 25, 0, 21, 14, 17], ⟨467, true, (50767/250000)⟩⟩, ⟨.polynomial 149, [38, 15, 46, 4, 37, 29, 45], ⟨247, true, (375643/1000000)⟩⟩, ⟨.polynomial 224, [57, 0, 20, 5, 45, 16, 7], ⟨123, true, (106949/200000)⟩⟩, ⟨.polynomial 225, [47, 8, 49, 6, 58, 31, 17], ⟨356, false, (71691/125000)⟩⟩, ⟨.polynomial 225, [48, 9, 50, 7, 59, 32, 39], ⟨147, false, (6823/40000)⟩⟩, ⟨.polynomial 226, [40, 45, 27, 33, 39, 4, 21], ⟨568, true, (73049/125000)⟩⟩, ⟨.polynomial 227, [55, 11, 41, 59, 15, 34, 9], ⟨569, false, (20463/62500)⟩⟩]
def state83 : List Endpoint := [⟨569, false, (20463/62500)⟩, ⟨568, true, (73049/125000)⟩, ⟨147, false, (6823/40000)⟩, ⟨356, false, (71691/125000)⟩, ⟨123, true, (106949/200000)⟩, ⟨247, true, (375643/1000000)⟩, ⟨467, true, (50767/250000)⟩, ⟨47, true, (368257/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 228, [0, 2, 58, 35, 59, 6, 60], ⟨156, false, (18253/62500)⟩⟩, ⟨.polynomial 228, [54, 61, 59, 36, 60, 7, 3], ⟨569, true, (321441/1000000)⟩⟩, ⟨.polynomial 228, [2, 4, 55, 62, 60, 37, 8], ⟨159, false, (24503/250000)⟩⟩, ⟨.polynomial 229, [57, 15, 4, 63, 21, 38, 1], ⟨478, false, (123733/1000000)⟩⟩, ⟨.polynomial 230, [67, 44, 41, 68, 18, 65, 0], ⟨35, true, (152479/200000)⟩⟩, ⟨.polynomial 231, [68, 44, 70, 69, 18, 66, 1], ⟨235, true, (163349/250000)⟩⟩, ⟨.polynomial 231, [32, 2, 69, 45, 71, 70, 67], ⟨237, false, (491889/1000000)⟩⟩, ⟨.polynomial 232, [58, 3, 38, 71, 70, 45, 68], ⟨137, false, (505501/1000000)⟩⟩]
def state84 : List Endpoint := [⟨137, false, (505501/1000000)⟩, ⟨237, false, (491889/1000000)⟩, ⟨235, true, (163349/250000)⟩, ⟨35, true, (152479/200000)⟩, ⟨478, false, (123733/1000000)⟩, ⟨159, false, (24503/250000)⟩, ⟨569, true, (321441/1000000)⟩, ⟨156, false, (18253/62500)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨137, false, (505501/1000000)⟩, ⟨237, false, (491889/1000000)⟩, ⟨235, true, (163349/250000)⟩, ⟨35, true, (152479/200000)⟩, ⟨478, false, (123733/1000000)⟩, ⟨159, false, (24503/250000)⟩, ⟨569, true, (321441/1000000)⟩, ⟨156, false, (18253/62500)⟩, ⟨356, false, (71691/125000)⟩, ⟨123, true, (106949/200000)⟩, ⟨13, true, (136077/250000)⟩, ⟨58, true, (845069/1000000)⟩, ⟨378, true, (171501/1000000)⟩, ⟨367, true, (360941/1000000)⟩, ⟨459, true, (18317/50000)⟩, ⟨349, true, (535177/1000000)⟩, ⟨37, false, (568191/1000000)⟩, ⟨38, true, (65207/500000)⟩, ⟨149, true, (184097/1000000)⟩, ⟨578, true, (13403/100000)⟩, ⟨567, true, (51883/500000)⟩, ⟨57, true, (129613/1000000)⟩, ⟨148, true, (71217/200000)⟩, ⟨358, true, (221913/1000000)⟩, ⟨17, true, (470193/1000000)⟩, ⟨15, true, (131309/250000)⟩, ⟨78, false, (604261/1000000)⟩, ⟨135, false, (393713/500000)⟩, ⟨125, true, (79681/125000)⟩, ⟨459, false, (192662108907/500000000000)⟩, ⟨58, false, (216849/250000)⟩, ⟨169, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 17, 19, 23, 25, 27, 30, 35, 38, 41, 42, 44, 45, 46, 49, 53, 54, 57, 59, 60, 63, 65, 66, 68, 69, 71, 72, 73] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 233, [8, 4, 20, 35, 13, 33, 34], ⟨468, false, (298351/1000000)⟩⟩, ⟨.polynomial 234, [32, 34, 7, 23, 6, 0, 8], ⟨489, true, (32141/100000)⟩⟩, ⟨.polynomial 235, [5, 20, 27, 17, 12, 16, 29], ⟨49, true, (157691/200000)⟩⟩, ⟨.polynomial 236, [6, 35, 37, 0, 24, 18, 32], ⟨37, true, (22173/40000)⟩⟩, ⟨.polynomial 236, [7, 36, 38, 1, 25, 19, 20], ⟨459, true, (375921/1000000)⟩⟩, ⟨.polynomial 150, [8, 3, 28, 2, 22, 0, 35], ⟨349, true, (540739/1000000)⟩⟩, ⟨.polynomial 237, [16, 38, 30, 0, 2, 24, 6], ⟨49, true, (804987/1000000)⟩⟩, ⟨.polynomial 238, [3, 5, 19, 0, 24, 39, 33], ⟨349, true, (543391/1000000)⟩⟩]
def state85 : List Endpoint := [⟨349, true, (543391/1000000)⟩, ⟨49, true, (804987/1000000)⟩, ⟨349, true, (540739/1000000)⟩, ⟨459, true, (375921/1000000)⟩, ⟨37, true, (22173/40000)⟩, ⟨49, true, (157691/200000)⟩, ⟨489, true, (32141/100000)⟩, ⟨468, false, (298351/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 239, [29, 6, 27, 1, 19, 40, 34], ⟨459, true, (94389/250000)⟩⟩, ⟨.polynomial 240, [11, 27, 37, 1, 18, 0, 36], ⟨249, true, (424527/500000)⟩⟩, ⟨.polynomial 37, [11, 39, 44, 0, 46, 2, 42], ⟨235, false, (129117/200000)⟩⟩]
def state86 : List Endpoint := [⟨235, false, (129117/200000)⟩, ⟨249, true, (424527/500000)⟩, ⟨459, true, (94389/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hEQS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact false_of_endpoints (index := areaIndex (2,3,5))
    (l := 13) (u := 0) (low := (163349/250000)) (high := (129117/200000))
    hstate86 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHQ hAPS hBFQ hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmpp
