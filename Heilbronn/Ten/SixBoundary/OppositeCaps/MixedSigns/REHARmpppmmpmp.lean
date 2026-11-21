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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmpm

/-! The scalar contradiction of the HA/RE route Rmpppmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmpmp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1784808567/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((180041421893/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((4143105571/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-567401269/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-56795910957/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((48753309/800000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-69430294741/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-197307660213/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10540549097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-159625567637/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1936120321/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((14438257059/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((26896671853/40000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673456777929/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (0,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨168, false, (26826251287/50000000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨145, false, (240926754207/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (5880528427/10000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨345, false, (91546603457/200000000000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨127, false, (116173388239/200000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨123, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨17, false, (104254968057/200000000000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨14, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨29, false, (1168033694353/2200000000000)⟩, ⟨24, false, (1670242589/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (49543341379/500000000000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (946503579513/2750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (40574446263/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (26826251287/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((26826251287/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (26272820817/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((26272820817/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (240926754207/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((240926754207/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (5880528427/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5880528427/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (174373/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((174373/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (91546603457/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((91546603457/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (87252462161/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((87252462161/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1242461728033/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1242461728033/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (41136901287/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((41136901287/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (116173388239/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((116173388239/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (16543238529/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((16543238529/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (33056505533/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((33056505533/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (174373/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((174373/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (32755444931/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((32755444931/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87623/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87623/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (4736488683/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((4736488683/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (149619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((149619/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (104254968057/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((104254968057/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87623/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87623/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (149619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((149619/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (149619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((149619/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (673456777929/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673456777929/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (461202013391/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((461202013391/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65510230293/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65510230293/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1168033694353/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1168033694353/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1670242589/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1670242589/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (62981306417/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-62981306417/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (49543341379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-49543341379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (25627/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25627/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (108453396543/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-108453396543/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (714154435513/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-714154435513/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (259073245793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-259073245793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (946503579513/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-946503579513/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (20650172799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-20650172799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (40574446263/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-40574446263/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(-1,[12, 168]), (1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (-1,[126, 148]), (1,[128, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (1,[128, 169]), (-1,[129, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 3 0 1 7 8
def clause : Clause := [[(-1,[17, 238]), (-1,[178, 23]), (-1,[78, 123]), (1,[18, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (-1,[678, 12]), (-1,[78, 126]), (1,[68, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 2 1 6 8
def clause : Clause := [[(-1,[126, 478]), (-1,[168, 247]), (1,[268, 147]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (-1,[128, 67]), (1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 2 4 1 6
def clause : Clause := [[(-1,[124, 678]), (1,[146, 278]), (-1,[126, 478]), (-1,[246, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,8,9)
def clause : Clause := [[(-1,[18]), (1,[89]), (1,[19]), (-1,[189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 4 1 6 7 8
def clause : Clause := [[(1,[167, 48]), (-1,[678, 14]), (-1,[178, 46]), (-1,[168, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (1,[456, 18]), (-1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportQuad (8,1,0,2) [6, 7] true 2
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (-1,[189]), (1,[169]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (8,1,0,2) [6, 7] true 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    signed_clause hs C102.terms (by
      have h := p.upper_area.1
      norm_num [C102.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 77, 40], ⟨45, true, (142543/500000)⟩⟩, ⟨.polynomial 1, [20, 78, 69], ⟨568, false, (69023/100000)⟩⟩, ⟨.polynomial 2, [19, 75, 33], ⟨68, false, (75219/200000)⟩⟩, ⟨.polynomial 3, [16, 63, 59], ⟨146, false, (99973/200000)⟩⟩, ⟨.polynomial 4, [17, 63, 59], ⟨147, false, (99973/200000)⟩⟩, ⟨.polynomial 5, [14, 61, 36], ⟨268, false, (450739/1000000)⟩⟩, ⟨.polynomial 6, [95, 77, 93, 88, 30], ⟨28, true, (113179/1000000)⟩⟩, ⟨.polynomial 7, [91, 84, 90, 87, 29], ⟨36, true, (151867/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (151867/1000000)⟩, ⟨28, true, (113179/1000000)⟩, ⟨268, false, (450739/1000000)⟩, ⟨147, false, (99973/200000)⟩, ⟨146, false, (99973/200000)⟩, ⟨68, false, (75219/200000)⟩, ⟨568, false, (69023/100000)⟩, ⟨45, true, (142543/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 78, 82, 79, 23], ⟨15, true, (147317/1000000)⟩⟩, ⟨.polynomial 9, [82, 75, 80, 78, 27], ⟨68, true, (140407/1000000)⟩⟩, ⟨.polynomial 10, [60, 52, 58, 55, 13], ⟨347, true, (104839/1000000)⟩⟩, ⟨.polynomial 11, [61, 50, 60, 52, 17], ⟨148, true, (32827/250000)⟩⟩, ⟨.polynomial 12, [87, 50, 86, 51, 34], ⟨589, true, (108679/1000000)⟩⟩, ⟨.polynomial 13, [64, 46, 60, 51, 15], ⟨359, true, (128651/1000000)⟩⟩, ⟨.polynomial 14, [101, 45, 85, 70, 23], ⟨16, true, (21997/200000)⟩⟩, ⟨.polynomial 15, [76, 46, 71, 3, 24], ⟨146, true, (125093/500000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (125093/500000)⟩, ⟨16, true, (21997/200000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨589, true, (108679/1000000)⟩, ⟨148, true, (32827/250000)⟩, ⟨347, true, (104839/1000000)⟩, ⟨68, true, (140407/1000000)⟩, ⟨15, true, (147317/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 49, 69, 50, 28], ⟨189, true, (46103/250000)⟩⟩, ⟨.polynomial 17, [73, 0, 70, 48, 26], ⟨169, true, (115457/1000000)⟩⟩, ⟨.polynomial 18, [3, 47, 87, 49, 15], ⟨167, true, (96187/1000000)⟩⟩, ⟨.polynomial 19, [98, 74, 91, 78, 14], ⟨27, true, (12977/125000)⟩⟩, ⟨.polynomial 20, [13, 64, 91, 82, 29], ⟨38, true, (29207/250000)⟩⟩, ⟨.polynomial 21, [0, 60, 96, 70, 41], ⟨358, true, (50399/500000)⟩⟩, ⟨.polynomial 22, [100, 56, 93, 61, 41], ⟨148, true, (173927/1000000)⟩⟩, ⟨.polynomial 23, [101, 10, 87, 62, 42], ⟨489, true, (108263/1000000)⟩⟩]
def state2 : List Endpoint := [⟨489, true, (108263/1000000)⟩, ⟨148, true, (173927/1000000)⟩, ⟨358, true, (50399/500000)⟩, ⟨38, true, (29207/250000)⟩, ⟨27, true, (12977/125000)⟩, ⟨167, true, (96187/1000000)⟩, ⟨169, true, (115457/1000000)⟩, ⟨189, true, (46103/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 53, 14, 54, 24], ⟨78, true, (72317/500000)⟩⟩, ⟨.polynomial 25, [0, 8, 89, 55, 42], ⟨789, true, (15241/125000)⟩⟩, ⟨.polynomial 26, [88, 3, 80, 75, 30], ⟨248, true, (137261/1000000)⟩⟩, ⟨.polynomial 27, [108, 60, 97, 13, 30], ⟨59, true, (110879/1000000)⟩⟩, ⟨.polynomial 28, [86, 61, 81, 66, 29], ⟨259, true, (60663/500000)⟩⟩, ⟨.polynomial 29, [92, 109, 75, 117, 85, 113, 50], ⟨236, true, (1872/15625)⟩⟩, ⟨.polynomial 30, [75, 2, 72, 21, 73, 106, 55], ⟨179, true, (116311/1000000)⟩⟩, ⟨.polynomial 31, [63, 10, 73, 106, 17, 6, 46], ⟨357, true, (53647/500000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (53647/500000)⟩, ⟨179, true, (116311/1000000)⟩, ⟨236, true, (1872/15625)⟩, ⟨259, true, (60663/500000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨248, true, (137261/1000000)⟩, ⟨789, true, (15241/125000)⟩, ⟨78, true, (72317/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 94, 62, 121, 7, 95, 49], ⟨237, true, (50093/500000)⟩⟩, ⟨.polynomial 33, [102, 87, 62, 120, 8, 89, 43], ⟨68, true, (149159/1000000)⟩⟩, ⟨.polynomial 34, [33, 80, 111, 84, 114, 81, 58], ⟨456, true, (19101/100000)⟩⟩, ⟨.polynomial 35, [112, 80, 104, 82, 111, 81, 59], ⟨567, true, (129791/1000000)⟩⟩, ⟨.polynomial 36, [20, 98, 92, 85, 96, 80, 49], ⟨368, true, (125887/1000000)⟩⟩, ⟨.polynomial 37, [93, 72, 68, 96, 91, 74, 31], ⟨147, true, (43989/200000)⟩⟩, ⟨.polynomial 38, [125, 67, 92, 107, 31, 19, 55], ⟨267, true, (28097/250000)⟩⟩, ⟨.polynomial 39, [122, 68, 17, 108, 18, 3, 58], ⟨367, true, (50831/500000)⟩⟩]
def state4 : List Endpoint := [⟨367, true, (50831/500000)⟩, ⟨267, true, (28097/250000)⟩, ⟨147, true, (43989/200000)⟩, ⟨368, true, (125887/1000000)⟩, ⟨567, true, (129791/1000000)⟩, ⟨456, true, (19101/100000)⟩, ⟨68, true, (149159/1000000)⟩, ⟨237, true, (50093/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨367, true, (50831/500000)⟩, ⟨267, true, (28097/250000)⟩, ⟨147, true, (43989/200000)⟩, ⟨368, true, (125887/1000000)⟩, ⟨567, true, (129791/1000000)⟩, ⟨456, true, (19101/100000)⟩, ⟨68, true, (149159/1000000)⟩, ⟨237, true, (50093/500000)⟩, ⟨357, true, (53647/500000)⟩, ⟨179, true, (116311/1000000)⟩, ⟨236, true, (1872/15625)⟩, ⟨259, true, (60663/500000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨248, true, (137261/1000000)⟩, ⟨789, true, (15241/125000)⟩, ⟨78, true, (72317/500000)⟩, ⟨489, true, (108263/1000000)⟩, ⟨148, true, (173927/1000000)⟩, ⟨358, true, (50399/500000)⟩, ⟨38, true, (29207/250000)⟩, ⟨27, true, (12977/125000)⟩, ⟨167, true, (96187/1000000)⟩, ⟨169, true, (115457/1000000)⟩, ⟨189, true, (46103/250000)⟩, ⟨146, true, (125093/500000)⟩, ⟨16, true, (21997/200000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨589, true, (108679/1000000)⟩, ⟨347, true, (104839/1000000)⟩, ⟨36, true, (151867/1000000)⟩, ⟨146, false, (99973/200000)⟩, ⟨568, false, (69023/100000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨123, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨29, false, (1168033694353/2200000000000)⟩, ⟨24, false, (1670242589/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 36, 38, 41, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 94, 96, 97, 99, 100, 101, 102, 104, 105, 107, 109, 110, 111, 115, 116, 117, 119, 120, 121, 123, 125, 126, 127, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 53, 8, 6, 86, 3, 31], ⟨37, true, (167579/1000000)⟩⟩, ⟨.polynomial 41, [78, 54, 74, 58, 77, 55, 31], ⟨278, true, (198329/1000000)⟩⟩, ⟨.polynomial 42, [91, 89, 7], ⟨45, true, (37701/100000)⟩⟩, ⟨.polynomial 43, [90, 85, 7], ⟨57, true, (315791/1000000)⟩⟩, ⟨.polynomial 44, [47, 19, 58], ⟨17, false, (510461/1000000)⟩⟩, ⟨.polynomial 45, [89, 47, 46], ⟨189, false, (30641/50000)⟩⟩, ⟨.polynomial 46, [13, 80, 14], ⟨235, true, (939/3125)⟩⟩, ⟨.polynomial 47, [17, 80, 73], ⟨123, true, (19113/62500)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (19113/62500)⟩, ⟨235, true, (939/3125)⟩, ⟨189, false, (30641/50000)⟩, ⟨17, false, (510461/1000000)⟩, ⟨57, true, (315791/1000000)⟩, ⟨45, true, (37701/100000)⟩, ⟨278, true, (198329/1000000)⟩, ⟨37, true, (167579/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [83, 9, 67], ⟨246, true, (74597/250000)⟩⟩, ⟨.polynomial 49, [82, 10, 30], ⟨127, true, (12063/40000)⟩⟩, ⟨.polynomial 50, [83, 81, 32], ⟨129, true, (301457/1000000)⟩⟩, ⟨.polynomial 51, [39, 11, 70], ⟨346, true, (299501/1000000)⟩⟩, ⟨.polynomial 52, [77, 75, 21], ⟨139, true, (302311/1000000)⟩⟩, ⟨.polynomial 53, [13, 76, 65], ⟨369, true, (143831/500000)⟩⟩, ⟨.polynomial 54, [35, 68, 67], ⟨168, true, (282187/1000000)⟩⟩, ⟨.polynomial 55, [68, 67, 29], ⟨689, true, (38491/125000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (38491/125000)⟩, ⟨168, true, (282187/1000000)⟩, ⟨369, true, (143831/500000)⟩, ⟨139, true, (302311/1000000)⟩, ⟨346, true, (299501/1000000)⟩, ⟨129, true, (301457/1000000)⟩, ⟨127, true, (12063/40000)⟩, ⟨246, true, (74597/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [6, 51], ⟨279, true, (8443/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [68, 92, 105, 37, 29, 28, 77], ⟨579, true, (99431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 89, 99, 111, 14, 92, 0], ⟨567, true, (133151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 27, 15, 18, 102, 6, 74], ⟨179, true, (168481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [67, 6, 101, 49, 17, 90, 80], ⟨456, true, (1939/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [68, 84, 101, 20, 106, 39, 48], ⟨578, true, (84081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [68, 1, 109, 111, 69, 90, 48], ⟨369, false, (276663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [69, 2, 110, 112, 67, 84], ⟨568, false, (77673/125000)⟩⟩]
def state7 : List Endpoint := [⟨568, false, (77673/125000)⟩, ⟨369, false, (276663/500000)⟩, ⟨578, true, (84081/500000)⟩, ⟨456, true, (1939/10000)⟩, ⟨179, true, (168481/1000000)⟩, ⟨567, true, (133151/1000000)⟩, ⟨579, true, (99431/1000000)⟩, ⟨279, true, (8443/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [70, 3, 111, 113, 65, 40, 51], ⟨689, false, (604269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 3, 40, 21, 120, 18, 103], ⟨237, true, (127247/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [21, 47, 108, 51, 110, 41], ⟨68, true, (157601/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [22, 48, 109, 52, 122, 19, 1], ⟨236, true, (2783/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 13, 1, 53, 25, 90, 89], ⟨456, true, (51883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 95, 102, 1, 40, 55, 84], ⟨569, true, (51041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [69, 54, 103, 21, 43, 102], ⟨268, true, (63039/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 55, 104, 22, 109, 100, 95], ⟨368, true, (9791/62500)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (9791/62500)⟩, ⟨268, true, (63039/250000)⟩, ⟨569, true, (51041/500000)⟩, ⟨456, true, (51883/250000)⟩, ⟨236, true, (2783/20000)⟩, ⟨68, true, (157601/1000000)⟩, ⟨237, true, (127247/1000000)⟩, ⟨689, false, (604269/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (9791/62500)⟩, ⟨268, true, (63039/250000)⟩, ⟨569, true, (51041/500000)⟩, ⟨456, true, (51883/250000)⟩, ⟨236, true, (2783/20000)⟩, ⟨68, true, (157601/1000000)⟩, ⟨689, false, (604269/1000000)⟩, ⟨568, false, (77673/125000)⟩, ⟨369, false, (276663/500000)⟩, ⟨578, true, (84081/500000)⟩, ⟨179, true, (168481/1000000)⟩, ⟨567, true, (133151/1000000)⟩, ⟨279, true, (8443/62500)⟩, ⟨689, true, (38491/125000)⟩, ⟨168, true, (282187/1000000)⟩, ⟨346, true, (299501/1000000)⟩, ⟨129, true, (301457/1000000)⟩, ⟨127, true, (12063/40000)⟩, ⟨246, true, (74597/250000)⟩, ⟨123, true, (19113/62500)⟩, ⟨189, false, (30641/50000)⟩, ⟨278, true, (198329/1000000)⟩, ⟨367, true, (50831/500000)⟩, ⟨267, true, (28097/250000)⟩, ⟨147, true, (43989/200000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨248, true, (137261/1000000)⟩, ⟨789, true, (15241/125000)⟩, ⟨489, true, (108263/1000000)⟩, ⟨148, true, (173927/1000000)⟩, ⟨38, true, (29207/250000)⟩, ⟨167, true, (96187/1000000)⟩, ⟨189, true, (46103/250000)⟩, ⟨146, true, (125093/500000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨36, true, (151867/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 26, 30, 32, 33, 34, 44, 45, 46, 48, 49, 51, 53, 55, 56, 58, 61, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 119, 120, 121, 122, 124, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [43, 33, 70, 18, 43], ⟨146, false, (480477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [44, 34, 71, 19, 41, 30], ⟨168, false, (108713/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [45, 35, 72, 20, 41, 38], ⟨169, false, (181093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [46, 27, 20, 75, 77, 71, 66], ⟨378, true, (2821/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [45, 13, 25, 75, 73, 6, 17], ⟨679, true, (59671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [45, 19, 6, 75, 90, 83], ⟨16, true, (22069/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [46, 20, 7, 76, 49, 32], ⟨246, false, (11469/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [47, 21, 8, 77, 47], ⟨268, false, (6993/15625)⟩⟩]
def state9 : List Endpoint := [⟨268, false, (6993/15625)⟩, ⟨246, false, (11469/25000)⟩, ⟨16, true, (22069/200000)⟩, ⟨679, true, (59671/500000)⟩, ⟨378, true, (2821/25000)⟩, ⟨169, false, (181093/500000)⟩, ⟨168, false, (108713/250000)⟩, ⟨146, false, (480477/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,1, false⟩, [48, 22, 9, 78, 81, 37], ⟨146, true, (257691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [49, 23, 10, 79, 25, 41], ⟨169, true, (1553/12500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [18, 5, 72, 32, 78, 67, 38], ⟨478, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [9, 64, 65, 42, 89, 16], ⟨78, true, (11383/62500)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [10, 65, 66, 43, 31, 16, 86], ⟨237, true, (74191/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [11, 66, 67, 44, 10, 33], ⟨179, false, (428157/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [20, 41, 9, 67, 49, 44, 97], ⟨37, true, (212727/1000000)⟩⟩, ⟨.polynomial 57, [88, 54], ⟨249, true, (390287/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (390287/1000000)⟩, ⟨37, true, (212727/1000000)⟩, ⟨179, false, (428157/1000000)⟩, ⟨237, true, (74191/500000)⟩, ⟨78, true, (11383/62500)⟩, ⟨478, true, (63533/500000)⟩, ⟨169, true, (1553/12500)⟩, ⟨146, true, (257691/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [92, 38], ⟨35, true, (87689/125000)⟩⟩, ⟨.polynomial 59, [93, 39], ⟨39, true, (87689/125000)⟩⟩, ⟨.polynomial 60, [76, 49], ⟨124, true, (696037/1000000)⟩⟩, ⟨.polynomial 61, [42, 72], ⟨128, true, (356119/500000)⟩⟩, ⟨.polynomial 0, [102, 100, 23], ⟨45, true, (98383/250000)⟩⟩, ⟨.polynomial 62, [103, 15, 12], ⟨14, true, (115259/250000)⟩⟩, ⟨.polynomial 63, [103, 10, 11], ⟨48, true, (201097/500000)⟩⟩, ⟨.polynomial 64, [103, 99, 34], ⟨57, true, (319151/1000000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (319151/1000000)⟩, ⟨48, true, (201097/500000)⟩, ⟨14, true, (115259/250000)⟩, ⟨45, true, (98383/250000)⟩, ⟨128, true, (356119/500000)⟩, ⟨124, true, (696037/1000000)⟩, ⟨39, true, (87689/125000)⟩, ⟨35, true, (87689/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [71, 12, 33], ⟨57, false, (26297/50000)⟩⟩, ⟨.polynomial 66, [71, 13, 79], ⟨17, false, (472967/1000000)⟩⟩, ⟨.polynomial 67, [30, 96, 91], ⟨123, true, (6503/20000)⟩⟩, ⟨.polynomial 68, [14, 39, 89], ⟨239, true, (37647/100000)⟩⟩, ⟨.polynomial 69, [98, 97, 18], ⟨129, true, (1939/6250)⟩⟩, ⟨.polynomial 70, [93, 25, 83], ⟨138, true, (7471/25000)⟩⟩, ⟨.polynomial 71, [94, 92, 40], ⟨139, true, (354481/1000000)⟩⟩, ⟨.polynomial 72, [53, 93, 26], ⟨369, true, (78501/250000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (78501/250000)⟩, ⟨139, true, (354481/1000000)⟩, ⟨138, true, (7471/25000)⟩, ⟨129, true, (1939/6250)⟩, ⟨239, true, (37647/100000)⟩, ⟨123, true, (6503/20000)⟩, ⟨17, false, (472967/1000000)⟩, ⟨57, false, (26297/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨369, true, (78501/250000)⟩, ⟨139, true, (354481/1000000)⟩, ⟨138, true, (7471/25000)⟩, ⟨129, true, (1939/6250)⟩, ⟨239, true, (37647/100000)⟩, ⟨123, true, (6503/20000)⟩, ⟨17, false, (472967/1000000)⟩, ⟨57, false, (26297/50000)⟩, ⟨57, true, (319151/1000000)⟩, ⟨48, true, (201097/500000)⟩, ⟨14, true, (115259/250000)⟩, ⟨45, true, (98383/250000)⟩, ⟨128, true, (356119/500000)⟩, ⟨124, true, (696037/1000000)⟩, ⟨39, true, (87689/125000)⟩, ⟨35, true, (87689/125000)⟩, ⟨249, true, (390287/1000000)⟩, ⟨37, true, (212727/1000000)⟩, ⟨179, false, (428157/1000000)⟩, ⟨78, true, (11383/62500)⟩, ⟨478, true, (63533/500000)⟩, ⟨268, false, (6993/15625)⟩, ⟨246, false, (11469/25000)⟩, ⟨16, true, (22069/200000)⟩, ⟨679, true, (59671/500000)⟩, ⟨378, true, (2821/25000)⟩, ⟨168, false, (108713/250000)⟩, ⟨146, false, (480477/1000000)⟩, ⟨368, true, (9791/62500)⟩, ⟨568, false, (77673/125000)⟩, ⟨578, true, (84081/500000)⟩, ⟨168, true, (282187/1000000)⟩, ⟨346, true, (299501/1000000)⟩, ⟨246, true, (74597/250000)⟩, ⟨189, false, (30641/50000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨148, true, (173927/1000000)⟩, ⟨38, true, (29207/250000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 39, 41, 46, 47, 50, 52, 57, 61, 62, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [60, 20, 56], ⟨468, true, (156533/500000)⟩⟩, ⟨.polynomial 74, [86, 76, 84, 38, 54], ⟨28, true, (115839/1000000)⟩⟩, ⟨.polynomial 75, [17, 78, 19, 82, 9], ⟨36, true, (161661/1000000)⟩⟩, ⟨.polynomial 76, [0, 38, 17, 83, 58], ⟨69, true, (9497/100000)⟩⟩, ⟨.polynomial 9, [27, 23, 82, 80, 10], ⟨68, true, (178953/1000000)⟩⟩, ⟨.polynomial 77, [74, 6, 73, 7, 45], ⟨389, true, (126823/1000000)⟩⟩, ⟨.polynomial 12, [85, 67, 41, 68, 58], ⟨589, true, (27787/250000)⟩⟩, ⟨.polynomial 78, [20, 65, 10, 70, 52], ⟨149, true, (12643/100000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (12643/100000)⟩, ⟨589, true, (27787/250000)⟩, ⟨389, true, (126823/1000000)⟩, ⟨68, true, (178953/1000000)⟩, ⟨69, true, (9497/100000)⟩, ⟨36, true, (161661/1000000)⟩, ⟨28, true, (115839/1000000)⟩, ⟨468, true, (156533/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [21, 39, 79, 44, 51], ⟨146, true, (25839/100000)⟩⟩, ⟨.polynomial 16, [21, 67, 12, 68, 54], ⟨189, true, (198369/1000000)⟩⟩, ⟨.polynomial 17, [81, 0, 13, 41, 53], ⟨169, true, (12883/100000)⟩⟩, ⟨.polynomial 20, [9, 13, 89, 85, 54], ⟨38, true, (120523/1000000)⟩⟩, ⟨.polynomial 21, [0, 74, 91, 81, 63], ⟨358, true, (50629/500000)⟩⟩, ⟨.polynomial 22, [22, 72, 91, 75, 63], ⟨148, true, (109101/500000)⟩⟩, ⟨.polynomial 24, [92, 70, 9, 71, 40], ⟨78, true, (93347/500000)⟩⟩, ⟨.polynomial 25, [0, 5, 90, 72, 64], ⟨789, true, (135779/1000000)⟩⟩]
def state14 : List Endpoint := [⟨789, true, (135779/1000000)⟩, ⟨78, true, (93347/500000)⟩, ⟨148, true, (109101/500000)⟩, ⟨358, true, (50629/500000)⟩, ⟨38, true, (120523/1000000)⟩, ⟨169, true, (12883/100000)⟩, ⟨189, true, (198369/1000000)⟩, ⟨146, true, (25839/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [93, 9, 91, 74, 50], ⟨59, true, (122187/1000000)⟩⟩, ⟨.polynomial 28, [33, 75, 20, 78, 56], ⟨259, true, (2131/15625)⟩⟩, ⟨.polynomial 80, [74, 28, 75, 100, 49, 99, 69], ⟨167, true, (20791/200000)⟩⟩, ⟨.polynomial 81, [51, 2, 19, 30, 87, 99, 74], ⟨469, true, (210481/1000000)⟩⟩, ⟨.polynomial 35, [100, 85, 96, 87, 28, 86, 74], ⟨567, true, (135491/1000000)⟩⟩, ⟨.polynomial 82, [100, 85, 14, 38, 4, 46, 68], ⟨357, true, (116377/1000000)⟩⟩, ⟨.polynomial 37, [93, 42, 53, 95, 34, 82, 43], ⟨147, true, (116521/500000)⟩⟩, ⟨.polynomial 83, [34, 54, 103, 9, 105, 82, 72], ⟨456, true, (53679/250000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (53679/250000)⟩, ⟨147, true, (116521/500000)⟩, ⟨357, true, (116377/1000000)⟩, ⟨567, true, (135491/1000000)⟩, ⟨469, true, (210481/1000000)⟩, ⟨167, true, (20791/200000)⟩, ⟨259, true, (2131/15625)⟩, ⟨59, true, (122187/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [108, 80, 36, 100, 22, 5, 73], ⟨267, true, (581/5000)⟩⟩, ⟨.polynomial 84, [13, 49, 19, 101, 39, 81, 72], ⟨367, true, (104331/1000000)⟩⟩, ⟨.polynomial 40, [41, 82, 4, 21, 34, 54, 55], ⟨37, true, (27371/125000)⟩⟩, ⟨.polynomial 41, [40, 83, 98, 47, 60, 84, 54], ⟨278, true, (217073/1000000)⟩⟩, ⟨.polynomial 42, [110, 108, 4], ⟨45, true, (100179/250000)⟩⟩, ⟨.polynomial 85, [111, 25, 9], ⟨49, true, (398451/1000000)⟩⟩, ⟨.polynomial 43, [110, 106, 9], ⟨57, true, (321491/1000000)⟩⟩, ⟨.polynomial 86, [54, 107, 12], ⟨17, true, (3073/10000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (3073/10000)⟩, ⟨57, true, (321491/1000000)⟩, ⟨49, true, (398451/1000000)⟩, ⟨45, true, (100179/250000)⟩, ⟨278, true, (217073/1000000)⟩, ⟨37, true, (27371/125000)⟩, ⟨367, true, (104331/1000000)⟩, ⟨267, true, (581/5000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [81, 17, 89], ⟨17, false, (468401/1000000)⟩⟩, ⟨.polynomial 87, [109, 29, 57], ⟨79, true, (19207/62500)⟩⟩, ⟨.polynomial 88, [29, 30, 81], ⟨689, false, (602307/1000000)⟩⟩, ⟨.polynomial 48, [108, 10, 95], ⟨246, true, (1511/5000)⟩⟩, ⟨.polynomial 49, [107, 11, 17], ⟨127, true, (62631/200000)⟩⟩, ⟨.polynomial 50, [108, 107, 26], ⟨129, true, (31483/100000)⟩⟩, ⟨.polynomial 89, [17, 68, 94], ⟨568, true, (396653/1000000)⟩⟩, ⟨.polynomial 54, [20, 96, 95], ⟨168, true, (57991/200000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (57991/200000)⟩, ⟨568, true, (396653/1000000)⟩, ⟨129, true, (31483/100000)⟩, ⟨127, true, (62631/200000)⟩, ⟨246, true, (1511/5000)⟩, ⟨689, false, (602307/1000000)⟩, ⟨79, true, (19207/62500)⟩, ⟨17, false, (468401/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨168, true, (57991/200000)⟩, ⟨568, true, (396653/1000000)⟩, ⟨129, true, (31483/100000)⟩, ⟨127, true, (62631/200000)⟩, ⟨246, true, (1511/5000)⟩, ⟨689, false, (602307/1000000)⟩, ⟨79, true, (19207/62500)⟩, ⟨17, false, (468401/1000000)⟩, ⟨17, true, (3073/10000)⟩, ⟨57, true, (321491/1000000)⟩, ⟨49, true, (398451/1000000)⟩, ⟨45, true, (100179/250000)⟩, ⟨278, true, (217073/1000000)⟩, ⟨37, true, (27371/125000)⟩, ⟨367, true, (104331/1000000)⟩, ⟨267, true, (581/5000)⟩, ⟨147, true, (116521/500000)⟩, ⟨357, true, (116377/1000000)⟩, ⟨167, true, (20791/200000)⟩, ⟨259, true, (2131/15625)⟩, ⟨59, true, (122187/1000000)⟩, ⟨789, true, (135779/1000000)⟩, ⟨78, true, (93347/500000)⟩, ⟨148, true, (109101/500000)⟩, ⟨358, true, (50629/500000)⟩, ⟨38, true, (120523/1000000)⟩, ⟨189, true, (198369/1000000)⟩, ⟨146, true, (25839/100000)⟩, ⟨149, true, (12643/100000)⟩, ⟨589, true, (27787/250000)⟩, ⟨389, true, (126823/1000000)⟩, ⟨68, true, (178953/1000000)⟩, ⟨468, true, (156533/500000)⟩, ⟨139, true, (354481/1000000)⟩, ⟨138, true, (7471/25000)⟩, ⟨239, true, (37647/100000)⟩, ⟨123, true, (6503/20000)⟩, ⟨128, true, (356119/500000)⟩, ⟨39, true, (87689/125000)⟩, ⟨179, false, (428157/1000000)⟩, ⟨246, false, (11469/25000)⟩, ⟨16, true, (22069/200000)⟩, ⟨679, true, (59671/500000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 39, 41, 42, 44, 45, 52, 54, 58, 62, 63, 64, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [62, 42, 21], ⟨689, true, (348121/1000000)⟩⟩, ⟨.polynomial 90, [38, 56], ⟨28, true, (118233/1000000)⟩⟩, ⟨.polynomial 91, [34, 42], ⟨248, true, (2698/15625)⟩⟩, ⟨.polynomial 56, [6, 51], ⟨279, true, (5611/40000)⟩⟩, ⟨.polynomial 92, [36, 9], ⟨489, true, (128743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 22, 14, 18, 88, 38, 69], ⟨179, true, (47249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 76, 12, 19, 91, 30, 35], ⟨578, true, (169579/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [63, 8, 38, 93, 27, 88], ⟨69, true, (98613/1000000)⟩⟩]
def state18 : List Endpoint := [⟨69, true, (98613/1000000)⟩, ⟨578, true, (169579/1000000)⟩, ⟨179, true, (47249/250000)⟩, ⟨489, true, (128743/1000000)⟩, ⟨279, true, (5611/40000)⟩, ⟨248, true, (2698/15625)⟩, ⟨28, true, (118233/1000000)⟩, ⟨689, true, (348121/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [64, 9, 39, 94, 67, 52, 38], ⟨369, false, (134639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [65, 10, 40, 95, 62, 38], ⟨689, false, (290789/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [17, 28, 92, 51, 94, 32], ⟨68, true, (181773/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [18, 29, 93, 52, 65, 50], ⟨169, false, (13781/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [67, 12, 1, 53, 23, 81, 80], ⟨456, true, (44161/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [68, 13, 2, 54, 23, 41, 8], ⟨469, true, (58051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [69, 14, 3, 55, 34, 78, 43], ⟨569, true, (106989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 0,9, false⟩, [70, 78, 37, 23, 98, 68], ⟨79, false, (525421/1000000)⟩⟩]
def state19 : List Endpoint := [⟨79, false, (525421/1000000)⟩, ⟨569, true, (106989/1000000)⟩, ⟨469, true, (58051/250000)⟩, ⟨456, true, (44161/200000)⟩, ⟨169, false, (13781/40000)⟩, ⟨68, true, (181773/1000000)⟩, ⟨689, false, (290789/500000)⟩, ⟨369, false, (134639/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [71, 79, 38, 24, 106, 52, 96], ⟨237, true, (30187/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [72, 80, 39, 25, 27, 45, 12], ⟨479, true, (40299/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [2, 60, 10, 100, 31, 56], ⟨36, true, (33053/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [3, 61, 11, 101, 109, 2, 54], ⟨236, true, (154047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [72, 47, 97, 24, 17, 57], ⟨268, true, (265289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 48, 98, 25, 101, 96, 55], ⟨368, true, (82173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [74, 49, 99, 26, 74], ⟨146, false, (95333/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [75, 50, 100, 27, 72, 46], ⟨168, false, (106633/250000)⟩⟩]
def state20 : List Endpoint := [⟨168, false, (106633/250000)⟩, ⟨146, false, (95333/200000)⟩, ⟨368, true, (82173/500000)⟩, ⟨268, true, (265289/1000000)⟩, ⟨236, true, (154047/1000000)⟩, ⟨36, true, (33053/200000)⟩, ⟨479, true, (40299/250000)⟩, ⟨237, true, (30187/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 40, 27, 103, 104, 99, 58], ⟨378, true, (28739/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [75, 18, 37, 103, 101, 10, 24], ⟨679, true, (25071/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [75, 26, 5, 103, 115, 110], ⟨16, true, (111223/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [76, 27, 6, 104, 79, 24], ⟨246, false, (17861/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [77, 28, 7, 105, 77], ⟨268, false, (54973/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [78, 29, 8, 106, 48, 93, 58], ⟨569, true, (110341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [79, 30, 9, 107, 32, 56], ⟨169, true, (133377/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [22, 5, 101, 45, 106, 63, 26], ⟨478, true, (68963/500000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (68963/500000)⟩, ⟨169, true, (133377/1000000)⟩, ⟨569, true, (110341/1000000)⟩, ⟨268, false, (54973/125000)⟩, ⟨246, false, (17861/40000)⟩, ⟨16, true, (111223/1000000)⟩, ⟨679, true, (25071/200000)⟩, ⟨378, true, (28739/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (68963/500000)⟩, ⟨169, true, (133377/1000000)⟩, ⟨569, true, (110341/1000000)⟩, ⟨268, false, (54973/125000)⟩, ⟨246, false, (17861/40000)⟩, ⟨16, true, (111223/1000000)⟩, ⟨679, true, (25071/200000)⟩, ⟨378, true, (28739/250000)⟩, ⟨168, false, (106633/250000)⟩, ⟨146, false, (95333/200000)⟩, ⟨368, true, (82173/500000)⟩, ⟨236, true, (154047/1000000)⟩, ⟨36, true, (33053/200000)⟩, ⟨479, true, (40299/250000)⟩, ⟨469, true, (58051/250000)⟩, ⟨456, true, (44161/200000)⟩, ⟨169, false, (13781/40000)⟩, ⟨68, true, (181773/1000000)⟩, ⟨689, false, (290789/500000)⟩, ⟨69, true, (98613/1000000)⟩, ⟨578, true, (169579/1000000)⟩, ⟨179, true, (47249/250000)⟩, ⟨279, true, (5611/40000)⟩, ⟨28, true, (118233/1000000)⟩, ⟨168, true, (57991/200000)⟩, ⟨246, true, (1511/5000)⟩, ⟨57, true, (321491/1000000)⟩, ⟨367, true, (104331/1000000)⟩, ⟨267, true, (581/5000)⟩, ⟨167, true, (20791/200000)⟩, ⟨59, true, (122187/1000000)⟩, ⟨789, true, (135779/1000000)⟩, ⟨148, true, (109101/500000)⟩, ⟨38, true, (120523/1000000)⟩, ⟨123, true, (6503/20000)⟩, ⟨39, true, (87689/125000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32, 36, 41, 46, 47, 50, 52, 53, 55, 57, 68, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [8, 55, 56, 29, 77, 17], ⟨78, true, (190951/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [9, 56, 57, 30, 35, 12, 74], ⟨237, true, (156927/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [10, 57, 58, 31, 18, 38], ⟨179, false, (13147/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [21, 34, 9, 58, 15, 36, 38], ⟨37, true, (111937/500000)⟩⟩, ⟨.polynomial 58, [79, 31], ⟨35, true, (704181/1000000)⟩⟩, ⟨.polynomial 59, [80, 32], ⟨39, true, (704181/1000000)⟩⟩, ⟨.polynomial 60, [65, 35], ⟨124, true, (140761/200000)⟩⟩, ⟨.polynomial 61, [35, 62], ⟨128, true, (14321/20000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (14321/20000)⟩, ⟨124, true, (140761/200000)⟩, ⟨39, true, (704181/1000000)⟩, ⟨35, true, (704181/1000000)⟩, ⟨37, true, (111937/500000)⟩, ⟨179, false, (13147/31250)⟩, ⟨237, true, (156927/1000000)⟩, ⟨78, true, (190951/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [89, 87, 23], ⟨45, true, (81361/200000)⟩⟩, ⟨.polynomial 63, [89, 8, 9], ⟨48, true, (421877/1000000)⟩⟩, ⟨.polynomial 1, [59, 89, 27], ⟨568, false, (601457/1000000)⟩⟩, ⟨.polynomial 2, [59, 16, 35], ⟨68, false, (346917/1000000)⟩⟩, ⟨.polynomial 66, [60, 11, 68], ⟨17, false, (29009/62500)⟩⟩, ⟨.polynomial 93, [88, 32, 19], ⟨79, true, (39621/125000)⟩⟩, ⟨.polynomial 67, [25, 84, 79], ⟨123, true, (340047/1000000)⟩⟩, ⟨.polynomial 68, [13, 37, 78], ⟨239, true, (195101/500000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (195101/500000)⟩, ⟨123, true, (340047/1000000)⟩, ⟨79, true, (39621/125000)⟩, ⟨17, false, (29009/62500)⟩, ⟨68, false, (346917/1000000)⟩, ⟨568, false, (601457/1000000)⟩, ⟨48, true, (421877/1000000)⟩, ⟨45, true, (81361/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 94, [88, 38, 29], ⟨249, true, (394471/1000000)⟩⟩, ⟨.polynomial 69, [87, 86, 18], ⟨129, true, (319377/1000000)⟩⟩, ⟨.polynomial 70, [82, 25, 74], ⟨138, true, (75239/250000)⟩⟩, ⟨.polynomial 71, [83, 82, 40], ⟨139, true, (93749/250000)⟩⟩, ⟨.polynomial 73, [79, 20, 75], ⟨468, true, (161963/500000)⟩⟩, ⟨.polynomial 95, [76, 27, 52], ⟨689, true, (177067/500000)⟩⟩, ⟨.polynomial 96, [101, 96, 52, 39, 71], ⟨69, true, (49503/500000)⟩⟩, ⟨.polynomial 9, [28, 22, 100, 98, 10], ⟨68, true, (184813/1000000)⟩⟩]
def state24 : List Endpoint := [⟨68, true, (184813/1000000)⟩, ⟨69, true, (49503/500000)⟩, ⟨689, true, (177067/500000)⟩, ⟨468, true, (161963/500000)⟩, ⟨139, true, (93749/250000)⟩, ⟨138, true, (75239/250000)⟩, ⟨129, true, (319377/1000000)⟩, ⟨249, true, (394471/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [92, 4, 91, 5, 63], ⟨389, true, (64821/500000)⟩⟩, ⟨.polynomial 12, [103, 85, 55, 86, 76], ⟨589, true, (11271/100000)⟩⟩, ⟨.polynomial 78, [19, 83, 8, 88, 70], ⟨149, true, (128721/1000000)⟩⟩, ⟨.polynomial 15, [20, 51, 97, 59, 69], ⟨146, true, (4261/15625)⟩⟩, ⟨.polynomial 16, [20, 85, 10, 86, 72], ⟨189, true, (202279/1000000)⟩⟩, ⟨.polynomial 18, [34, 84, 104, 53, 17], ⟨167, true, (53773/500000)⟩⟩, ⟨.polynomial 97, [100, 8, 99, 54, 33], ⟨169, true, (136203/1000000)⟩⟩, ⟨.polynomial 98, [30, 52, 17, 87, 18], ⟨789, true, (8829/62500)⟩⟩]
def state25 : List Endpoint := [⟨789, true, (8829/62500)⟩, ⟨169, true, (136203/1000000)⟩, ⟨167, true, (53773/500000)⟩, ⟨189, true, (202279/1000000)⟩, ⟨146, true, (4261/15625)⟩, ⟨149, true, (128721/1000000)⟩, ⟨589, true, (11271/100000)⟩, ⟨389, true, (64821/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 20, [55, 13, 109, 105, 74], ⟨38, true, (121697/1000000)⟩⟩, ⟨.polynomial 21, [0, 94, 111, 101, 83], ⟨358, true, (101403/1000000)⟩⟩, ⟨.polynomial 22, [24, 92, 111, 95, 83], ⟨148, true, (56319/250000)⟩⟩, ⟨.polynomial 24, [112, 90, 11, 91, 43], ⟨78, true, (95807/500000)⟩⟩, ⟨.polynomial 79, [112, 10, 110, 93, 72], ⟨59, true, (15303/125000)⟩⟩, ⟨.polynomial 28, [20, 94, 19, 97, 75], ⟨259, true, (138977/1000000)⟩⟩, ⟨.polynomial 35, [117, 102, 113, 104, 64, 103, 91], ⟨567, true, (135823/1000000)⟩⟩, ⟨.polynomial 82, [117, 102, 13, 35, 2, 46, 85], ⟨357, true, (118517/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (118517/1000000)⟩, ⟨567, true, (135823/1000000)⟩, ⟨259, true, (138977/1000000)⟩, ⟨59, true, (15303/125000)⟩, ⟨78, true, (95807/500000)⟩, ⟨148, true, (56319/250000)⟩, ⟨358, true, (101403/1000000)⟩, ⟨38, true, (121697/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [110, 40, 64, 112, 32, 99, 43], ⟨147, true, (15119/62500)⟩⟩, ⟨.polynomial 83, [32, 65, 120, 6, 122, 99, 89], ⟨456, true, (224827/1000000)⟩⟩, ⟨.polynomial 38, [124, 97, 34, 117, 65, 12, 90], ⟨267, true, (58787/500000)⟩⟩, ⟨.polynomial 84, [10, 49, 18, 118, 37, 98, 89], ⟨367, true, (105909/1000000)⟩⟩, ⟨.polynomial 40, [39, 99, 4, 20, 70, 54, 33], ⟨37, true, (233147/1000000)⟩⟩, ⟨.polynomial 41, [38, 100, 115, 45, 70, 101, 54], ⟨278, true, (223187/1000000)⟩⟩, ⟨.polynomial 99, [1, 98, 109], ⟨79, false, (512403/1000000)⟩⟩, ⟨.polynomial 42, [128, 126, 5], ⟨45, true, (410827/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (410827/1000000)⟩, ⟨79, false, (512403/1000000)⟩, ⟨278, true, (223187/1000000)⟩, ⟨37, true, (233147/1000000)⟩, ⟨367, true, (105909/1000000)⟩, ⟨267, true, (58787/500000)⟩, ⟨456, true, (224827/1000000)⟩, ⟨147, true, (15119/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨45, true, (410827/1000000)⟩, ⟨79, false, (512403/1000000)⟩, ⟨278, true, (223187/1000000)⟩, ⟨37, true, (233147/1000000)⟩, ⟨367, true, (105909/1000000)⟩, ⟨267, true, (58787/500000)⟩, ⟨147, true, (15119/62500)⟩, ⟨357, true, (118517/1000000)⟩, ⟨567, true, (135823/1000000)⟩, ⟨259, true, (138977/1000000)⟩, ⟨59, true, (15303/125000)⟩, ⟨78, true, (95807/500000)⟩, ⟨148, true, (56319/250000)⟩, ⟨358, true, (101403/1000000)⟩, ⟨789, true, (8829/62500)⟩, ⟨169, true, (136203/1000000)⟩, ⟨167, true, (53773/500000)⟩, ⟨189, true, (202279/1000000)⟩, ⟨146, true, (4261/15625)⟩, ⟨149, true, (128721/1000000)⟩, ⟨589, true, (11271/100000)⟩, ⟨389, true, (64821/500000)⟩, ⟨68, true, (184813/1000000)⟩, ⟨69, true, (49503/500000)⟩, ⟨468, true, (161963/500000)⟩, ⟨139, true, (93749/250000)⟩, ⟨138, true, (75239/250000)⟩, ⟨239, true, (195101/500000)⟩, ⟨123, true, (340047/1000000)⟩, ⟨128, true, (14321/20000)⟩, ⟨179, false, (13147/31250)⟩, ⟨237, true, (156927/1000000)⟩, ⟨569, true, (110341/1000000)⟩, ⟨246, false, (17861/40000)⟩, ⟨16, true, (111223/1000000)⟩, ⟨679, true, (25071/200000)⟩, ⟨469, true, (58051/250000)⟩, ⟨689, false, (290789/500000)⟩, ⟨578, true, (169579/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 40, 45, 46, 50, 52, 53, 54, 62, 66, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [84, 23, 36], ⟨49, true, (42421/100000)⟩⟩, ⟨.polynomial 43, [83, 79, 9], ⟨57, true, (321823/1000000)⟩⟩, ⟨.polynomial 86, [36, 80, 18], ⟨17, true, (311769/1000000)⟩⟩, ⟨.polynomial 44, [54, 14, 62], ⟨17, false, (463481/1000000)⟩⟩, ⟨.polynomial 87, [82, 27, 39], ⟨79, true, (317361/1000000)⟩⟩, ⟨.polynomial 48, [80, 10, 67], ⟨246, true, (151787/500000)⟩⟩, ⟨.polynomial 49, [79, 11, 22], ⟨127, true, (7953/25000)⟩⟩, ⟨.polynomial 50, [80, 79, 22], ⟨129, true, (322203/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (322203/1000000)⟩, ⟨127, true, (7953/25000)⟩, ⟨246, true, (151787/500000)⟩, ⟨79, true, (317361/1000000)⟩, ⟨17, false, (463481/1000000)⟩, ⟨17, true, (311769/1000000)⟩, ⟨57, true, (321823/1000000)⟩, ⟨49, true, (42421/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 89, [16, 46, 66], ⟨568, true, (199201/500000)⟩⟩, ⟨.polynomial 54, [25, 68, 67], ⟨168, true, (146773/500000)⟩⟩, ⟨.polynomial 55, [68, 45, 24], ⟨689, true, (359619/1000000)⟩⟩, ⟨.polynomial 90, [40, 62], ⟨28, true, (59433/500000)⟩⟩, ⟨.polynomial 91, [36, 45], ⟨248, true, (22817/125000)⟩⟩, ⟨.polynomial 56, [6, 57], ⟨279, true, (142499/1000000)⟩⟩, ⟨.polynomial 92, [38, 51], ⟨489, true, (139773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 22, 13, 18, 94, 40, 75], ⟨179, true, (39327/200000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (39327/200000)⟩, ⟨489, true, (139773/1000000)⟩, ⟨279, true, (142499/1000000)⟩, ⟨248, true, (22817/125000)⟩, ⟨28, true, (59433/500000)⟩, ⟨689, true, (359619/1000000)⟩, ⟨168, true, (146773/500000)⟩, ⟨568, true, (199201/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 82, 11, 19, 97, 29, 36], ⟨578, true, (170269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [69, 8, 39, 99, 27, 94], ⟨69, true, (2487/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [70, 9, 40, 100, 73, 58, 39], ⟨369, false, (531789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [71, 10, 41, 101, 68, 39], ⟨689, false, (114929/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [16, 36, 98, 54, 100, 31], ⟨68, true, (185237/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [17, 37, 99, 55, 71, 51], ⟨169, false, (170909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 12, 1, 56, 22, 87, 86], ⟨456, true, (56603/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [74, 13, 2, 57, 22, 42, 8], ⟨469, true, (246311/1000000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (246311/1000000)⟩, ⟨456, true, (56603/250000)⟩, ⟨169, false, (170909/500000)⟩, ⟨68, true, (185237/1000000)⟩, ⟨689, false, (114929/200000)⟩, ⟨369, false, (531789/1000000)⟩, ⟨69, true, (2487/25000)⟩, ⟨578, true, (170269/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [75, 83, 35, 21, 109, 69], ⟨127, false, (99633/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [76, 84, 36, 22, 24, 44, 10], ⟨479, true, (8503/50000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [27, 61, 8, 104, 112, 57, 53], ⟨236, true, (19919/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [75, 45, 100, 21, 14, 56], ⟨268, true, (268791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 46, 101, 22, 104, 99, 54], ⟨368, true, (5169/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [77, 47, 102, 23, 77], ⟨146, false, (475291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [78, 48, 103, 24, 75, 42], ⟨168, false, (424481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 37, 24, 106, 107, 102, 57], ⟨378, true, (57591/500000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (57591/500000)⟩, ⟨168, false, (424481/1000000)⟩, ⟨146, false, (475291/1000000)⟩, ⟨368, true, (5169/31250)⟩, ⟨268, true, (268791/1000000)⟩, ⟨236, true, (19919/125000)⟩, ⟨479, true, (8503/50000)⟩, ⟨127, false, (99633/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [78, 15, 34, 106, 104, 64, 21], ⟨679, true, (25531/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [78, 23, 5, 106, 118, 113], ⟨16, true, (111629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [79, 24, 6, 107, 82, 21], ⟨246, false, (88321/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [80, 25, 7, 108, 80], ⟨268, false, (436193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [81, 26, 8, 109, 45, 96, 56], ⟨569, true, (6977/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [82, 27, 9, 110, 29, 54], ⟨169, true, (4307/31250)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [19, 5, 104, 42, 109, 62, 23], ⟨478, true, (142699/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [8, 97, 98, 55, 119, 18], ⟨78, true, (24079/125000)⟩⟩]
def state32 : List Endpoint := [⟨78, true, (24079/125000)⟩, ⟨478, true, (142699/1000000)⟩, ⟨169, true, (4307/31250)⟩, ⟨569, true, (6977/62500)⟩, ⟨268, false, (436193/1000000)⟩, ⟨246, false, (88321/200000)⟩, ⟨16, true, (111629/1000000)⟩, ⟨679, true, (25531/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨78, true, (24079/125000)⟩, ⟨478, true, (142699/1000000)⟩, ⟨169, true, (4307/31250)⟩, ⟨569, true, (6977/62500)⟩, ⟨268, false, (436193/1000000)⟩, ⟨246, false, (88321/200000)⟩, ⟨16, true, (111629/1000000)⟩, ⟨679, true, (25531/200000)⟩, ⟨378, true, (57591/500000)⟩, ⟨168, false, (424481/1000000)⟩, ⟨146, false, (475291/1000000)⟩, ⟨368, true, (5169/31250)⟩, ⟨236, true, (19919/125000)⟩, ⟨479, true, (8503/50000)⟩, ⟨127, false, (99633/200000)⟩, ⟨469, true, (246311/1000000)⟩, ⟨456, true, (56603/250000)⟩, ⟨169, false, (170909/500000)⟩, ⟨68, true, (185237/1000000)⟩, ⟨689, false, (114929/200000)⟩, ⟨69, true, (2487/25000)⟩, ⟨578, true, (170269/1000000)⟩, ⟨179, true, (39327/200000)⟩, ⟨279, true, (142499/1000000)⟩, ⟨28, true, (59433/500000)⟩, ⟨168, true, (146773/500000)⟩, ⟨246, true, (151787/500000)⟩, ⟨57, true, (321823/1000000)⟩, ⟨37, true, (233147/1000000)⟩, ⟨367, true, (105909/1000000)⟩, ⟨267, true, (58787/500000)⟩, ⟨59, true, (15303/125000)⟩, ⟨148, true, (56319/250000)⟩, ⟨789, true, (8829/62500)⟩, ⟨167, true, (53773/500000)⟩, ⟨123, true, (340047/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 30, 34, 38, 43, 44, 45, 50, 52, 54, 56, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [9, 55, 56, 34, 35, 12, 73], ⟨237, true, (80831/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [10, 56, 57, 35, 18, 37], ⟨179, false, (419183/1000000)⟩⟩, ⟨.polynomial 59, [77, 31], ⟨39, true, (705759/1000000)⟩⟩, ⟨.polynomial 60, [62, 37], ⟨124, true, (176849/250000)⟩⟩, ⟨.polynomial 61, [34, 59], ⟨128, true, (44839/62500)⟩⟩, ⟨.polynomial 0, [86, 84, 21], ⟨45, true, (103103/250000)⟩⟩, ⟨.polynomial 63, [86, 6, 7], ⟨48, true, (428331/1000000)⟩⟩, ⟨.polynomial 2, [55, 13, 32], ⟨68, false, (8573/25000)⟩⟩]
def state33 : List Endpoint := [⟨68, false, (8573/25000)⟩, ⟨48, true, (428331/1000000)⟩, ⟨45, true, (103103/250000)⟩, ⟨128, true, (44839/62500)⟩, ⟨124, true, (176849/250000)⟩, ⟨39, true, (705759/1000000)⟩, ⟨179, false, (419183/1000000)⟩, ⟨237, true, (80831/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 66, [56, 8, 64], ⟨17, false, (462463/1000000)⟩⟩, ⟨.polynomial 93, [84, 29, 16], ⟨79, true, (64027/200000)⟩⟩, ⟨.polynomial 67, [22, 80, 75], ⟨123, true, (43169/125000)⟩⟩, ⟨.polynomial 68, [10, 34, 74], ⟨239, true, (397161/1000000)⟩⟩, ⟨.polynomial 94, [84, 35, 25], ⟨249, true, (405559/1000000)⟩⟩, ⟨.polynomial 69, [83, 82, 15], ⟨129, true, (20239/62500)⟩⟩, ⟨.polynomial 70, [78, 22, 70], ⟨138, true, (150591/500000)⟩⟩, ⟨.polynomial 71, [79, 78, 37], ⟨139, true, (76527/200000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (76527/200000)⟩, ⟨138, true, (150591/500000)⟩, ⟨129, true, (20239/62500)⟩, ⟨249, true, (405559/1000000)⟩, ⟨239, true, (397161/1000000)⟩, ⟨123, true, (43169/125000)⟩, ⟨79, true, (64027/200000)⟩, ⟨17, false, (462463/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 73, [75, 17, 71], ⟨468, true, (328699/1000000)⟩⟩, ⟨.polynomial 95, [72, 24, 50], ⟨689, true, (361919/1000000)⟩⟩, ⟨.polynomial 96, [97, 92, 49, 36, 67], ⟨69, true, (99539/1000000)⟩⟩, ⟨.polynomial 9, [25, 19, 96, 94, 10], ⟨68, true, (93029/500000)⟩⟩, ⟨.polynomial 77, [88, 4, 87, 5, 59], ⟨389, true, (32631/250000)⟩⟩, ⟨.polynomial 12, [99, 81, 52, 82, 72], ⟨589, true, (56371/500000)⟩⟩, ⟨.polynomial 78, [18, 79, 8, 84, 66], ⟨149, true, (25963/200000)⟩⟩, ⟨.polynomial 15, [19, 48, 93, 55, 65], ⟨146, true, (277857/1000000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (277857/1000000)⟩, ⟨149, true, (25963/200000)⟩, ⟨589, true, (56371/500000)⟩, ⟨389, true, (32631/250000)⟩, ⟨68, true, (93029/500000)⟩, ⟨69, true, (99539/1000000)⟩, ⟨689, true, (361919/1000000)⟩, ⟨468, true, (328699/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [19, 81, 10, 82, 68], ⟨189, true, (6379/31250)⟩⟩, ⟨.polynomial 18, [31, 80, 100, 50, 17], ⟨167, true, (109883/1000000)⟩⟩, ⟨.polynomial 97, [96, 8, 95, 51, 30], ⟨169, true, (559/4000)⟩⟩, ⟨.polynomial 98, [27, 49, 17, 83, 18], ⟨789, true, (146283/1000000)⟩⟩, ⟨.polynomial 20, [52, 13, 105, 101, 70], ⟨38, true, (121961/1000000)⟩⟩, ⟨.polynomial 21, [0, 90, 107, 97, 79], ⟨358, true, (25359/250000)⟩⟩, ⟨.polynomial 22, [23, 88, 107, 91, 79], ⟨148, true, (45519/200000)⟩⟩, ⟨.polynomial 24, [108, 86, 11, 87, 40], ⟨78, true, (48203/250000)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (48203/250000)⟩, ⟨148, true, (45519/200000)⟩, ⟨358, true, (25359/250000)⟩, ⟨38, true, (121961/1000000)⟩, ⟨789, true, (146283/1000000)⟩, ⟨169, true, (559/4000)⟩, ⟨167, true, (109883/1000000)⟩, ⟨189, true, (6379/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 79, [108, 10, 106, 89, 68], ⟨59, true, (122429/1000000)⟩⟩, ⟨.polynomial 28, [20, 90, 19, 93, 71], ⟨259, true, (71001/500000)⟩⟩, ⟨.polynomial 33, [109, 29, 89, 116, 2, 104, 48], ⟨68, true, (187289/1000000)⟩⟩, ⟨.polynomial 35, [114, 99, 110, 101, 62, 100, 88], ⟨567, true, (13587/100000)⟩⟩, ⟨.polynomial 82, [114, 99, 14, 64, 3, 44, 82], ⟨357, true, (479/4000)⟩⟩, ⟨.polynomial 37, [107, 38, 62, 109, 32, 96, 41], ⟨147, true, (245971/1000000)⟩⟩, ⟨.polynomial 83, [32, 63, 117, 7, 119, 96, 86], ⟨456, true, (57317/250000)⟩⟩, ⟨.polynomial 38, [121, 94, 34, 114, 63, 13, 87], ⟨267, true, (118207/1000000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (118207/1000000)⟩, ⟨456, true, (57317/250000)⟩, ⟨147, true, (245971/1000000)⟩, ⟨357, true, (479/4000)⟩, ⟨567, true, (13587/100000)⟩, ⟨68, true, (187289/1000000)⟩, ⟨259, true, (71001/500000)⟩, ⟨59, true, (122429/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (118207/1000000)⟩, ⟨456, true, (57317/250000)⟩, ⟨147, true, (245971/1000000)⟩, ⟨357, true, (479/4000)⟩, ⟨567, true, (13587/100000)⟩, ⟨68, true, (187289/1000000)⟩, ⟨259, true, (71001/500000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨78, true, (48203/250000)⟩, ⟨148, true, (45519/200000)⟩, ⟨358, true, (25359/250000)⟩, ⟨38, true, (121961/1000000)⟩, ⟨789, true, (146283/1000000)⟩, ⟨169, true, (559/4000)⟩, ⟨167, true, (109883/1000000)⟩, ⟨189, true, (6379/31250)⟩, ⟨146, true, (277857/1000000)⟩, ⟨149, true, (25963/200000)⟩, ⟨589, true, (56371/500000)⟩, ⟨389, true, (32631/250000)⟩, ⟨69, true, (99539/1000000)⟩, ⟨468, true, (328699/1000000)⟩, ⟨139, true, (76527/200000)⟩, ⟨138, true, (150591/500000)⟩, ⟨239, true, (397161/1000000)⟩, ⟨123, true, (43169/125000)⟩, ⟨79, true, (64027/200000)⟩, ⟨128, true, (44839/62500)⟩, ⟨124, true, (176849/250000)⟩, ⟨39, true, (705759/1000000)⟩, ⟨179, false, (419183/1000000)⟩, ⟨237, true, (80831/500000)⟩, ⟨478, true, (142699/1000000)⟩, ⟨569, true, (6977/62500)⟩, ⟨246, false, (88321/200000)⟩, ⟨16, true, (111629/1000000)⟩, ⟨679, true, (25531/200000)⟩, ⟨146, false, (475291/1000000)⟩, ⟨368, true, (5169/31250)⟩, ⟨469, true, (246311/1000000)⟩, ⟨689, false, (114929/200000)⟩, ⟨578, true, (170269/1000000)⟩, ⟨246, true, (151787/500000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 28, 29, 30, 35, 36, 37, 38, 39, 41, 43, 45, 46, 47, 50, 51, 55, 59, 61, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [11, 36, 19, 82, 29, 62, 53], ⟨367, true, (3329/31250)⟩⟩, ⟨.polynomial 100, [71, 6, 27, 39, 30, 63, 41], ⟨37, true, (118339/500000)⟩⟩, ⟨.polynomial 41, [30, 64, 79, 34, 44, 65, 39], ⟨278, true, (225737/1000000)⟩⟩, ⟨.polynomial 99, [1, 62, 73], ⟨79, false, (63609/125000)⟩⟩, ⟨.polynomial 42, [92, 90, 5], ⟨45, true, (103817/250000)⟩⟩, ⟨.polynomial 85, [93, 25, 44], ⟨49, true, (8777/20000)⟩⟩, ⟨.polynomial 43, [92, 88, 10], ⟨57, true, (32187/100000)⟩⟩, ⟨.polynomial 86, [42, 89, 21], ⟨17, true, (19657/62500)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (19657/62500)⟩, ⟨57, true, (32187/100000)⟩, ⟨49, true, (8777/20000)⟩, ⟨45, true, (103817/250000)⟩, ⟨79, false, (63609/125000)⟩, ⟨278, true, (225737/1000000)⟩, ⟨37, true, (118339/500000)⟩, ⟨367, true, (3329/31250)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [63, 16, 71], ⟨17, false, (462283/1000000)⟩⟩, ⟨.polynomial 87, [91, 29, 45], ⟨79, true, (160097/500000)⟩⟩, ⟨.polynomial 48, [89, 10, 76], ⟨246, true, (304207/1000000)⟩⟩, ⟨.polynomial 49, [88, 11, 25], ⟨127, true, (32109/100000)⟩⟩, ⟨.polynomial 50, [89, 88, 25], ⟨129, true, (1303/4000)⟩⟩, ⟨.polynomial 89, [17, 54, 75], ⟨568, true, (399139/1000000)⟩⟩, ⟨.polynomial 54, [28, 77, 76], ⟨168, true, (295883/1000000)⟩⟩, ⟨.polynomial 55, [77, 51, 27], ⟨689, true, (183469/500000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (183469/500000)⟩, ⟨168, true, (295883/1000000)⟩, ⟨568, true, (399139/1000000)⟩, ⟨129, true, (1303/4000)⟩, ⟨127, true, (32109/100000)⟩, ⟨246, true, (304207/1000000)⟩, ⟨79, true, (160097/500000)⟩, ⟨17, false, (462283/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [43, 71], ⟨28, true, (59547/500000)⟩⟩, ⟨.polynomial 91, [38, 51], ⟨248, true, (186807/1000000)⟩⟩, ⟨.polynomial 56, [6, 66], ⟨279, true, (143829/1000000)⟩⟩, ⟨.polynomial 92, [40, 59], ⟨489, true, (7203/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 23, 13, 18, 103, 42, 84], ⟨179, true, (99729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [80, 91, 11, 19, 106, 31, 39], ⟨578, true, (34069/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [78, 8, 27, 108, 29, 103], ⟨69, true, (99827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [79, 9, 28, 109, 82, 67, 42], ⟨369, false, (264481/500000)⟩⟩]
def state40 : List Endpoint := [⟨369, false, (264481/500000)⟩, ⟨69, true, (99827/1000000)⟩, ⟨578, true, (34069/200000)⟩, ⟨179, true, (99729/500000)⟩, ⟨489, true, (7203/50000)⟩, ⟨279, true, (143829/1000000)⟩, ⟨248, true, (186807/1000000)⟩, ⟨28, true, (59547/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [80, 10, 29, 110, 77, 42], ⟨689, false, (142961/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [16, 39, 107, 60, 79, 55], ⟨169, false, (85303/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [81, 89, 34, 18, 115, 75], ⟨127, false, (31053/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [82, 90, 35, 19, 21, 44, 7], ⟨479, true, (174221/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [24, 64, 5, 110, 118, 59, 52], ⟨236, true, (162057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [81, 45, 106, 18, 11, 56], ⟨268, true, (135123/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 46, 107, 19, 110, 105, 53], ⟨368, true, (165637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [83, 47, 108, 20, 83], ⟨146, false, (237329/500000)⟩⟩]
def state41 : List Endpoint := [⟨146, false, (237329/500000)⟩, ⟨368, true, (165637/1000000)⟩, ⟨268, true, (135123/500000)⟩, ⟨236, true, (162057/1000000)⟩, ⟨479, true, (174221/1000000)⟩, ⟨127, false, (31053/62500)⟩, ⟨169, false, (85303/250000)⟩, ⟨689, false, (142961/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨146, false, (237329/500000)⟩, ⟨368, true, (165637/1000000)⟩, ⟨268, true, (135123/500000)⟩, ⟨236, true, (162057/1000000)⟩, ⟨479, true, (174221/1000000)⟩, ⟨127, false, (31053/62500)⟩, ⟨169, false, (85303/250000)⟩, ⟨689, false, (142961/250000)⟩, ⟨369, false, (264481/500000)⟩, ⟨69, true, (99827/1000000)⟩, ⟨578, true, (34069/200000)⟩, ⟨179, true, (99729/500000)⟩, ⟨489, true, (7203/50000)⟩, ⟨279, true, (143829/1000000)⟩, ⟨248, true, (186807/1000000)⟩, ⟨28, true, (59547/500000)⟩, ⟨689, true, (183469/500000)⟩, ⟨168, true, (295883/1000000)⟩, ⟨129, true, (1303/4000)⟩, ⟨127, true, (32109/100000)⟩, ⟨246, true, (304207/1000000)⟩, ⟨57, true, (32187/100000)⟩, ⟨45, true, (103817/250000)⟩, ⟨278, true, (225737/1000000)⟩, ⟨37, true, (118339/500000)⟩, ⟨367, true, (3329/31250)⟩, ⟨267, true, (118207/1000000)⟩, ⟨147, true, (245971/1000000)⟩, ⟨68, true, (187289/1000000)⟩, ⟨259, true, (71001/500000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨148, true, (45519/200000)⟩, ⟨789, true, (146283/1000000)⟩, ⟨167, true, (109883/1000000)⟩, ⟨189, true, (6379/31250)⟩, ⟨146, true, (277857/1000000)⟩, ⟨589, true, (56371/500000)⟩, ⟨468, true, (328699/1000000)⟩, ⟨138, true, (150591/500000)⟩, ⟨123, true, (43169/125000)⟩, ⟨569, true, (6977/62500)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 27, 29, 30, 31, 32, 34, 37, 38, 39, 41, 44, 46, 47, 48, 50, 53, 55, 57, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [50, 35, 75, 20, 47, 31], ⟨168, false, (105909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 28, 20, 78, 79, 74, 39], ⟨378, true, (57603/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [50, 12, 25, 78, 76, 42, 18], ⟨679, true, (32221/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [50, 20, 5, 78, 90, 85], ⟨16, true, (111893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [51, 21, 6, 79, 54, 18], ⟨246, false, (219323/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [52, 22, 7, 80, 52], ⟨268, false, (6779/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [53, 23, 8, 81, 35, 68, 42], ⟨569, true, (56427/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [54, 24, 9, 82, 25, 41], ⟨169, true, (2191/15625)⟩⟩]
def state42 : List Endpoint := [⟨169, true, (2191/15625)⟩, ⟨569, true, (56427/500000)⟩, ⟨268, false, (6779/15625)⟩, ⟨246, false, (219323/500000)⟩, ⟨16, true, (111893/1000000)⟩, ⟨679, true, (32221/250000)⟩, ⟨378, true, (57603/500000)⟩, ⟨168, false, (105909/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [16, 5, 76, 33, 81, 45, 20], ⟨478, true, (72361/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [8, 69, 70, 42, 91, 37], ⟨78, true, (193467/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [9, 70, 71, 43, 49, 13, 88], ⟨237, true, (81779/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [10, 71, 72, 44, 17, 52], ⟨179, false, (52333/125000)⟩⟩, ⟨.polynomial 59, [92, 37], ⟨39, true, (353189/500000)⟩⟩, ⟨.polynomial 60, [77, 46], ⟨124, true, (709733/1000000)⟩⟩, ⟨.polynomial 61, [40, 74], ⟨128, true, (718057/1000000)⟩⟩, ⟨.polynomial 63, [100, 5, 6], ⟨48, true, (431189/1000000)⟩⟩]
def state43 : List Endpoint := [⟨48, true, (431189/1000000)⟩, ⟨128, true, (718057/1000000)⟩, ⟨124, true, (709733/1000000)⟩, ⟨39, true, (353189/500000)⟩, ⟨179, false, (52333/125000)⟩, ⟨237, true, (81779/500000)⟩, ⟨78, true, (193467/1000000)⟩, ⟨478, true, (72361/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 2, [69, 12, 33], ⟨68, false, (340319/1000000)⟩⟩, ⟨.polynomial 66, [70, 7, 78], ⟨17, false, (115407/250000)⟩⟩, ⟨.polynomial 93, [98, 27, 15], ⟨79, true, (321711/1000000)⟩⟩, ⟨.polynomial 67, [22, 94, 89], ⟨123, true, (348057/1000000)⟩⟩, ⟨.polynomial 68, [9, 33, 88], ⟨239, true, (400387/1000000)⟩⟩, ⟨.polynomial 94, [98, 34, 25], ⟨249, true, (8221/20000)⟩⟩, ⟨.polynomial 69, [97, 96, 14], ⟨129, true, (20389/62500)⟩⟩, ⟨.polynomial 70, [92, 21, 84], ⟨138, true, (150603/500000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (150603/500000)⟩, ⟨129, true, (20389/62500)⟩, ⟨249, true, (8221/20000)⟩, ⟨239, true, (400387/1000000)⟩, ⟨123, true, (348057/1000000)⟩, ⟨79, true, (321711/1000000)⟩, ⟨17, false, (115407/250000)⟩, ⟨68, false, (340319/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 71, [93, 92, 35], ⟨139, true, (192729/500000)⟩⟩, ⟨.polynomial 73, [89, 16, 85], ⟨468, true, (165361/500000)⟩⟩, ⟨.polynomial 95, [86, 23, 58], ⟨689, true, (368167/1000000)⟩⟩, ⟨.polynomial 77, [100, 2, 99, 3, 71], ⟨389, true, (8177/62500)⟩⟩, ⟨.polynomial 12, [111, 93, 58, 94, 84], ⟨589, true, (112743/1000000)⟩⟩, ⟨.polynomial 15, [15, 46, 104, 60, 76], ⟨146, true, (280969/1000000)⟩⟩, ⟨.polynomial 18, [26, 90, 110, 47, 13], ⟨167, true, (55717/500000)⟩⟩, ⟨.polynomial 97, [106, 4, 105, 48, 25], ⟨169, true, (142343/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (142343/1000000)⟩, ⟨167, true, (55717/500000)⟩, ⟨146, true, (280969/1000000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨389, true, (8177/62500)⟩, ⟨689, true, (368167/1000000)⟩, ⟨468, true, (165361/500000)⟩, ⟨139, true, (192729/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨169, true, (142343/1000000)⟩, ⟨167, true, (55717/500000)⟩, ⟨146, true, (280969/1000000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨389, true, (8177/62500)⟩, ⟨468, true, (165361/500000)⟩, ⟨139, true, (192729/500000)⟩, ⟨138, true, (150603/500000)⟩, ⟨129, true, (20389/62500)⟩, ⟨249, true, (8221/20000)⟩, ⟨239, true, (400387/1000000)⟩, ⟨123, true, (348057/1000000)⟩, ⟨79, true, (321711/1000000)⟩, ⟨17, false, (115407/250000)⟩, ⟨48, true, (431189/1000000)⟩, ⟨128, true, (718057/1000000)⟩, ⟨124, true, (709733/1000000)⟩, ⟨39, true, (353189/500000)⟩, ⟨179, false, (52333/125000)⟩, ⟨237, true, (81779/500000)⟩, ⟨78, true, (193467/1000000)⟩, ⟨478, true, (72361/500000)⟩, ⟨569, true, (56427/500000)⟩, ⟨268, false, (6779/15625)⟩, ⟨246, false, (219323/500000)⟩, ⟨16, true, (111893/1000000)⟩, ⟨679, true, (32221/250000)⟩, ⟨378, true, (57603/500000)⟩, ⟨146, false, (237329/500000)⟩, ⟨368, true, (165637/1000000)⟩, ⟨127, false, (31053/62500)⟩, ⟨689, false, (142961/250000)⟩, ⟨578, true, (34069/200000)⟩, ⟨179, true, (99729/500000)⟩, ⟨28, true, (59547/500000)⟩, ⟨168, true, (295883/1000000)⟩, ⟨246, true, (304207/1000000)⟩, ⟨57, true, (32187/100000)⟩, ⟨45, true, (103817/250000)⟩, ⟨37, true, (118339/500000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 37, 39, 42, 43, 47, 49, 52, 53, 54, 56, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 98, [20, 33, 12, 61, 13], ⟨789, true, (37101/250000)⟩⟩, ⟨.polynomial 20, [35, 8, 83, 79, 48], ⟨38, true, (1907/15625)⟩⟩, ⟨.polynomial 21, [0, 68, 85, 75, 57], ⟨358, true, (101447/1000000)⟩⟩, ⟨.polynomial 22, [17, 66, 85, 69, 57], ⟨148, true, (114311/500000)⟩⟩, ⟨.polynomial 28, [13, 66, 12, 69, 47], ⟨259, true, (71769/500000)⟩⟩, ⟨.polynomial 33, [85, 20, 65, 92, 25, 80, 35], ⟨68, true, (94013/500000)⟩⟩, ⟨.polynomial 35, [90, 75, 86, 77, 43, 76, 64], ⟨567, true, (135877/1000000)⟩⟩, ⟨.polynomial 82, [90, 75, 10, 46, 47, 34, 58], ⟨357, true, (7513/62500)⟩⟩]
def state46 : List Endpoint := [⟨357, true, (7513/62500)⟩, ⟨567, true, (135877/1000000)⟩, ⟨68, true, (94013/500000)⟩, ⟨259, true, (71769/500000)⟩, ⟨148, true, (114311/500000)⟩, ⟨358, true, (101447/1000000)⟩, ⟨38, true, (1907/15625)⟩, ⟨789, true, (37101/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [83, 29, 43, 85, 23, 72, 31], ⟨147, true, (248367/1000000)⟩⟩, ⟨.polynomial 83, [47, 44, 93, 5, 95, 72, 62], ⟨456, true, (115907/500000)⟩⟩, ⟨.polynomial 38, [97, 70, 25, 90, 44, 11, 63], ⟨267, true, (118567/1000000)⟩⟩, ⟨.polynomial 84, [9, 37, 15, 91, 28, 71, 62], ⟨367, true, (10681/100000)⟩⟩, ⟨.polynomial 100, [80, 6, 24, 41, 29, 72, 43], ⟨37, true, (238643/1000000)⟩⟩, ⟨.polynomial 41, [29, 73, 88, 34, 49, 74, 41], ⟨278, true, (227017/1000000)⟩⟩, ⟨.polynomial 99, [1, 71, 82], ⟨79, false, (506907/1000000)⟩⟩, ⟨.polynomial 42, [101, 99, 5], ⟨45, true, (208907/500000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (208907/500000)⟩, ⟨79, false, (506907/1000000)⟩, ⟨278, true, (227017/1000000)⟩, ⟨37, true, (238643/1000000)⟩, ⟨367, true, (10681/100000)⟩, ⟨267, true, (118567/1000000)⟩, ⟨456, true, (115907/500000)⟩, ⟨147, true, (248367/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [100, 96, 9], ⟨57, true, (321877/1000000)⟩⟩, ⟨.polynomial 86, [42, 97, 18], ⟨17, true, (316327/1000000)⟩⟩, ⟨.polynomial 48, [95, 7, 82], ⟨246, true, (304567/1000000)⟩⟩, ⟨.polynomial 49, [94, 8, 20], ⟨127, true, (323001/1000000)⟩⟩, ⟨.polynomial 50, [95, 94, 20], ⟨129, true, (328343/1000000)⟩⟩, ⟨.polynomial 89, [14, 53, 81], ⟨568, true, (199611/500000)⟩⟩, ⟨.polynomial 54, [23, 83, 82], ⟨168, true, (148717/500000)⟩⟩, ⟨.polynomial 55, [83, 49, 22], ⟨689, true, (23143/62500)⟩⟩]
def state48 : List Endpoint := [⟨689, true, (23143/62500)⟩, ⟨168, true, (148717/500000)⟩, ⟨568, true, (199611/500000)⟩, ⟨129, true, (328343/1000000)⟩, ⟨127, true, (323001/1000000)⟩, ⟨246, true, (304567/1000000)⟩, ⟨17, true, (316327/1000000)⟩, ⟨57, true, (321877/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 90, [39, 77], ⟨28, true, (119199/1000000)⟩⟩, ⟨.polynomial 91, [30, 49], ⟨248, true, (188913/1000000)⟩⟩, ⟨.polynomial 56, [6, 72], ⟨279, true, (28937/200000)⟩⟩, ⟨.polynomial 92, [32, 58], ⟨489, true, (36463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 20, 11, 15, 109, 34, 90], ⟨179, true, (100249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [86, 97, 41, 16, 112, 26, 32], ⟨578, true, (170379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [84, 8, 24, 114, 70, 109], ⟨69, true, (9993/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [85, 9, 25, 115, 88, 73, 35], ⟨369, false, (132029/250000)⟩⟩]
def state49 : List Endpoint := [⟨369, false, (132029/250000)⟩, ⟨69, true, (9993/100000)⟩, ⟨578, true, (170379/1000000)⟩, ⟨179, true, (100249/500000)⟩, ⟨489, true, (36463/250000)⟩, ⟨279, true, (28937/200000)⟩, ⟨248, true, (188913/1000000)⟩, ⟨28, true, (119199/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨369, false, (132029/250000)⟩, ⟨69, true, (9993/100000)⟩, ⟨578, true, (170379/1000000)⟩, ⟨179, true, (100249/500000)⟩, ⟨489, true, (36463/250000)⟩, ⟨279, true, (28937/200000)⟩, ⟨248, true, (188913/1000000)⟩, ⟨28, true, (119199/1000000)⟩, ⟨689, true, (23143/62500)⟩, ⟨168, true, (148717/500000)⟩, ⟨568, true, (199611/500000)⟩, ⟨129, true, (328343/1000000)⟩, ⟨127, true, (323001/1000000)⟩, ⟨246, true, (304567/1000000)⟩, ⟨17, true, (316327/1000000)⟩, ⟨57, true, (321877/1000000)⟩, ⟨45, true, (208907/500000)⟩, ⟨79, false, (506907/1000000)⟩, ⟨278, true, (227017/1000000)⟩, ⟨37, true, (238643/1000000)⟩, ⟨367, true, (10681/100000)⟩, ⟨267, true, (118567/1000000)⟩, ⟨147, true, (248367/1000000)⟩, ⟨68, true, (94013/500000)⟩, ⟨259, true, (71769/500000)⟩, ⟨148, true, (114311/500000)⟩, ⟨789, true, (37101/250000)⟩, ⟨167, true, (55717/500000)⟩, ⟨146, true, (280969/1000000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨468, true, (165361/500000)⟩, ⟨138, true, (150603/500000)⟩, ⟨239, true, (400387/1000000)⟩, ⟨123, true, (348057/1000000)⟩, ⟨17, false, (115407/250000)⟩, ⟨128, true, (718057/1000000)⟩, ⟨179, false, (52333/125000)⟩, ⟨237, true, (81779/500000)⟩, ⟨78, true, (193467/1000000)⟩, ⟨569, true, (56427/500000)⟩, ⟨16, true, (111893/1000000)⟩, ⟨679, true, (32221/250000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 31, 33, 34, 35, 37, 39, 42, 43, 45, 47, 50, 51, 52, 54, 57, 58, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [54, 10, 23, 84, 51, 29], ⟨689, false, (142753/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [35, 28, 81, 41, 53, 37], ⟨169, false, (340953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [55, 63, 40, 16, 89, 49], ⟨127, false, (496127/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [20, 44, 4, 83, 91, 40, 35], ⟨236, true, (20413/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [54, 32, 79, 17, 10, 39], ⟨268, true, (67747/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 33, 80, 18, 83, 78, 36], ⟨368, true, (41433/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [56, 34, 81, 19, 56], ⟨146, false, (237149/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [57, 35, 82, 20, 54, 32], ⟨168, false, (423187/1000000)⟩⟩]
def state50 : List Endpoint := [⟨168, false, (423187/1000000)⟩, ⟨146, false, (237149/500000)⟩, ⟨368, true, (41433/250000)⟩, ⟨268, true, (67747/250000)⟩, ⟨236, true, (20413/125000)⟩, ⟨127, false, (496127/1000000)⟩, ⟨169, false, (340953/1000000)⟩, ⟨689, false, (142753/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 30, 20, 85, 86, 81, 39], ⟨378, true, (14401/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [57, 11, 27, 85, 83, 48, 17], ⟨679, true, (1037/8000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [57, 19, 5, 85, 97, 92], ⟨16, true, (28017/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [58, 20, 6, 86, 61, 17], ⟨246, false, (109191/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [59, 21, 7, 87, 59], ⟨268, false, (86461/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [60, 22, 8, 88, 37, 75, 42], ⟨569, true, (56751/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [14, 4, 82, 34, 87, 44, 18], ⟨478, true, (145551/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [7, 75, 76, 42, 97, 38], ⟨78, true, (96917/500000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (96917/500000)⟩, ⟨478, true, (145551/1000000)⟩, ⟨569, true, (56751/500000)⟩, ⟨268, false, (86461/200000)⟩, ⟨246, false, (109191/250000)⟩, ⟨16, true, (28017/250000)⟩, ⟨679, true, (1037/8000)⟩, ⟨378, true, (14401/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [8, 76, 77, 43, 49, 12, 94], ⟨237, true, (164501/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [9, 77, 78, 44, 28, 91, 62], ⟨279, false, (396437/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [10, 78, 79, 45, 16, 61], ⟨179, false, (418401/1000000)⟩⟩, ⟨.polynomial 59, [99, 39], ⟨39, true, (35333/50000)⟩⟩, ⟨.polynomial 60, [84, 47], ⟨124, true, (177821/250000)⟩⟩, ⟨.polynomial 61, [42, 81], ⟨128, true, (718417/1000000)⟩⟩, ⟨.polynomial 63, [107, 6, 7], ⟨48, true, (86477/200000)⟩⟩, ⟨.polynomial 2, [76, 12, 32], ⟨68, false, (338593/1000000)⟩⟩]
def state52 : List Endpoint := [⟨68, false, (338593/1000000)⟩, ⟨48, true, (86477/200000)⟩, ⟨128, true, (718417/1000000)⟩, ⟨124, true, (177821/250000)⟩, ⟨39, true, (35333/50000)⟩, ⟨179, false, (418401/1000000)⟩, ⟨279, false, (396437/1000000)⟩, ⟨237, true, (164501/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 66, [77, 8, 85], ⟨17, false, (461261/1000000)⟩⟩, ⟨.polynomial 93, [105, 26, 15], ⟨79, true, (64511/200000)⟩⟩, ⟨.polynomial 67, [22, 101, 96], ⟨123, true, (43663/125000)⟩⟩, ⟨.polynomial 68, [10, 32, 95], ⟨239, true, (201093/500000)⟩⟩, ⟨.polynomial 70, [97, 19, 89], ⟨138, true, (37651/125000)⟩⟩, ⟨.polynomial 71, [98, 97, 32], ⟨139, true, (193249/500000)⟩⟩, ⟨.polynomial 73, [94, 15, 90], ⟨468, true, (331551/1000000)⟩⟩, ⟨.polynomial 95, [91, 21, 57], ⟨689, true, (371029/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (371029/1000000)⟩, ⟨468, true, (331551/1000000)⟩, ⟨139, true, (193249/500000)⟩, ⟨138, true, (37651/125000)⟩, ⟨239, true, (201093/500000)⟩, ⟨123, true, (43663/125000)⟩, ⟨79, true, (64511/200000)⟩, ⟨17, false, (461261/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨689, true, (371029/1000000)⟩, ⟨468, true, (331551/1000000)⟩, ⟨139, true, (193249/500000)⟩, ⟨138, true, (37651/125000)⟩, ⟨239, true, (201093/500000)⟩, ⟨123, true, (43663/125000)⟩, ⟨79, true, (64511/200000)⟩, ⟨17, false, (461261/1000000)⟩, ⟨68, false, (338593/1000000)⟩, ⟨48, true, (86477/200000)⟩, ⟨128, true, (718417/1000000)⟩, ⟨124, true, (177821/250000)⟩, ⟨39, true, (35333/50000)⟩, ⟨179, false, (418401/1000000)⟩, ⟨279, false, (396437/1000000)⟩, ⟨237, true, (164501/1000000)⟩, ⟨78, true, (96917/500000)⟩, ⟨478, true, (145551/1000000)⟩, ⟨569, true, (56751/500000)⟩, ⟨268, false, (86461/200000)⟩, ⟨246, false, (109191/250000)⟩, ⟨16, true, (28017/250000)⟩, ⟨679, true, (1037/8000)⟩, ⟨378, true, (14401/125000)⟩, ⟨146, false, (237149/500000)⟩, ⟨368, true, (41433/250000)⟩, ⟨127, false, (496127/1000000)⟩, ⟨689, false, (142753/250000)⟩, ⟨578, true, (170379/1000000)⟩, ⟨179, true, (100249/500000)⟩, ⟨28, true, (119199/1000000)⟩, ⟨168, true, (148717/500000)⟩, ⟨129, true, (328343/1000000)⟩, ⟨127, true, (323001/1000000)⟩, ⟨246, true, (304567/1000000)⟩, ⟨57, true, (321877/1000000)⟩, ⟨45, true, (208907/500000)⟩, ⟨37, true, (238643/1000000)⟩, ⟨148, true, (114311/500000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨134, false, (174373/200000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25627/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 34, 35, 39, 41, 43, 44, 45, 47, 48, 51, 57, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [71, 2, 70, 3, 42], ⟨389, true, (2046/15625)⟩⟩, ⟨.polynomial 78, [12, 61, 33, 66, 48], ⟨149, true, (130953/1000000)⟩⟩, ⟨.polynomial 15, [13, 33, 75, 40, 47], ⟨146, true, (35373/125000)⟩⟩, ⟨.polynomial 18, [24, 61, 81, 34, 11], ⟨167, true, (28119/250000)⟩⟩, ⟨.polynomial 97, [77, 4, 76, 35, 23], ⟨169, true, (143803/1000000)⟩⟩, ⟨.polynomial 98, [21, 34, 11, 64, 12], ⟨789, true, (18661/125000)⟩⟩, ⟨.polynomial 20, [36, 9, 86, 82, 51], ⟨38, true, (122087/1000000)⟩⟩, ⟨.polynomial 21, [0, 71, 88, 78, 60], ⟨358, true, (25363/250000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (25363/250000)⟩, ⟨38, true, (122087/1000000)⟩, ⟨789, true, (18661/125000)⟩, ⟨169, true, (143803/1000000)⟩, ⟨167, true, (28119/250000)⟩, ⟨146, true, (35373/125000)⟩, ⟨149, true, (130953/1000000)⟩, ⟨389, true, (2046/15625)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 22, [17, 69, 88, 72, 60], ⟨148, true, (57263/250000)⟩⟩, ⟨.polynomial 33, [87, 19, 67, 94, 25, 82, 35], ⟨68, true, (47109/250000)⟩⟩, ⟨.polynomial 101, [70, 85, 8, 84, 73, 43, 24], ⟨145, true, (128309/1000000)⟩⟩, ⟨.polynomial 35, [93, 78, 89, 80, 46, 79, 67], ⟨567, true, (67939/500000)⟩⟩, ⟨.polynomial 82, [93, 78, 51, 49, 52, 35, 61], ⟨357, true, (120461/1000000)⟩⟩, ⟨.polynomial 37, [86, 30, 44, 88, 23, 75, 32], ⟨147, true, (249847/1000000)⟩⟩, ⟨.polynomial 83, [50, 45, 96, 5, 98, 75, 65], ⟨456, true, (11687/50000)⟩⟩, ⟨.polynomial 38, [100, 73, 25, 93, 45, 11, 66], ⟨267, true, (118793/1000000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (118793/1000000)⟩, ⟨456, true, (11687/50000)⟩, ⟨147, true, (249847/1000000)⟩, ⟨357, true, (120461/1000000)⟩, ⟨567, true, (67939/500000)⟩, ⟨145, true, (128309/1000000)⟩, ⟨68, true, (47109/250000)⟩, ⟨148, true, (57263/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 84, [9, 38, 15, 94, 28, 74, 65], ⟨367, true, (106961/1000000)⟩⟩, ⟨.polynomial 100, [83, 7, 23, 42, 29, 75, 44], ⟨37, true, (119701/500000)⟩⟩, ⟨.polynomial 41, [29, 76, 91, 35, 52, 77, 42], ⟨278, true, (113863/500000)⟩⟩, ⟨.polynomial 99, [1, 74, 85], ⟨79, false, (126537/250000)⟩⟩, ⟨.polynomial 42, [104, 102, 5], ⟨45, true, (20987/50000)⟩⟩, ⟨.polynomial 43, [103, 99, 9], ⟨57, true, (160939/500000)⟩⟩, ⟨.polynomial 86, [43, 100, 18], ⟨17, true, (39693/125000)⟩⟩, ⟨.polynomial 48, [98, 7, 85], ⟨246, true, (304793/1000000)⟩⟩]
def state56 : List Endpoint := [⟨246, true, (304793/1000000)⟩, ⟨17, true, (39693/125000)⟩, ⟨57, true, (160939/500000)⟩, ⟨45, true, (20987/50000)⟩, ⟨79, false, (126537/250000)⟩, ⟨278, true, (113863/500000)⟩, ⟨37, true, (119701/500000)⟩, ⟨367, true, (106961/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [97, 8, 20], ⟨127, true, (324269/1000000)⟩⟩, ⟨.polynomial 50, [98, 97, 20], ⟨129, true, (329803/1000000)⟩⟩, ⟨.polynomial 89, [14, 54, 84], ⟨568, true, (399257/1000000)⟩⟩, ⟨.polynomial 54, [23, 86, 85], ⟨168, true, (74619/250000)⟩⟩, ⟨.polynomial 55, [86, 50, 22], ⟨689, true, (371913/1000000)⟩⟩, ⟨.polynomial 90, [39, 80], ⟨28, true, (119259/1000000)⟩⟩, ⟨.polynomial 91, [31, 50], ⟨248, true, (189997/1000000)⟩⟩, ⟨.polynomial 56, [6, 75], ⟨279, true, (145253/1000000)⟩⟩]
def state57 : List Endpoint := [⟨279, true, (145253/1000000)⟩, ⟨248, true, (189997/1000000)⟩, ⟨28, true, (119259/1000000)⟩, ⟨689, true, (371913/1000000)⟩, ⟨168, true, (74619/250000)⟩, ⟨568, true, (399257/1000000)⟩, ⟨129, true, (329803/1000000)⟩, ⟨127, true, (324269/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨279, true, (145253/1000000)⟩, ⟨248, true, (189997/1000000)⟩, ⟨28, true, (119259/1000000)⟩, ⟨689, true, (371913/1000000)⟩, ⟨168, true, (74619/250000)⟩, ⟨568, true, (399257/1000000)⟩, ⟨129, true, (329803/1000000)⟩, ⟨127, true, (324269/1000000)⟩, ⟨246, true, (304793/1000000)⟩, ⟨17, true, (39693/125000)⟩, ⟨57, true, (160939/500000)⟩, ⟨45, true, (20987/50000)⟩, ⟨79, false, (126537/250000)⟩, ⟨278, true, (113863/500000)⟩, ⟨37, true, (119701/500000)⟩, ⟨367, true, (106961/1000000)⟩, ⟨267, true, (118793/1000000)⟩, ⟨147, true, (249847/1000000)⟩, ⟨357, true, (120461/1000000)⟩, ⟨567, true, (67939/500000)⟩, ⟨145, true, (128309/1000000)⟩, ⟨68, true, (47109/250000)⟩, ⟨148, true, (57263/250000)⟩, ⟨358, true, (25363/250000)⟩, ⟨789, true, (18661/125000)⟩, ⟨167, true, (28119/250000)⟩, ⟨146, true, (35373/125000)⟩, ⟨468, true, (331551/1000000)⟩, ⟨139, true, (193249/500000)⟩, ⟨138, true, (37651/125000)⟩, ⟨239, true, (201093/500000)⟩, ⟨123, true, (43663/125000)⟩, ⟨79, true, (64511/200000)⟩, ⟨17, false, (461261/1000000)⟩, ⟨48, true, (86477/200000)⟩, ⟨128, true, (718417/1000000)⟩, ⟨179, false, (418401/1000000)⟩, ⟨237, true, (164501/1000000)⟩, ⟨78, true, (96917/500000)⟩, ⟨569, true, (56751/500000)⟩, ⟨16, true, (28017/250000)⟩, ⟨679, true, (1037/8000)⟩, ⟨689, false, (142753/250000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨189, false, (30641/50000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33, 34, 35, 36, 37, 38, 39, 41, 42, 45, 47, 48, 50, 53, 54, 59, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 92, [27, 42], ⟨489, true, (146487/1000000)⟩⟩, ⟨.polynomial 102, [21], ⟨134, false, (871691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 20, 12, 16, 81, 30, 64], ⟨179, true, (2511/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [61, 70, 35, 17, 62, 47], ⟨57, false, (98723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [62, 71, 36, 18, 38, 75, 3], ⟨478, true, (14591/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [63, 72, 37, 19, 86, 28, 48], ⟨578, true, (21299/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [61, 11, 27, 88, 50, 83], ⟨69, true, (99987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [62, 12, 28, 89, 59, 50], ⟨689, false, (570549/1000000)⟩⟩]
def state58 : List Endpoint := [⟨689, false, (570549/1000000)⟩, ⟨69, true, (99987/1000000)⟩, ⟨578, true, (21299/125000)⟩, ⟨478, true, (14591/100000)⟩, ⟨57, false, (98723/200000)⟩, ⟨179, true, (2511/12500)⟩, ⟨134, false, (871691/1000000)⟩, ⟨489, true, (146487/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [41, 33, 86, 48, 61, 44], ⟨169, false, (340813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [63, 70, 47, 18, 94, 57], ⟨127, false, (123931/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [22, 51, 3, 88, 96, 47, 40], ⟨236, true, (81967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [62, 37, 84, 19, 12, 46], ⟨268, true, (33927/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 38, 85, 20, 88, 83, 41], ⟨368, true, (82893/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [64, 39, 86, 21, 61, 35], ⟨168, false, (422927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 31, 21, 89, 90, 85, 43], ⟨378, true, (115209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [64, 9, 28, 89, 87, 54, 18], ⟨679, true, (130003/1000000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (130003/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨168, false, (422927/1000000)⟩, ⟨368, true, (82893/500000)⟩, ⟨268, true, (33927/125000)⟩, ⟨236, true, (81967/500000)⟩, ⟨127, false, (123931/250000)⟩, ⟨169, false, (340813/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [64, 20, 4, 89, 101, 96], ⟨16, true, (56093/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [65, 21, 5, 90, 68, 18], ⟨246, false, (435537/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [66, 22, 6, 91, 66], ⟨268, false, (431263/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [5, 79, 80, 44, 99, 40], ⟨78, true, (48511/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [6, 80, 81, 45, 51, 9, 96], ⟨237, true, (82479/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [7, 81, 82, 46, 27, 93, 67], ⟨279, false, (395823/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [8, 82, 83, 47, 13, 67], ⟨179, false, (1673/4000)⟩⟩, ⟨.polynomial 58, [101, 38], ⟨35, true, (706811/1000000)⟩⟩]
def state60 : List Endpoint := [⟨35, true, (706811/1000000)⟩, ⟨179, false, (1673/4000)⟩, ⟨279, false, (395823/1000000)⟩, ⟨237, true, (82479/500000)⟩, ⟨78, true, (48511/250000)⟩, ⟨268, false, (431263/1000000)⟩, ⟨246, false, (435537/1000000)⟩, ⟨16, true, (56093/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨35, true, (706811/1000000)⟩, ⟨179, false, (1673/4000)⟩, ⟨279, false, (395823/1000000)⟩, ⟨237, true, (82479/500000)⟩, ⟨78, true, (48511/250000)⟩, ⟨268, false, (431263/1000000)⟩, ⟨246, false, (435537/1000000)⟩, ⟨16, true, (56093/500000)⟩, ⟨679, true, (130003/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨368, true, (82893/500000)⟩, ⟨236, true, (81967/500000)⟩, ⟨127, false, (123931/250000)⟩, ⟨169, false, (340813/1000000)⟩, ⟨689, false, (570549/1000000)⟩, ⟨69, true, (99987/1000000)⟩, ⟨578, true, (21299/125000)⟩, ⟨478, true, (14591/100000)⟩, ⟨57, false, (98723/200000)⟩, ⟨179, true, (2511/12500)⟩, ⟨134, false, (871691/1000000)⟩, ⟨279, true, (145253/1000000)⟩, ⟨28, true, (119259/1000000)⟩, ⟨168, true, (74619/250000)⟩, ⟨129, true, (329803/1000000)⟩, ⟨127, true, (324269/1000000)⟩, ⟨57, true, (160939/500000)⟩, ⟨45, true, (20987/50000)⟩, ⟨37, true, (119701/500000)⟩, ⟨367, true, (106961/1000000)⟩, ⟨267, true, (118793/1000000)⟩, ⟨567, true, (67939/500000)⟩, ⟨145, true, (128309/1000000)⟩, ⟨148, true, (57263/250000)⟩, ⟨789, true, (18661/125000)⟩, ⟨167, true, (28119/250000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 31, 34, 35, 38, 39, 40, 43, 44, 46, 48, 49, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [69, 29], ⟨39, true, (706811/1000000)⟩⟩, ⟨.polynomial 60, [56, 36], ⟨124, true, (356163/500000)⟩⟩, ⟨.polynomial 61, [32, 53], ⟨128, true, (718643/1000000)⟩⟩, ⟨.polynomial 63, [77, 7, 20], ⟨48, true, (216477/500000)⟩⟩, ⟨.polynomial 103, [11, 73, 39], ⟨17, true, (158831/500000)⟩⟩, ⟨.polynomial 2, [50, 12, 28], ⟨68, false, (337433/1000000)⟩⟩, ⟨.polynomial 66, [51, 10, 58], ⟨17, false, (461051/1000000)⟩⟩, ⟨.polynomial 66, [52, 2, 59], ⟨78, false, (337433/1000000)⟩⟩]
def state61 : List Endpoint := [⟨78, false, (337433/1000000)⟩, ⟨17, false, (461051/1000000)⟩, ⟨68, false, (337433/1000000)⟩, ⟨17, true, (158831/500000)⟩, ⟨48, true, (216477/500000)⟩, ⟨128, true, (718643/1000000)⟩, ⟨124, true, (356163/500000)⟩, ⟨39, true, (706811/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 93, [77, 23, 16], ⟨79, true, (32299/100000)⟩⟩, ⟨.polynomial 67, [20, 73, 69], ⟨123, true, (174967/500000)⟩⟩, ⟨.polynomial 68, [13, 31, 68], ⟨239, true, (403211/1000000)⟩⟩, ⟨.polynomial 70, [70, 20, 63], ⟨138, true, (301209/1000000)⟩⟩, ⟨.polynomial 71, [71, 70, 31], ⟨139, true, (1209/3125)⟩⟩, ⟨.polynomial 73, [68, 30, 64], ⟨468, true, (33191/100000)⟩⟩, ⟨.polynomial 104, [45, 30, 65], ⟨568, true, (39927/100000)⟩⟩, ⟨.polynomial 95, [66, 23, 49], ⟨689, true, (372291/1000000)⟩⟩]
def state62 : List Endpoint := [⟨689, true, (372291/1000000)⟩, ⟨568, true, (39927/100000)⟩, ⟨468, true, (33191/100000)⟩, ⟨139, true, (1209/3125)⟩, ⟨138, true, (301209/1000000)⟩, ⟨239, true, (403211/1000000)⟩, ⟨123, true, (174967/500000)⟩, ⟨79, true, (32299/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [16, 85, 44, 89, 34], ⟨36, true, (5571/31250)⟩⟩, ⟨.polynomial 76, [0, 54, 16, 90, 67], ⟨69, true, (24997/250000)⟩⟩, ⟨.polynomial 77, [80, 5, 79, 6, 38], ⟨389, true, (131011/1000000)⟩⟩, ⟨.polynomial 78, [17, 72, 43, 51, 60], ⟨149, true, (65683/500000)⟩⟩, ⟨.polynomial 15, [18, 43, 84, 53, 60], ⟨146, true, (284311/1000000)⟩⟩, ⟨.polynomial 18, [28, 72, 90, 44, 15], ⟨167, true, (56591/500000)⟩⟩, ⟨.polynomial 97, [86, 6, 85, 45, 27], ⟨169, true, (18081/125000)⟩⟩, ⟨.polynomial 98, [27, 42, 14, 75, 16], ⟨789, true, (2339/15625)⟩⟩]
def state63 : List Endpoint := [⟨789, true, (2339/15625)⟩, ⟨169, true, (18081/125000)⟩, ⟨167, true, (56591/500000)⟩, ⟨146, true, (284311/1000000)⟩, ⟨149, true, (65683/500000)⟩, ⟨389, true, (131011/1000000)⟩, ⟨69, true, (24997/250000)⟩, ⟨36, true, (5571/31250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 105, [93, 0, 15, 75, 16], ⟨679, true, (130277/1000000)⟩⟩, ⟨.polynomial 20, [47, 13, 96, 92, 65], ⟨38, true, (122109/1000000)⟩⟩, ⟨.polynomial 21, [0, 83, 98, 88, 73], ⟨358, true, (20291/200000)⟩⟩, ⟨.polynomial 22, [23, 81, 98, 84, 73], ⟨148, true, (229257/1000000)⟩⟩, ⟨.polynomial 33, [97, 25, 79, 104, 32, 92, 40], ⟨68, true, (188671/1000000)⟩⟩, ⟨.polynomial 101, [82, 95, 9, 94, 85, 54, 31], ⟨145, true, (128903/1000000)⟩⟩, ⟨.polynomial 82, [102, 88, 66, 58, 67, 39, 73], ⟨357, true, (120559/1000000)⟩⟩, ⟨.polynomial 83, [58, 54, 104, 3, 106, 85, 76], ⟨456, true, (58779/250000)⟩⟩]
def state64 : List Endpoint := [⟨456, true, (58779/250000)⟩, ⟨357, true, (120559/1000000)⟩, ⟨145, true, (128903/1000000)⟩, ⟨68, true, (188671/1000000)⟩, ⟨148, true, (229257/1000000)⟩, ⟨358, true, (20291/200000)⟩, ⟨38, true, (122109/1000000)⟩, ⟨679, true, (130277/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨456, true, (58779/250000)⟩, ⟨357, true, (120559/1000000)⟩, ⟨145, true, (128903/1000000)⟩, ⟨68, true, (188671/1000000)⟩, ⟨148, true, (229257/1000000)⟩, ⟨358, true, (20291/200000)⟩, ⟨38, true, (122109/1000000)⟩, ⟨679, true, (130277/1000000)⟩, ⟨169, true, (18081/125000)⟩, ⟨167, true, (56591/500000)⟩, ⟨146, true, (284311/1000000)⟩, ⟨389, true, (131011/1000000)⟩, ⟨69, true, (24997/250000)⟩, ⟨568, true, (39927/100000)⟩, ⟨468, true, (33191/100000)⟩, ⟨139, true, (1209/3125)⟩, ⟨138, true, (301209/1000000)⟩, ⟨239, true, (403211/1000000)⟩, ⟨123, true, (174967/500000)⟩, ⟨79, true, (32299/100000)⟩, ⟨17, false, (461051/1000000)⟩, ⟨48, true, (216477/500000)⟩, ⟨128, true, (718643/1000000)⟩, ⟨39, true, (706811/1000000)⟩, ⟨179, false, (1673/4000)⟩, ⟨237, true, (82479/500000)⟩, ⟨78, true, (48511/250000)⟩, ⟨246, false, (435537/1000000)⟩, ⟨16, true, (56093/500000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨368, true, (82893/500000)⟩, ⟨169, false, (340813/1000000)⟩, ⟨689, false, (570549/1000000)⟩, ⟨28, true, (119259/1000000)⟩, ⟨57, true, (160939/500000)⟩, ⟨567, true, (67939/500000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 33, 35, 36, 38, 39, 41, 42, 45, 46, 54, 58, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [76, 51, 22, 69, 33, 9, 45], ⟨267, true, (118943/1000000)⟩⟩, ⟨.polynomial 84, [7, 8, 12, 70, 24, 52, 44], ⟨367, true, (53539/500000)⟩⟩, ⟨.polynomial 100, [60, 5, 21, 32, 25, 53, 34], ⟨37, true, (29977/125000)⟩⟩, ⟨.polynomial 99, [0, 52, 61], ⟨79, false, (252867/500000)⟩⟩, ⟨.polynomial 42, [79, 77, 4], ⟨45, true, (105279/250000)⟩⟩, ⟨.polynomial 86, [33, 74, 14], ⟨17, true, (9949/31250)⟩⟩, ⟨.polynomial 87, [75, 18, 13], ⟨79, true, (64653/200000)⟩⟩, ⟨.polynomial 48, [73, 6, 62], ⟨246, true, (304943/1000000)⟩⟩]
def state65 : List Endpoint := [⟨246, true, (304943/1000000)⟩, ⟨79, true, (64653/200000)⟩, ⟨17, true, (9949/31250)⟩, ⟨45, true, (105279/250000)⟩, ⟨79, false, (252867/500000)⟩, ⟨37, true, (29977/125000)⟩, ⟨367, true, (53539/500000)⟩, ⟨267, true, (118943/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [72, 7, 17], ⟨127, true, (2601/8000)⟩⟩, ⟨.polynomial 50, [73, 72, 17], ⟨129, true, (41331/125000)⟩⟩, ⟨.polynomial 54, [19, 62, 61], ⟨168, true, (149591/500000)⟩⟩, ⟨.polynomial 106, [0, 42, 43], ⟨189, false, (30609/50000)⟩⟩, ⟨.polynomial 90, [34, 57], ⟨28, true, (119297/1000000)⟩⟩, ⟨.polynomial 91, [27, 40], ⟨248, true, (190601/1000000)⟩⟩, ⟨.polynomial 56, [5, 53], ⟨279, true, (145637/1000000)⟩⟩, ⟨.polynomial 92, [29, 47], ⟨489, true, (36699/250000)⟩⟩]
def state66 : List Endpoint := [⟨489, true, (36699/250000)⟩, ⟨279, true, (145637/1000000)⟩, ⟨248, true, (190601/1000000)⟩, ⟨28, true, (119297/1000000)⟩, ⟨189, false, (30609/50000)⟩, ⟨168, true, (149591/500000)⟩, ⟨129, true, (41331/125000)⟩, ⟨127, true, (2601/8000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 102, [18], ⟨134, false, (871097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 18, 51, 14, 87, 32, 70], ⟨179, true, (201021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [67, 76, 11, 15, 68, 55], ⟨57, false, (493123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [68, 77, 12, 16, 40, 81, 3], ⟨478, true, (146087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [69, 78, 13, 17, 92, 25, 56], ⟨578, true, (170399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [67, 34, 24, 94, 58, 89], ⟨69, true, (5001/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [68, 35, 25, 95, 65, 58], ⟨689, false, (142571/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [43, 32, 92, 51, 67, 47], ⟨169, false, (85183/250000)⟩⟩]
def state67 : List Endpoint := [⟨169, false, (85183/250000)⟩, ⟨689, false, (142571/250000)⟩, ⟨69, true, (5001/50000)⟩, ⟨578, true, (170399/1000000)⟩, ⟨478, true, (146087/1000000)⟩, ⟨57, false, (493123/1000000)⟩, ⟨179, true, (201021/1000000)⟩, ⟨134, false, (871097/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [69, 76, 50, 18, 100, 64], ⟨127, false, (495493/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [21, 32, 3, 94, 102, 50, 42], ⟨236, true, (41069/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [68, 36, 90, 18, 12, 48], ⟨268, true, (271683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 37, 91, 19, 94, 89, 43], ⟨368, true, (165823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [70, 38, 92, 20, 68, 32], ⟨168, false, (105691/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [69, 18, 2, 93, 105, 100], ⟨16, true, (56133/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [70, 19, 3, 94, 72, 16], ⟨246, false, (434721/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [2, 82, 83, 40, 102, 34], ⟨78, true, (19417/100000)⟩⟩]
def state68 : List Endpoint := [⟨78, true, (19417/100000)⟩, ⟨246, false, (434721/1000000)⟩, ⟨16, true, (56133/500000)⟩, ⟨168, false, (105691/250000)⟩, ⟨368, true, (165823/1000000)⟩, ⟨268, true, (271683/1000000)⟩, ⟨236, true, (41069/250000)⟩, ⟨127, false, (495493/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨78, true, (19417/100000)⟩, ⟨246, false, (434721/1000000)⟩, ⟨16, true, (56133/500000)⟩, ⟨168, false, (105691/250000)⟩, ⟨368, true, (165823/1000000)⟩, ⟨236, true, (41069/250000)⟩, ⟨127, false, (495493/1000000)⟩, ⟨169, false, (85183/250000)⟩, ⟨689, false, (142571/250000)⟩, ⟨69, true, (5001/50000)⟩, ⟨578, true, (170399/1000000)⟩, ⟨478, true, (146087/1000000)⟩, ⟨57, false, (493123/1000000)⟩, ⟨179, true, (201021/1000000)⟩, ⟨134, false, (871097/1000000)⟩, ⟨279, true, (145637/1000000)⟩, ⟨28, true, (119297/1000000)⟩, ⟨189, false, (30609/50000)⟩, ⟨168, true, (149591/500000)⟩, ⟨129, true, (41331/125000)⟩, ⟨127, true, (2601/8000)⟩, ⟨45, true, (105279/250000)⟩, ⟨37, true, (29977/125000)⟩, ⟨367, true, (53539/500000)⟩, ⟨267, true, (118943/1000000)⟩, ⟨145, true, (128903/1000000)⟩, ⟨148, true, (229257/1000000)⟩, ⟨679, true, (130277/1000000)⟩, ⟨167, true, (56591/500000)⟩, ⟨138, true, (301209/1000000)⟩, ⟨123, true, (174967/500000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨567, true, (67939/500000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨59, true, (122429/1000000)⟩, ⟨289, false, (87252462161/100000000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨125, false, (33056505533/40000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 27, 29, 30, 31, 34, 36, 39, 41, 48, 50, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [3, 48, 49, 28, 30, 5, 64], ⟨237, true, (165199/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [4, 49, 50, 29, 20, 61, 36], ⟨279, false, (395453/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,9, false⟩, [5, 50, 51, 30, 9, 19], ⟨179, false, (417799/1000000)⟩⟩, ⟨.polynomial 58, [69, 26], ⟨35, true, (44183/62500)⟩⟩, ⟨.polynomial 59, [70, 27], ⟨39, true, (44183/62500)⟩⟩, ⟨.polynomial 60, [57, 33], ⟨124, true, (89129/125000)⟩⟩, ⟨.polynomial 61, [30, 54], ⟨128, true, (718793/1000000)⟩⟩, ⟨.polynomial 63, [78, 7, 18], ⟨48, true, (433257/1000000)⟩⟩]
def state69 : List Endpoint := [⟨48, true, (433257/1000000)⟩, ⟨128, true, (718793/1000000)⟩, ⟨124, true, (89129/125000)⟩, ⟨39, true, (44183/62500)⟩, ⟨35, true, (44183/62500)⟩, ⟨179, false, (417799/1000000)⟩, ⟨279, false, (395453/1000000)⟩, ⟨237, true, (165199/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 103, [10, 74, 36], ⟨17, true, (19903/62500)⟩⟩, ⟨.polynomial 2, [51, 11, 27], ⟨68, false, (336647/1000000)⟩⟩, ⟨.polynomial 66, [52, 10, 59], ⟨17, false, (18437/40000)⟩⟩, ⟨.polynomial 66, [53, 2, 60], ⟨78, false, (336647/1000000)⟩⟩, ⟨.polynomial 93, [78, 21, 39], ⟨79, true, (323297/1000000)⟩⟩, ⟨.polynomial 67, [18, 74, 70], ⟨123, true, (87569/250000)⟩⟩, ⟨.polynomial 68, [13, 29, 69], ⟨239, true, (100959/250000)⟩⟩, ⟨.polynomial 71, [71, 70, 28], ⟨139, true, (387021/1000000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (387021/1000000)⟩, ⟨239, true, (100959/250000)⟩, ⟨123, true, (87569/250000)⟩, ⟨79, true, (323297/1000000)⟩, ⟨78, false, (336647/1000000)⟩, ⟨17, false, (18437/40000)⟩, ⟨68, false, (336647/1000000)⟩, ⟨17, true, (19903/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 73, [68, 27, 64], ⟨468, true, (332087/1000000)⟩⟩, ⟨.polynomial 104, [49, 27, 65], ⟨568, true, (399277/1000000)⟩⟩, ⟨.polynomial 75, [14, 84, 40, 88, 30], ⟨36, true, (3571/20000)⟩⟩, ⟨.polynomial 76, [0, 53, 14, 89, 66], ⟨69, true, (100039/1000000)⟩⟩, ⟨.polynomial 77, [79, 4, 78, 49, 34], ⟨389, true, (26223/200000)⟩⟩, ⟨.polynomial 78, [15, 71, 40, 46, 59], ⟨149, true, (65907/500000)⟩⟩, ⟨.polynomial 15, [16, 40, 83, 48, 59], ⟨146, true, (142601/500000)⟩⟩, ⟨.polynomial 107, [93, 71, 89, 5, 13], ⟨567, true, (135993/1000000)⟩⟩]
def state71 : List Endpoint := [⟨567, true, (135993/1000000)⟩, ⟨146, true, (142601/500000)⟩, ⟨149, true, (65907/500000)⟩, ⟨389, true, (26223/200000)⟩, ⟨69, true, (100039/1000000)⟩, ⟨36, true, (3571/20000)⟩, ⟨568, true, (399277/1000000)⟩, ⟨468, true, (332087/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 18, [26, 72, 90, 42, 14], ⟨167, true, (1776/15625)⟩⟩, ⟨.polynomial 98, [25, 38, 12, 74, 14], ⟨789, true, (149913/1000000)⟩⟩, ⟨.polynomial 105, [92, 0, 13, 74, 14], ⟨679, true, (65363/500000)⟩⟩, ⟨.polynomial 20, [43, 56, 95, 91, 64], ⟨38, true, (122123/1000000)⟩⟩, ⟨.polynomial 21, [0, 82, 97, 87, 72], ⟨358, true, (6341/62500)⟩⟩, ⟨.polynomial 22, [21, 80, 97, 83, 72], ⟨148, true, (114683/500000)⟩⟩, ⟨.polynomial 79, [97, 63, 95, 80, 47], ⟨59, true, (122557/1000000)⟩⟩, ⟨.polynomial 33, [97, 24, 79, 104, 31, 92, 37], ⟨68, true, (188811/1000000)⟩⟩]
def state72 : List Endpoint := [⟨68, true, (188811/1000000)⟩, ⟨59, true, (122557/1000000)⟩, ⟨148, true, (114683/500000)⟩, ⟨358, true, (6341/62500)⟩, ⟨38, true, (122123/1000000)⟩, ⟨679, true, (65363/500000)⟩, ⟨789, true, (149913/1000000)⟩, ⟨167, true, (1776/15625)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 101, [82, 95, 10, 94, 85, 52, 30], ⟨145, true, (12933/100000)⟩⟩, ⟨.polynomial 82, [102, 88, 66, 55, 2, 64, 73], ⟨357, true, (120629/1000000)⟩⟩, ⟨.polynomial 83, [55, 52, 104, 4, 106, 85, 76], ⟨456, true, (59019/250000)⟩⟩, ⟨.polynomial 38, [108, 83, 28, 101, 51, 10, 77], ⟨267, true, (29761/250000)⟩⟩, ⟨.polynomial 84, [8, 9, 15, 102, 31, 84, 76], ⟨367, true, (53583/500000)⟩⟩, ⟨.polynomial 100, [92, 5, 24, 41, 32, 85, 45], ⟨37, true, (3001/12500)⟩⟩, ⟨.polynomial 99, [0, 84, 93], ⟨79, false, (50547/100000)⟩⟩, ⟨.polynomial 42, [111, 109, 4], ⟨45, true, (105519/250000)⟩⟩]
def state73 : List Endpoint := [⟨45, true, (105519/250000)⟩, ⟨79, false, (50547/100000)⟩, ⟨37, true, (3001/12500)⟩, ⟨367, true, (53583/500000)⟩, ⟨267, true, (29761/250000)⟩, ⟨456, true, (59019/250000)⟩, ⟨357, true, (120629/1000000)⟩, ⟨145, true, (12933/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨45, true, (105519/250000)⟩, ⟨79, false, (50547/100000)⟩, ⟨37, true, (3001/12500)⟩, ⟨367, true, (53583/500000)⟩, ⟨267, true, (29761/250000)⟩, ⟨357, true, (120629/1000000)⟩, ⟨145, true, (12933/100000)⟩, ⟨68, true, (188811/1000000)⟩, ⟨59, true, (122557/1000000)⟩, ⟨148, true, (114683/500000)⟩, ⟨358, true, (6341/62500)⟩, ⟨679, true, (65363/500000)⟩, ⟨167, true, (1776/15625)⟩, ⟨567, true, (135993/1000000)⟩, ⟨146, true, (142601/500000)⟩, ⟨69, true, (100039/1000000)⟩, ⟨468, true, (332087/1000000)⟩, ⟨139, true, (387021/1000000)⟩, ⟨239, true, (100959/250000)⟩, ⟨123, true, (87569/250000)⟩, ⟨17, false, (18437/40000)⟩, ⟨48, true, (433257/1000000)⟩, ⟨128, true, (718793/1000000)⟩, ⟨179, false, (417799/1000000)⟩, ⟨237, true, (165199/1000000)⟩, ⟨78, true, (19417/100000)⟩, ⟨246, false, (434721/1000000)⟩, ⟨16, true, (56133/500000)⟩, ⟨169, false, (85183/250000)⟩, ⟨689, false, (142571/250000)⟩, ⟨578, true, (170399/1000000)⟩, ⟨138, true, (301209/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨589, true, (112743/1000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨19, false, (4736488683/11000000000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 20, 23, 24, 25, 26, 29, 32, 33, 37, 39, 40, 41, 42, 47, 48, 50, 69, 71, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [67, 63, 13], ⟨57, true, (321993/1000000)⟩⟩, ⟨.polynomial 86, [28, 64, 13], ⟨17, true, (31893/100000)⟩⟩, ⟨.polynomial 87, [65, 17, 13], ⟨79, true, (64753/200000)⟩⟩, ⟨.polynomial 48, [63, 7, 52], ⟨246, true, (76261/250000)⟩⟩, ⟨.polynomial 49, [62, 8, 16], ⟨127, true, (81427/250000)⟩⟩, ⟨.polynomial 89, [18, 35, 50], ⟨568, true, (12481/31250)⟩⟩, ⟨.polynomial 54, [18, 52, 51], ⟨168, true, (18729/62500)⟩⟩, ⟨.polynomial 106, [0, 35, 36], ⟨189, false, (76419/125000)⟩⟩]
def state74 : List Endpoint := [⟨189, false, (76419/125000)⟩, ⟨168, true, (18729/62500)⟩, ⟨568, true, (12481/31250)⟩, ⟨127, true, (81427/250000)⟩, ⟨246, true, (76261/250000)⟩, ⟨79, true, (64753/200000)⟩, ⟨17, true, (31893/100000)⟩, ⟨57, true, (321993/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 90, [30, 47], ⟨28, true, (59661/500000)⟩⟩, ⟨.polynomial 91, [25, 35], ⟨248, true, (190967/1000000)⟩⟩, ⟨.polynomial 56, [5, 44], ⟨279, true, (72949/500000)⟩⟩, ⟨.polynomial 92, [27, 40], ⟨489, true, (1837/12500)⟩⟩, ⟨.polynomial 102, [18], ⟨134, false, (87067/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 18, 12, 15, 77, 30, 60], ⟨179, true, (201111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [57, 66, 11, 16, 58, 22], ⟨57, false, (123193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [58, 67, 12, 17, 36, 71, 3], ⟨478, true, (29237/200000)⟩⟩]
def state75 : List Endpoint := [⟨478, true, (29237/200000)⟩, ⟨57, false, (123193/250000)⟩, ⟨179, true, (201111/1000000)⟩, ⟨134, false, (87067/100000)⟩, ⟨489, true, (1837/12500)⟩, ⟨279, true, (72949/500000)⟩, ⟨248, true, (190967/1000000)⟩, ⟨28, true, (59661/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 68, 13, 18, 82, 26, 49], ⟨578, true, (42601/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [57, 11, 24, 84, 25, 79], ⟨69, true, (100067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [58, 12, 25, 85, 55, 51], ⟨689, false, (285063/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,9, false⟩, [39, 31, 82, 46, 57, 42], ⟨169, false, (85149/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [59, 66, 45, 18, 90, 55], ⟨127, false, (247677/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [22, 32, 3, 84, 92, 45, 39], ⟨236, true, (82241/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [58, 36, 80, 18, 12, 44], ⟨268, true, (271857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 37, 81, 19, 84, 79, 54], ⟨368, true, (165847/1000000)⟩⟩]
def state76 : List Endpoint := [⟨368, true, (165847/1000000)⟩, ⟨268, true, (271857/1000000)⟩, ⟨236, true, (82241/500000)⟩, ⟨127, false, (247677/500000)⟩, ⟨169, false, (85149/250000)⟩, ⟨689, false, (285063/500000)⟩, ⟨69, true, (100067/1000000)⟩, ⟨578, true, (42601/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [60, 38, 82, 20, 59, 33], ⟨168, false, (422657/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [60, 18, 2, 83, 95, 90], ⟨16, true, (351/3125)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [61, 19, 3, 84, 62, 16], ⟨246, false, (434169/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [2, 72, 73, 39, 92, 34], ⟨78, true, (777/4000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [3, 73, 74, 40, 47, 6, 89], ⟨237, true, (82669/500000)⟩⟩, ⟨.polynomial 58, [92, 32], ⟨35, true, (88377/125000)⟩⟩, ⟨.polynomial 59, [93, 33], ⟨39, true, (88377/125000)⟩⟩, ⟨.polynomial 60, [80, 43], ⟨124, true, (356757/500000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (356757/500000)⟩, ⟨39, true, (88377/125000)⟩, ⟨35, true, (88377/125000)⟩, ⟨237, true, (82669/500000)⟩, ⟨78, true, (777/4000)⟩, ⟨246, false, (434169/1000000)⟩, ⟨16, true, (351/3125)⟩, ⟨168, false, (422657/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨124, true, (356757/500000)⟩, ⟨39, true, (88377/125000)⟩, ⟨35, true, (88377/125000)⟩, ⟨237, true, (82669/500000)⟩, ⟨78, true, (777/4000)⟩, ⟨246, false, (434169/1000000)⟩, ⟨16, true, (351/3125)⟩, ⟨368, true, (165847/1000000)⟩, ⟨236, true, (82241/500000)⟩, ⟨127, false, (247677/500000)⟩, ⟨169, false, (85149/250000)⟩, ⟨689, false, (285063/500000)⟩, ⟨69, true, (100067/1000000)⟩, ⟨578, true, (42601/250000)⟩, ⟨478, true, (29237/200000)⟩, ⟨57, false, (123193/250000)⟩, ⟨179, true, (201111/1000000)⟩, ⟨134, false, (87067/100000)⟩, ⟨279, true, (72949/500000)⟩, ⟨28, true, (59661/500000)⟩, ⟨189, false, (76419/125000)⟩, ⟨168, true, (18729/62500)⟩, ⟨45, true, (105519/250000)⟩, ⟨37, true, (3001/12500)⟩, ⟨267, true, (29761/250000)⟩, ⟨59, true, (122557/1000000)⟩, ⟨148, true, (114683/500000)⟩, ⟨679, true, (65363/500000)⟩, ⟨167, true, (1776/15625)⟩, ⟨567, true, (135993/1000000)⟩, ⟨138, true, (301209/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 32, 34, 36, 40, 41, 43, 44, 45, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 61, [24, 42], ⟨128, true, (359447/500000)⟩⟩, ⟨.polynomial 63, [66, 5, 15], ⟨48, true, (86687/200000)⟩⟩, ⟨.polynomial 103, [8, 62, 30], ⟨17, true, (39873/125000)⟩⟩, ⟨.polynomial 2, [39, 9, 24], ⟨68, false, (336111/1000000)⟩⟩, ⟨.polynomial 66, [40, 8, 47], ⟨17, false, (92169/200000)⟩⟩, ⟨.polynomial 66, [41, 2, 48], ⟨78, false, (336111/1000000)⟩⟩, ⟨.polynomial 93, [66, 18, 33], ⟨79, true, (323793/1000000)⟩⟩, ⟨.polynomial 67, [15, 62, 58], ⟨123, true, (175241/500000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (175241/500000)⟩, ⟨79, true, (323793/1000000)⟩, ⟨78, false, (336111/1000000)⟩, ⟨17, false, (92169/200000)⟩, ⟨68, false, (336111/1000000)⟩, ⟨17, true, (39873/125000)⟩, ⟨48, true, (86687/200000)⟩, ⟨128, true, (359447/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 68, [11, 26, 57], ⟨239, true, (101059/250000)⟩⟩, ⟨.polynomial 71, [59, 58, 25], ⟨139, true, (387111/1000000)⟩⟩, ⟨.polynomial 73, [56, 24, 52], ⟨468, true, (66437/200000)⟩⟩, ⟨.polynomial 104, [40, 24, 53], ⟨568, true, (399397/1000000)⟩⟩, ⟨.polynomial 75, [14, 72, 35, 76, 27], ⟨36, true, (178743/1000000)⟩⟩, ⟨.polynomial 76, [0, 38, 14, 77, 54], ⟨69, true, (100101/1000000)⟩⟩, ⟨.polynomial 77, [67, 4, 66, 44, 31], ⟨389, true, (131189/1000000)⟩⟩, ⟨.polynomial 12, [78, 62, 40, 63, 54], ⟨589, true, (112761/1000000)⟩⟩]
def state79 : List Endpoint := [⟨589, true, (112761/1000000)⟩, ⟨389, true, (131189/1000000)⟩, ⟨69, true, (100101/1000000)⟩, ⟨36, true, (178743/1000000)⟩, ⟨568, true, (399397/1000000)⟩, ⟨468, true, (66437/200000)⟩, ⟨139, true, (387111/1000000)⟩, ⟨239, true, (101059/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 15, [16, 37, 71, 42, 49], ⟨146, true, (17863/62500)⟩⟩, ⟨.polynomial 107, [81, 59, 77, 5, 13], ⟨567, true, (136243/1000000)⟩⟩, ⟨.polynomial 18, [24, 60, 78, 39, 14], ⟨167, true, (113993/1000000)⟩⟩, ⟨.polynomial 98, [23, 35, 12, 62, 14], ⟨789, true, (4691/31250)⟩⟩, ⟨.polynomial 105, [80, 0, 13, 62, 14], ⟨679, true, (65563/500000)⟩⟩, ⟨.polynomial 20, [40, 51, 83, 79, 54], ⟨38, true, (30533/250000)⟩⟩, ⟨.polynomial 21, [0, 70, 85, 75, 60], ⟨358, true, (50729/500000)⟩⟩, ⟨.polynomial 22, [21, 68, 85, 71, 60], ⟨148, true, (22943/100000)⟩⟩]
def state80 : List Endpoint := [⟨148, true, (22943/100000)⟩, ⟨358, true, (50729/500000)⟩, ⟨38, true, (30533/250000)⟩, ⟨679, true, (65563/500000)⟩, ⟨789, true, (4691/31250)⟩, ⟨167, true, (113993/1000000)⟩, ⟨567, true, (136243/1000000)⟩, ⟨146, true, (17863/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 79, [85, 8, 83, 68, 44], ⟨59, true, (4909/40000)⟩⟩, ⟨.polynomial 33, [85, 24, 67, 92, 29, 80, 34], ⟨68, true, (94449/500000)⟩⟩, ⟨.polynomial 82, [89, 75, 10, 49, 1, 57, 61], ⟨357, true, (12069/100000)⟩⟩, ⟨.polynomial 83, [49, 48, 91, 3, 93, 72, 63], ⟨456, true, (11837/50000)⟩⟩, ⟨.polynomial 38, [95, 70, 27, 88, 47, 9, 64], ⟨267, true, (119113/1000000)⟩⟩, ⟨.polynomial 84, [7, 8, 14, 89, 30, 71, 64], ⟨367, true, (2681/25000)⟩⟩, ⟨.polynomial 100, [79, 4, 23, 37, 31, 72, 41], ⟨37, true, (240333/1000000)⟩⟩, ⟨.polynomial 99, [0, 71, 80], ⟨79, false, (505217/1000000)⟩⟩]
def state81 : List Endpoint := [⟨79, false, (505217/1000000)⟩, ⟨37, true, (240333/1000000)⟩, ⟨367, true, (2681/25000)⟩, ⟨267, true, (119113/1000000)⟩, ⟨456, true, (11837/50000)⟩, ⟨357, true, (12069/100000)⟩, ⟨68, true, (94449/500000)⟩, ⟨59, true, (4909/40000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨79, false, (505217/1000000)⟩, ⟨37, true, (240333/1000000)⟩, ⟨367, true, (2681/25000)⟩, ⟨267, true, (119113/1000000)⟩, ⟨456, true, (11837/50000)⟩, ⟨357, true, (12069/100000)⟩, ⟨68, true, (94449/500000)⟩, ⟨59, true, (4909/40000)⟩, ⟨148, true, (22943/100000)⟩, ⟨358, true, (50729/500000)⟩, ⟨679, true, (65563/500000)⟩, ⟨789, true, (4691/31250)⟩, ⟨167, true, (113993/1000000)⟩, ⟨567, true, (136243/1000000)⟩, ⟨146, true, (17863/62500)⟩, ⟨589, true, (112761/1000000)⟩, ⟨69, true, (100101/1000000)⟩, ⟨36, true, (178743/1000000)⟩, ⟨468, true, (66437/200000)⟩, ⟨139, true, (387111/1000000)⟩, ⟨239, true, (101059/250000)⟩, ⟨123, true, (175241/500000)⟩, ⟨48, true, (86687/200000)⟩, ⟨128, true, (359447/500000)⟩, ⟨39, true, (88377/125000)⟩, ⟨237, true, (82669/500000)⟩, ⟨78, true, (777/4000)⟩, ⟨246, false, (434169/1000000)⟩, ⟨16, true, (351/3125)⟩, ⟨169, false, (85149/250000)⟩, ⟨689, false, (285063/500000)⟩, ⟨578, true, (42601/250000)⟩, ⟨138, true, (301209/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 30, 31, 33, 35, 36, 37, 38, 42, 43, 45, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 42, [66, 64, 4], ⟨45, true, (21137/50000)⟩⟩, ⟨.polynomial 43, [65, 61, 14], ⟨57, true, (322243/1000000)⟩⟩, ⟨.polynomial 86, [30, 62, 14], ⟨17, true, (319313/1000000)⟩⟩, ⟨.polynomial 87, [63, 19, 13], ⟨79, true, (324227/1000000)⟩⟩, ⟨.polynomial 48, [61, 7, 51], ⟨246, true, (305113/1000000)⟩⟩, ⟨.polynomial 49, [60, 8, 17], ⟨127, true, (163053/500000)⟩⟩, ⟨.polynomial 108, [11, 8, 19], ⟨356, true, (364173/1000000)⟩⟩, ⟨.polynomial 89, [20, 38, 50], ⟨568, true, (399647/1000000)⟩⟩]
def state82 : List Endpoint := [⟨568, true, (399647/1000000)⟩, ⟨356, true, (364173/1000000)⟩, ⟨127, true, (163053/500000)⟩, ⟨246, true, (305113/1000000)⟩, ⟨79, true, (324227/1000000)⟩, ⟨17, true, (319313/1000000)⟩, ⟨57, true, (322243/1000000)⟩, ⟨45, true, (21137/50000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [20, 52, 51], ⟨168, true, (299993/1000000)⟩⟩, ⟨.polynomial 106, [0, 38, 39], ⟨189, false, (610729/1000000)⟩⟩, ⟨.polynomial 55, [53, 20, 21], ⟨689, true, (187119/500000)⟩⟩, ⟨.polynomial 90, [34, 49], ⟨28, true, (59669/500000)⟩⟩, ⟨.polynomial 91, [30, 39], ⟨248, true, (191203/1000000)⟩⟩, ⟨.polynomial 56, [7, 47], ⟨279, true, (36519/250000)⟩⟩, ⟨.polynomial 92, [32, 44], ⟨489, true, (29411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [57, 8, 79, 32, 39, 22], ⟨69, true, (12517/125000)⟩⟩]
def state83 : List Endpoint := [⟨69, true, (12517/125000)⟩, ⟨489, true, (29411/200000)⟩, ⟨279, true, (36519/250000)⟩, ⟨248, true, (191203/1000000)⟩, ⟨28, true, (59669/500000)⟩, ⟨689, true, (187119/500000)⟩, ⟨189, false, (610729/1000000)⟩, ⟨168, true, (299993/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 21, 14, 17, 77, 35, 61], ⟨179, true, (50307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [58, 67, 13, 18, 59, 24], ⟨57, false, (246211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [59, 68, 14, 19, 40, 71, 3], ⟨478, true, (18281/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [60, 69, 15, 20, 82, 28, 34], ⟨578, true, (170413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [59, 12, 26, 84, 57, 35], ⟨689, false, (570023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [59, 65, 47, 18, 88, 56], ⟨127, false, (247633/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [22, 32, 6, 82, 90, 47, 42], ⟨236, true, (164629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [59, 37, 78, 18, 10, 46], ⟨268, true, (10879/40000)⟩⟩]
def state84 : List Endpoint := [⟨268, true, (10879/40000)⟩, ⟨236, true, (164629/1000000)⟩, ⟨127, false, (247633/500000)⟩, ⟨689, false, (570023/1000000)⟩, ⟨578, true, (170413/1000000)⟩, ⟨478, true, (18281/125000)⟩, ⟨57, false, (246211/500000)⟩, ⟨179, true, (50307/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 38, 79, 19, 82, 77, 56], ⟨368, true, (165863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [61, 39, 80, 20, 61], ⟨146, false, (59219/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [62, 40, 81, 21, 61, 34], ⟨168, false, (84517/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [62, 18, 3, 82, 94, 89], ⟨16, true, (56179/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [63, 19, 4, 83, 64, 15], ⟨246, false, (433793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [64, 20, 5, 84, 64], ⟨268, false, (214873/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [3, 73, 74, 42, 92, 36], ⟨78, true, (97151/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [4, 74, 75, 43, 52, 8, 89], ⟨237, true, (41357/250000)⟩⟩]
def state85 : List Endpoint := [⟨237, true, (41357/250000)⟩, ⟨78, true, (97151/500000)⟩, ⟨268, false, (214873/500000)⟩, ⟨246, false, (433793/1000000)⟩, ⟨16, true, (56179/500000)⟩, ⟨168, false, (84517/200000)⟩, ⟨146, false, (59219/125000)⟩, ⟨368, true, (165863/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨237, true, (41357/250000)⟩, ⟨78, true, (97151/500000)⟩, ⟨268, false, (214873/500000)⟩, ⟨246, false, (433793/1000000)⟩, ⟨16, true, (56179/500000)⟩, ⟨146, false, (59219/125000)⟩, ⟨368, true, (165863/1000000)⟩, ⟨127, false, (247633/500000)⟩, ⟨689, false, (570023/1000000)⟩, ⟨578, true, (170413/1000000)⟩, ⟨478, true, (18281/125000)⟩, ⟨57, false, (246211/500000)⟩, ⟨179, true, (50307/250000)⟩, ⟨69, true, (12517/125000)⟩, ⟨279, true, (36519/250000)⟩, ⟨28, true, (59669/500000)⟩, ⟨689, true, (187119/500000)⟩, ⟨189, false, (610729/1000000)⟩, ⟨168, true, (299993/1000000)⟩, ⟨246, true, (305113/1000000)⟩, ⟨45, true, (21137/50000)⟩, ⟨37, true, (240333/1000000)⟩, ⟨367, true, (2681/25000)⟩, ⟨267, true, (119113/1000000)⟩, ⟨59, true, (4909/40000)⟩, ⟨148, true, (22943/100000)⟩, ⟨358, true, (50729/500000)⟩, ⟨679, true, (65563/500000)⟩, ⟨167, true, (113993/1000000)⟩, ⟨567, true, (136243/1000000)⟩, ⟨378, true, (115209/1000000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨89, false, (87623/100000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62981306417/200000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 27, 31, 33, 34, 35, 39, 40, 41, 42, 44, 45, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 58, [53, 22], ⟨35, true, (70709/100000)⟩⟩, ⟨.polynomial 59, [54, 23], ⟨39, true, (70709/100000)⟩⟩, ⟨.polynomial 60, [44, 30], ⟨124, true, (713843/1000000)⟩⟩, ⟨.polynomial 61, [26, 41], ⟨128, true, (718963/1000000)⟩⟩, ⟨.polynomial 63, [62, 5, 14], ⟨48, true, (8671/20000)⟩⟩, ⟨.polynomial 2, [39, 9, 23], ⟨68, false, (5246/15625)⟩⟩, ⟨.polynomial 66, [40, 7, 45], ⟨17, false, (460793/1000000)⟩⟩, ⟨.polynomial 93, [60, 20, 34], ⟨79, true, (162131/500000)⟩⟩]
def state86 : List Endpoint := [⟨79, true, (162131/500000)⟩, ⟨17, false, (460793/1000000)⟩, ⟨68, false, (5246/15625)⟩, ⟨48, true, (8671/20000)⟩, ⟨128, true, (718963/1000000)⟩, ⟨124, true, (713843/1000000)⟩, ⟨39, true, (70709/100000)⟩, ⟨35, true, (70709/100000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 68, [8, 22, 53], ⟨239, true, (50563/125000)⟩⟩, ⟨.polynomial 71, [55, 54, 21], ⟨139, true, (96807/250000)⟩⟩, ⟨.polynomial 73, [52, 20, 48], ⟨468, true, (41531/125000)⟩⟩, ⟨.polynomial 104, [40, 20, 49], ⟨568, true, (49957/125000)⟩⟩, ⟨.polynomial 75, [11, 65, 33, 69, 23], ⟨36, true, (44733/250000)⟩⟩, ⟨.polynomial 12, [69, 56, 37, 57, 49], ⟨589, true, (7049/62500)⟩⟩, ⟨.polynomial 15, [11, 32, 63, 39, 45], ⟨146, true, (14311/50000)⟩⟩, ⟨.polynomial 107, [72, 53, 68, 3, 9], ⟨567, true, (8529/62500)⟩⟩]
def state87 : List Endpoint := [⟨567, true, (8529/62500)⟩, ⟨146, true, (14311/50000)⟩, ⟨589, true, (7049/62500)⟩, ⟨36, true, (44733/250000)⟩, ⟨568, true, (49957/125000)⟩, ⟨468, true, (41531/125000)⟩, ⟨139, true, (96807/250000)⟩, ⟨239, true, (50563/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 18, [20, 54, 69, 34, 10], ⟨167, true, (114219/1000000)⟩⟩, ⟨.polynomial 97, [66, 33, 65, 35, 19], ⟨169, true, (36477/250000)⟩⟩, ⟨.polynomial 22, [13, 59, 73, 62, 53], ⟨148, true, (229471/1000000)⟩⟩, ⟨.polynomial 79, [73, 5, 71, 59, 36], ⟨59, true, (61427/500000)⟩⟩, ⟨.polynomial 33, [73, 16, 58, 80, 21, 69, 27], ⟨68, true, (94477/500000)⟩⟩, ⟨.polynomial 82, [77, 66, 7, 42, 1, 51, 54], ⟨357, true, (60373/500000)⟩⟩, ⟨.polynomial 37, [71, 32, 40, 73, 18, 64, 24], ⟨147, true, (126079/500000)⟩⟩, ⟨.polynomial 83, [43, 41, 80, 4, 82, 64, 57], ⟨456, true, (237197/1000000)⟩⟩]
def state88 : List Endpoint := [⟨456, true, (237197/1000000)⟩, ⟨147, true, (126079/500000)⟩, ⟨357, true, (60373/500000)⟩, ⟨68, true, (94477/500000)⟩, ⟨59, true, (61427/500000)⟩, ⟨148, true, (229471/1000000)⟩, ⟨169, true, (36477/250000)⟩, ⟨167, true, (114219/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨456, true, (237197/1000000)⟩, ⟨147, true, (126079/500000)⟩, ⟨357, true, (60373/500000)⟩, ⟨68, true, (94477/500000)⟩, ⟨148, true, (229471/1000000)⟩, ⟨169, true, (36477/250000)⟩, ⟨167, true, (114219/1000000)⟩, ⟨567, true, (8529/62500)⟩, ⟨146, true, (14311/50000)⟩, ⟨36, true, (44733/250000)⟩, ⟨468, true, (41531/125000)⟩, ⟨139, true, (96807/250000)⟩, ⟨239, true, (50563/125000)⟩, ⟨79, true, (162131/500000)⟩, ⟨17, false, (460793/1000000)⟩, ⟨48, true, (8671/20000)⟩, ⟨128, true, (718963/1000000)⟩, ⟨124, true, (713843/1000000)⟩, ⟨39, true, (70709/100000)⟩, ⟨246, false, (433793/1000000)⟩, ⟨16, true, (56179/500000)⟩, ⟨146, false, (59219/125000)⟩, ⟨368, true, (165863/1000000)⟩, ⟨689, false, (570023/1000000)⟩, ⟨578, true, (170413/1000000)⟩, ⟨478, true, (18281/125000)⟩, ⟨28, true, (59669/500000)⟩, ⟨246, true, (305113/1000000)⟩, ⟨358, true, (50729/500000)⟩, ⟨128, false, (41136901287/50000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨18, false, (149619/200000)⟩, ⟨58, false, (87623/100000)⟩, ⟨35, false, (437847/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 28, 29, 30, 32, 33, 34, 39, 43, 50, 55, 56, 58, 59, 61, 62, 63, 64, 66, 69, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 38, [50, 34, 16, 44, 26, 6, 31], ⟨267, true, (2979/25000)⟩⟩, ⟨.polynomial 100, [39, 4, 14, 23, 19, 35, 24], ⟨37, true, (240543/1000000)⟩⟩, ⟨.polynomial 41, [19, 36, 43, 27, 29, 37, 23], ⟨278, true, (45747/200000)⟩⟩, ⟨.polynomial 109, [12, 23, 42], ⟨13, true, (38429/100000)⟩⟩, ⟨.polynomial 43, [51, 48, 11], ⟨57, true, (10077/31250)⟩⟩, ⟨.polynomial 86, [19, 49, 11], ⟨16, false, (126787/500000)⟩⟩, ⟨.polynomial 86, [26, 50, 12], ⟨17, true, (319577/1000000)⟩⟩, ⟨.polynomial 48, [50, 6, 44], ⟨246, true, (7629/25000)⟩⟩]
def state89 : List Endpoint := [⟨246, true, (7629/25000)⟩, ⟨17, true, (319577/1000000)⟩, ⟨16, false, (126787/500000)⟩, ⟨57, true, (10077/31250)⟩, ⟨13, true, (38429/100000)⟩, ⟨278, true, (45747/200000)⟩, ⟨37, true, (240543/1000000)⟩, ⟨267, true, (2979/25000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 49, [49, 7, 14], ⟨127, true, (326379/1000000)⟩⟩, ⟨.polynomial 50, [50, 49, 14], ⟨129, true, (82977/250000)⟩⟩, ⟨.polynomial 89, [17, 34, 44], ⟨568, true, (399877/1000000)⟩⟩, ⟨.polynomial 54, [17, 46, 45], ⟨168, true, (300219/1000000)⟩⟩, ⟨.polynomial 91, [22, 31], ⟨248, true, (191361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 15, 8, 11, 58, 24, 49], ⟨179, true, (40269/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [46, 3, 17, 61, 47, 42], ⟨356, false, (116629/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [45, 23, 56, 7, 2, 31], ⟨268, true, (54411/200000)⟩⟩]
def state90 : List Endpoint := [⟨268, true, (54411/200000)⟩, ⟨356, false, (116629/200000)⟩, ⟨179, true, (40269/200000)⟩, ⟨248, true, (191361/1000000)⟩, ⟨168, true, (300219/1000000)⟩, ⟨568, true, (399877/1000000)⟩, ⟨129, true, (82977/250000)⟩, ⟨127, true, (326379/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [46, 24, 57, 8, 45, 20], ⟨168, false, (52817/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [46, 5, 1, 58, 67, 63], ⟨16, true, (112383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,1, false⟩, [47, 6, 2, 59, 35, 22], ⟨146, true, (286421/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [2, 53, 54, 25, 65, 22], ⟨78, true, (194337/1000000)⟩⟩]
def state91 : List Endpoint := [⟨78, true, (194337/1000000)⟩, ⟨146, true, (286421/1000000)⟩, ⟨16, true, (112383/1000000)⟩, ⟨168, false, (52817/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-70709/100000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-38429/100000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-8671/20000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-50563/125000),[])]
def factor5 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-718963/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-82977/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((762803/1000000),[]), (1,[3, 6])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-112383/1000000),[])]
def factor10 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((126787/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-286421/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-94477/500000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-40269/200000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-319577/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-126079/500000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-194337/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-7629/25000),[])]
def factor24 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-326379/1000000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-54411/200000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-45747/200000),[])]
def factor27 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((116629/200000),[])]
def factor28 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-300219/1000000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-10077/31250),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), (2,[6, 9]), (-1,[0, 6]), (-2,[7, 8]), (1,[0, 8]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), ((-10137/20000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), (2,[6, 9]), (-1,[1, 9]), (-2,[7, 8]), (1,[1, 7]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), ((-10137/20000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (70709/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((70709/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (38429/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((38429/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (8671/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((8671/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (50563/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((50563/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (718963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((718963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (82977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((82977/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (237197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((237197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (112383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((112383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (126787/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((126787/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (286421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((286421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (94477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((94477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (40269/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((40269/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (319577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((319577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (126079/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((126079/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (194337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((194337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (7629/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((7629/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (326379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((326379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (54411/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((54411/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (45747/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((45747/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (116629/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((116629/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (300219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((300219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (10077/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((10077/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation39.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((17463/100000),(35573/200000)), ((65047/200000),(334919/1000000)), ((848103/1000000),(857787/1000000)), ((393443/500000),(103087/125000)), ((104703/125000),(857787/1000000)), ((81777/100000),(103087/125000)), ((250519/1000000),(66363/250000)), ((5486/15625),(107993/250000)), ((76031/125000),(620351/1000000)), ((370839/1000000),(394459/1000000)), ((956001/1000000),1), ((17463/100000),(217701/1000000)), ((4091/12500),(347443/1000000)), ((992077/1000000),1)]

def box0 : Box := [((12377/100000),(35573/200000)), ((62153/500000),(491089/1000000)), ((145133/200000),(437847/500000)), ((13933/25000),(174373/200000)), ((516421/1000000),(437847/500000)), ((81777/100000),(174373/200000)), ((62153/500000),(7028/15625)), ((286213/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((57243/200000),(131493/200000)), ((172961/200000),1), ((12377/100000),(87663/200000)), ((149913/1000000),(31657/55000)), ((21247/25000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(145133/200000)⟩, ⟨0,13,true,(21247/25000)⟩, ⟨1,0,false,(17321/40000)⟩, ⟨1,5,true,(56261/100000)⟩, ⟨2,3,true,(13933/25000)⟩, ⟨2,11,false,(87663/200000)⟩, ⟨3,0,false,(35573/200000)⟩, ⟨3,5,true,(81777/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12377/100000),(35573/200000)), ((62153/500000),(14107/40000)), ((145133/200000),(437847/500000)), ((13933/25000),(174373/200000)), ((104703/125000),(437847/500000)), ((81777/100000),(830421/1000000)), ((62153/500000),(7028/15625)), ((286213/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((57243/200000),(131493/200000)), ((927689/1000000),1), ((12377/100000),(87663/200000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup1 : List Cut := [⟨3,10,true,(927689/1000000)⟩, ⟨4,1,false,(47119/100000)⟩, ⟨5,1,false,(14107/40000)⟩, ⟨6,12,true,(4091/12500)⟩, ⟨7,4,true,(104703/125000)⟩, ⟨7,5,false,(830421/1000000)⟩, ⟨7,12,false,(7307/20000)⟩, ⟨7,13,true,(992077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12377/100000),(35573/200000)), ((62153/500000),(14107/40000)), ((145133/200000),(437847/500000)), ((13933/25000),(829957/1000000)), ((104703/125000),(437847/500000)), ((81777/100000),(830421/1000000)), ((39759/250000),(396269/1000000)), ((78181/250000),(543927/1000000)), ((452241/1000000),(696803/1000000)), ((57243/200000),(307111/500000)), ((927689/1000000),1), ((12377/100000),(87663/200000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup2 : List Cut := [⟨8,3,false,(829957/1000000)⟩, ⟨9,6,true,(39759/250000)⟩, ⟨10,6,false,(396269/1000000)⟩, ⟨11,7,false,(286703/500000)⟩, ⟨12,7,false,(543927/1000000)⟩, ⟨13,7,true,(78181/250000)⟩, ⟨14,9,false,(307111/500000)⟩, ⟨15,8,true,(452241/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12377/100000),(35573/200000)), ((65047/200000),(14107/40000)), ((145133/200000),(437847/500000)), ((13933/25000),(829957/1000000)), ((104703/125000),(437847/500000)), ((81777/100000),(830421/1000000)), ((250519/1000000),(66363/250000)), ((162691/500000),(455779/1000000)), ((452241/1000000),(620351/1000000)), ((318107/1000000),(289027/500000)), ((927689/1000000),1), ((12377/100000),(87663/200000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(289027/500000)⟩, ⟨17,9,true,(318107/1000000)⟩, ⟨18,6,true,(250519/1000000)⟩, ⟨18,7,false,(455779/1000000)⟩, ⟨19,7,true,(162691/500000)⟩, ⟨20,1,true,(65047/200000)⟩, ⟨20,6,false,(66363/250000)⟩, ⟨21,8,false,(620351/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12377/100000),(35573/200000)), ((65047/200000),(14107/40000)), ((145133/200000),(857787/1000000)), ((13933/25000),(829957/1000000)), ((104703/125000),(437847/500000)), ((81777/100000),(830421/1000000)), ((250519/1000000),(66363/250000)), ((5486/15625),(107993/250000)), ((588837/1000000),(620351/1000000)), ((370839/1000000),(112019/200000)), ((927689/1000000),1), ((12377/100000),(87663/200000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup4 : List Cut := [⟨22,9,false,(112019/200000)⟩, ⟨23,7,true,(340439/1000000)⟩, ⟨24,8,true,(498901/1000000)⟩, ⟨25,7,true,(5486/15625)⟩, ⟨26,9,true,(370839/1000000)⟩, ⟨27,2,false,(857787/1000000)⟩, ⟨28,7,false,(107993/250000)⟩, ⟨29,8,true,(588837/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12377/100000),(35573/200000)), ((65047/200000),(344471/1000000)), ((104703/125000),(857787/1000000)), ((159713/250000),(829957/1000000)), ((104703/125000),(857787/1000000)), ((81777/100000),(830421/1000000)), ((250519/1000000),(66363/250000)), ((5486/15625),(107993/250000)), ((76031/125000),(620351/1000000)), ((370839/1000000),(394459/1000000)), ((927689/1000000),1), ((12377/100000),(87663/200000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup5 : List Cut := [⟨29,9,false,(401771/1000000)⟩, ⟨30,1,false,(344471/1000000)⟩, ⟨30,4,false,(870259/1000000)⟩, ⟨30,8,true,(76031/125000)⟩, ⟨30,9,false,(394459/1000000)⟩, ⟨31,3,true,(159713/250000)⟩, ⟨32,2,true,(104703/125000)⟩, ⟨32,4,false,(857787/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((17463/100000),(35573/200000)), ((65047/200000),(334919/1000000)), ((848103/1000000),(857787/1000000)), ((393443/500000),(103087/125000)), ((104703/125000),(857787/1000000)), ((81777/100000),(103087/125000)), ((250519/1000000),(66363/250000)), ((5486/15625),(107993/250000)), ((76031/125000),(620351/1000000)), ((370839/1000000),(394459/1000000)), ((927689/1000000),1), ((17463/100000),(217701/1000000)), ((4091/12500),(7307/20000)), ((992077/1000000),1)]
def cutGroup6 : List Cut := [⟨33,0,true,(17463/100000)⟩, ⟨33,1,false,(334919/1000000)⟩, ⟨33,2,true,(848103/1000000)⟩, ⟨34,11,true,(17463/100000)⟩, ⟨35,3,true,(393443/500000)⟩, ⟨35,11,false,(217701/1000000)⟩, ⟨36,3,false,(103087/125000)⟩, ⟨37,5,false,(103087/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨37,12,false,(347443/1000000)⟩, ⟨38,10,true,(956001/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_false p hbox hs hstate91


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpppmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmpmp
