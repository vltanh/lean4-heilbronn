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

/-! The scalar contradiction of the HA/RE route Rmpppmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmpmm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (103211954151/125000000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨148, false, (149619/200000)⟩, ⟨145, false, (240926754207/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437847/500000)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨123, false, (32755444931/50000000000)⟩, ⟨235, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨17, false, (104254968057/200000000000)⟩, ⟨58, false, (87623/100000)⟩, ⟨57, false, (106101417421/200000000000)⟩, ⟨48, false, (149619/200000)⟩, ⟨14, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨29, false, (1168033694353/2200000000000)⟩, ⟨24, false, (1670242589/2500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (49543341379/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (946503579513/2750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (40574446263/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (103211954151/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((103211954151/125000000000))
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
    cap_seed hs (4,1,8) true (149619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((149619/200000))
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
    cap_seed hs (3,5,1) true (437847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437847/500000))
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
    cap_seed hs (2,5,8) false (16543238529/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((16543238529/20000000000))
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
    cap_seed hs (2,3,9) true (187847/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187847/250000))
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
    cap_seed hs (2,3,5) true (187847/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187847/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (32755444931/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((32755444931/50000000000))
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
    cap_seed hs (0,5,7) false (106101417421/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((106101417421/200000000000))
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
    cap_seed hs (0,3,4) true (1027616097/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1027616097/1250000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (49543341379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-49543341379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (20650172799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-20650172799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 1 7 8 9
def clause : Clause := [[(-1,[178, 39]), (-1,[789, 13]), (1,[189, 37]), (-1,[179, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(-1,[17, 389]), (-1,[178, 39]), (1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 3 7 9
def clause : Clause := [[(1,[37, 189]), (-1,[379, 18]), (-1,[79, 138]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 3 1 9
def clause : Clause := [[(-1,[123, 789]), (1,[139, 278]), (-1,[129, 378]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (-1,[239, 67]), (1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 65, 40], ⟨37, false, (9331/20000)⟩⟩, ⟨.polynomial 1, [78, 76, 40], ⟨45, true, (142543/500000)⟩⟩, ⟨.polynomial 2, [85, 77, 84, 79, 22], ⟨36, true, (151867/1000000)⟩⟩, ⟨.polynomial 3, [85, 71, 84, 75, 24], ⟨15, true, (107911/1000000)⟩⟩, ⟨.polynomial 4, [84, 51, 83, 52, 28], ⟨389, true, (889/8000)⟩⟩, ⟨.polynomial 5, [68, 53, 67, 54, 18], ⟨138, true, (113163/1000000)⟩⟩, ⟨.polynomial 6, [2, 51, 80, 52, 29], ⟨157, true, (46057/250000)⟩⟩, ⟨.polynomial 7, [80, 44, 79, 45, 27], ⟨589, true, (108679/1000000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (108679/1000000)⟩, ⟨157, true, (46057/250000)⟩, ⟨138, true, (113163/1000000)⟩, ⟨389, true, (889/8000)⟩, ⟨15, true, (107911/1000000)⟩, ⟨36, true, (151867/1000000)⟩, ⟨45, true, (142543/500000)⟩, ⟨37, false, (9331/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 42, 54, 45, 12], ⟨359, true, (128651/1000000)⟩⟩, ⟨.polynomial 9, [90, 43, 77, 55, 14], ⟨15, true, (27673/250000)⟩⟩, ⟨.polynomial 10, [70, 54, 65, 59, 21], ⟨146, true, (172077/1000000)⟩⟩, ⟨.polynomial 11, [81, 51, 76, 54, 10], ⟨179, true, (111229/1000000)⟩⟩, ⟨.polynomial 12, [92, 50, 85, 60, 30], ⟨358, true, (9911/100000)⟩⟩, ⟨.polynomial 13, [82, 40, 77, 43, 13], ⟨78, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [93, 48, 82, 5, 19], ⟨59, true, (110879/1000000)⟩⟩, ⟨.polynomial 15, [80, 10, 79, 55, 36], ⟨789, true, (113941/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (113941/1000000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨358, true, (9911/100000)⟩, ⟨179, true, (111229/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨15, true, (27673/250000)⟩, ⟨359, true, (128651/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 50, 68, 53, 18], ⟨259, true, (60663/500000)⟩⟩, ⟨.polynomial 17, [47, 96, 1, 98, 5, 97, 17], ⟨37, true, (31251/200000)⟩⟩, ⟨.polynomial 18, [81, 95, 62, 105, 73, 101, 37], ⟨236, true, (1872/15625)⟩⟩, ⟨.polynomial 19, [49, 101, 60, 9, 13, 93, 35], ⟨137, true, (121439/1000000)⟩⟩, ⟨.polynomial 20, [0, 5, 60, 10, 62, 94, 43], ⟨179, true, (58011/500000)⟩⟩, ⟨.polynomial 21, [62, 6, 16, 95, 61, 94, 44], ⟨789, true, (30221/250000)⟩⟩, ⟨.polynomial 22, [55, 102, 62, 95, 13, 8, 36], ⟨357, true, (1623/15625)⟩⟩, ⟨.polynomial 23, [53, 84, 1, 86, 2, 85, 23], ⟨237, true, (102121/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (102121/1000000)⟩, ⟨357, true, (1623/15625)⟩, ⟨789, true, (30221/250000)⟩, ⟨179, true, (58011/500000)⟩, ⟨137, true, (121439/1000000)⟩, ⟨236, true, (1872/15625)⟩, ⟨37, true, (31251/200000)⟩, ⟨259, true, (60663/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 11, 54, 106, 93, 1, 30], ⟨78, true, (69187/500000)⟩⟩, ⟨.polynomial 25, [23, 69, 100, 74, 102, 71, 47], ⟨456, true, (19101/100000)⟩⟩, ⟨.polynomial 26, [101, 6, 93, 72, 100, 70, 48], ⟨567, true, (33457/250000)⟩⟩, ⟨.polynomial 27, [94, 69, 92, 71, 93, 7, 49], ⟨679, true, (48227/500000)⟩⟩, ⟨.polynomial 28, [101, 68, 20, 10, 13, 69, 42], ⟨357, true, (104807/1000000)⟩⟩, ⟨.polynomial 29, [107, 69, 99, 76, 105, 71, 50], ⟨147, true, (148289/1000000)⟩⟩, ⟨.polynomial 30, [104, 25, 5, 21, 103, 70, 51], ⟨578, true, (135171/1000000)⟩⟩, ⟨.polynomial 31, [101, 26, 61, 110, 100, 71, 36], ⟨78, true, (44019/250000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (44019/250000)⟩, ⟨578, true, (135171/1000000)⟩, ⟨147, true, (148289/1000000)⟩, ⟨357, true, (104807/1000000)⟩, ⟨679, true, (48227/500000)⟩, ⟨567, true, (33457/250000)⟩, ⟨456, true, (19101/100000)⟩, ⟨78, true, (69187/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [2, 27, 62, 79, 68, 72, 37], ⟨478, true, (12061/125000)⟩⟩, ⟨.polynomial 33, [113, 64, 28, 104, 97, 77, 54], ⟨168, true, (12593/125000)⟩⟩, ⟨.polynomial 34, [116, 64, 21, 104, 114, 27, 50], ⟨137, true, (31731/250000)⟩⟩, ⟨.polynomial 35, [122, 65, 93, 104, 111, 88, 38], ⟨27, true, (26013/250000)⟩⟩, ⟨.polynomial 36, [76, 105, 101, 30, 115, 66, 36], ⟨37, true, (1769/10000)⟩⟩, ⟨.polynomial 37, [111, 66, 6, 105, 5, 71, 53], ⟨179, true, (12187/100000)⟩⟩, ⟨.polynomial 38, [120, 66, 25, 105, 118, 11, 54], ⟨367, true, (99947/1000000)⟩⟩, ⟨.polynomial 39, [102, 17, 91, 80, 100, 69, 44], ⟨278, true, (124087/1000000)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (124087/1000000)⟩, ⟨367, true, (99947/1000000)⟩, ⟨179, true, (12187/100000)⟩, ⟨37, true, (1769/10000)⟩, ⟨27, true, (26013/250000)⟩, ⟨137, true, (31731/250000)⟩, ⟨168, true, (12593/125000)⟩, ⟨478, true, (12061/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨278, true, (124087/1000000)⟩, ⟨367, true, (99947/1000000)⟩, ⟨179, true, (12187/100000)⟩, ⟨37, true, (1769/10000)⟩, ⟨27, true, (26013/250000)⟩, ⟨137, true, (31731/250000)⟩, ⟨168, true, (12593/125000)⟩, ⟨478, true, (12061/125000)⟩, ⟨78, true, (44019/250000)⟩, ⟨147, true, (148289/1000000)⟩, ⟨357, true, (104807/1000000)⟩, ⟨679, true, (48227/500000)⟩, ⟨567, true, (33457/250000)⟩, ⟨456, true, (19101/100000)⟩, ⟨237, true, (102121/1000000)⟩, ⟨789, true, (30221/250000)⟩, ⟨236, true, (1872/15625)⟩, ⟨259, true, (60663/500000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨358, true, (9911/100000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨589, true, (108679/1000000)⟩, ⟨138, true, (113163/1000000)⟩, ⟨36, true, (151867/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (103211954151/125000000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨258, false, (16543238529/20000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨123, false, (32755444931/50000000000)⟩, ⟨235, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨17, false, (104254968057/200000000000)⟩, ⟨58, false, (87623/100000)⟩, ⟨57, false, (106101417421/200000000000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨29, false, (1168033694353/2200000000000)⟩, ⟨24, false, (1670242589/2500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 21, 23, 25, 27, 29, 31, 32, 34, 37, 40, 41, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 70, 72, 74, 75, 77, 78, 80, 84, 86, 87, 88, 89, 90, 91, 94, 95, 96, 98, 99, 102, 106, 107, 108, 110, 111, 113, 115, 116, 117, 119, 120, 124, 125, 126, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [24, 73, 56], ⟨13, true, (337867/1000000)⟩⟩, ⟨.polynomial 41, [78, 76, 14], ⟨45, true, (37701/100000)⟩⟩, ⟨.polynomial 42, [79, 75, 22], ⟨14, true, (358077/1000000)⟩⟩, ⟨.polynomial 43, [78, 73, 15], ⟨57, true, (79957/250000)⟩⟩, ⟨.polynomial 44, [74, 73, 15], ⟨79, true, (141227/500000)⟩⟩, ⟨.polynomial 45, [19, 70, 15], ⟨235, true, (37491/125000)⟩⟩, ⟨.polynomial 46, [22, 70, 62], ⟨123, true, (19113/62500)⟩⟩, ⟨.polynomial 47, [17, 8, 19], ⟨356, true, (169291/500000)⟩⟩]
def state5 : List Endpoint := [⟨356, true, (169291/500000)⟩, ⟨123, true, (19113/62500)⟩, ⟨235, true, (37491/125000)⟩, ⟨79, true, (141227/500000)⟩, ⟨57, true, (79957/250000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨45, true, (37701/100000)⟩, ⟨13, true, (337867/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [13, 63, 10], ⟨139, true, (170897/500000)⟩⟩, ⟨.polynomial 49, [10, 64, 20], ⟨369, true, (289401/1000000)⟩⟩, ⟨.polynomial 50, [19, 17, 59], ⟨148, true, (337777/1000000)⟩⟩, ⟨.polynomial 51, [59, 22, 26], ⟨689, true, (155169/500000)⟩⟩, ⟨.polynomial 52, [84, 51], ⟨15, true, (33579/250000)⟩⟩, ⟨.polynomial 53, [76, 42], ⟨279, true, (4999/40000)⟩⟩, ⟨.polynomial 54, [3, 39], ⟨489, true, (2199/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [62, 81, 91, 19, 94, 83, 74], ⟨378, true, (47213/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (47213/500000)⟩, ⟨489, true, (2199/20000)⟩, ⟨279, true, (4999/40000)⟩, ⟨15, true, (33579/250000)⟩, ⟨689, true, (155169/500000)⟩, ⟨148, true, (337777/1000000)⟩, ⟨369, true, (289401/1000000)⟩, ⟨139, true, (170897/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [63, 82, 92, 20, 34, 33, 69], ⟨579, true, (99431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 79, 86, 98, 13, 82, 0], ⟨567, true, (133859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 10, 93, 42, 89, 9, 69], ⟨169, true, (59711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [63, 29, 15, 22, 6, 76], ⟨157, true, (107063/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 30, 16, 23, 91, 11, 71], ⟨179, true, (91933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 77, 94, 45, 29, 5, 70], ⟨678, true, (26249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [64, 12, 91, 46, 20, 83, 75], ⟨456, true, (194489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 78, 18, 26, 97, 42, 45], ⟨578, true, (33421/200000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (33421/200000)⟩, ⟨456, true, (194489/1000000)⟩, ⟨678, true, (26249/250000)⟩, ⟨179, true, (91933/500000)⟩, ⟨157, true, (107063/500000)⟩, ⟨169, true, (59711/500000)⟩, ⟨567, true, (133859/1000000)⟩, ⟨579, true, (99431/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [65, 1, 99, 101, 60, 9, 46], ⟨689, false, (151009/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [64, 7, 95, 100, 99, 33], ⟨68, true, (152527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 2, 34, 22, 109, 20, 94], ⟨237, true, (134581/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [64, 77, 97, 100, 110, 20, 0], ⟨236, true, (27677/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 84, 92, 0, 45, 49, 79], ⟨569, true, (51041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 49, 93, 96, 97, 88, 52], ⟨368, true, (24863/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 39, 93, 96, 98, 89, 53], ⟨378, true, (1903/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [61, 7, 31, 96, 93, 2, 19], ⟨679, true, (59399/500000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (59399/500000)⟩, ⟨378, true, (1903/20000)⟩, ⟨368, true, (24863/250000)⟩, ⟨569, true, (51041/500000)⟩, ⟨236, true, (27677/200000)⟩, ⟨237, true, (134581/1000000)⟩, ⟨68, true, (152527/1000000)⟩, ⟨689, false, (151009/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (59399/500000)⟩, ⟨378, true, (1903/20000)⟩, ⟨368, true, (24863/250000)⟩, ⟨569, true, (51041/500000)⟩, ⟨236, true, (27677/200000)⟩, ⟨68, true, (152527/1000000)⟩, ⟨689, false, (151009/250000)⟩, ⟨578, true, (33421/200000)⟩, ⟨456, true, (194489/1000000)⟩, ⟨678, true, (26249/250000)⟩, ⟨179, true, (91933/500000)⟩, ⟨157, true, (107063/500000)⟩, ⟨169, true, (59711/500000)⟩, ⟨567, true, (133859/1000000)⟩, ⟨489, true, (2199/20000)⟩, ⟨279, true, (4999/40000)⟩, ⟨15, true, (33579/250000)⟩, ⟨148, true, (337777/1000000)⟩, ⟨356, true, (169291/500000)⟩, ⟨123, true, (19113/62500)⟩, ⟨235, true, (37491/125000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨13, true, (337867/1000000)⟩, ⟨137, true, (31731/250000)⟩, ⟨168, true, (12593/125000)⟩, ⟨789, true, (30221/250000)⟩, ⟨59, true, (110879/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨359, true, (128651/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (103211954151/125000000000)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨235, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨57, false, (106101417421/200000000000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 24, 25, 26, 29, 31, 37, 38, 47, 50, 52, 53, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,8, true⟩, [32, 10, 53, 23, 57, 17, 14], ⟨478, true, (129109/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [31, 48, 8, 12, 21, 20, 65], ⟨237, true, (51/320)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 49, 9, 13, 20, 56, 4], ⟨367, true, (122333/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [32, 28, 13, 50, 25, 77, 76], ⟨37, true, (27997/125000)⟩⟩, ⟨.polynomial 55, [70, 1], ⟨35, true, (722183/1000000)⟩⟩, ⟨.polynomial 56, [71, 2], ⟨39, true, (722183/1000000)⟩⟩, ⟨.polynomial 57, [72, 15], ⟨58, true, (352423/500000)⟩⟩, ⟨.polynomial 58, [73, 16], ⟨89, true, (352423/500000)⟩⟩]
def state9 : List Endpoint := [⟨89, true, (352423/500000)⟩, ⟨58, true, (352423/500000)⟩, ⟨39, true, (722183/1000000)⟩, ⟨35, true, (722183/1000000)⟩, ⟨37, true, (27997/125000)⟩, ⟨367, true, (122333/1000000)⟩, ⟨237, true, (51/320)⟩, ⟨478, true, (129109/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [51, 4, 61], ⟨79, false, (260787/500000)⟩⟩, ⟨.polynomial 1, [81, 79, 17], ⟨45, true, (380489/1000000)⟩⟩, ⟨.polynomial 59, [80, 76, 23], ⟨57, true, (319859/1000000)⟩⟩, ⟨.polynomial 60, [80, 16, 35], ⟨18, true, (346271/1000000)⟩⟩, ⟨.polynomial 61, [78, 77, 12], ⟨79, true, (152399/500000)⟩⟩, ⟨.polynomial 62, [17, 74, 67], ⟨123, true, (64877/200000)⟩⟩, ⟨.polynomial 63, [12, 29, 67], ⟨239, true, (7547/20000)⟩⟩, ⟨.polynomial 64, [38, 68, 25], ⟨139, true, (40379/100000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (40379/100000)⟩, ⟨239, true, (7547/20000)⟩, ⟨123, true, (64877/200000)⟩, ⟨79, true, (152399/500000)⟩, ⟨18, true, (346271/1000000)⟩, ⟨57, true, (319859/1000000)⟩, ⟨45, true, (380489/1000000)⟩, ⟨79, false, (260787/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 65, [66, 15, 25], ⟨468, true, (65421/200000)⟩⟩, ⟨.polynomial 66, [12, 83, 13, 87, 57], ⟨36, true, (33173/200000)⟩⟩, ⟨.polynomial 67, [0, 44, 12, 88, 63], ⟨69, true, (48849/500000)⟩⟩, ⟨.polynomial 68, [15, 0, 13, 85, 10], ⟨36, true, (170723/1000000)⟩⟩, ⟨.polynomial 4, [94, 76, 14, 77, 66], ⟨389, true, (114313/1000000)⟩⟩, ⟨.polynomial 5, [7, 78, 85, 79, 58], ⟨138, true, (59803/500000)⟩⟩, ⟨.polynomial 7, [15, 73, 48, 74, 64], ⟨589, true, (56323/500000)⟩⟩, ⟨.polynomial 12, [97, 75, 16, 80, 64], ⟨358, true, (100459/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (100459/1000000)⟩, ⟨589, true, (56323/500000)⟩, ⟨138, true, (59803/500000)⟩, ⟨389, true, (114313/1000000)⟩, ⟨36, true, (170723/1000000)⟩, ⟨69, true, (48849/500000)⟩, ⟨36, true, (33173/200000)⟩, ⟨468, true, (65421/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [18, 73, 91, 52, 56], ⟨59, true, (114677/1000000)⟩⟩, ⟨.polynomial 69, [81, 74, 9, 76, 56], ⟨359, true, (32293/250000)⟩⟩, ⟨.polynomial 19, [73, 21, 27, 42, 4, 15, 65], ⟨137, true, (8431/62500)⟩⟩, ⟨.polynomial 21, [28, 2, 6, 16, 80, 20, 72], ⟨789, true, (12907/100000)⟩⟩, ⟨.polynomial 25, [18, 82, 98, 86, 100, 83, 72], ⟨456, true, (102277/500000)⟩⟩, ⟨.polynomial 26, [99, 2, 95, 84, 18, 83, 73], ⟨567, true, (141539/1000000)⟩⟩, ⟨.polynomial 27, [96, 14, 17, 84, 11, 3, 74], ⟨679, true, (12071/100000)⟩⟩, ⟨.polynomial 28, [24, 84, 8, 27, 6, 32, 69], ⟨357, true, (14507/125000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (14507/125000)⟩, ⟨679, true, (12071/100000)⟩, ⟨567, true, (141539/1000000)⟩, ⟨456, true, (102277/500000)⟩, ⟨789, true, (12907/100000)⟩, ⟨137, true, (8431/62500)⟩, ⟨359, true, (32293/250000)⟩, ⟨59, true, (114677/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [53, 85, 100, 88, 103, 16, 75], ⟨147, true, (170899/1000000)⟩⟩, ⟨.polynomial 31, [101, 12, 80, 27, 21, 86, 65], ⟨78, true, (190231/1000000)⟩⟩, ⟨.polynomial 33, [108, 46, 13, 103, 26, 88, 77], ⟨168, true, (105553/1000000)⟩⟩, ⟨.polynomial 70, [113, 4, 20, 101, 110, 32, 78], ⟨267, true, (4797/50000)⟩⟩, ⟨.polynomial 40, [16, 105, 90], ⟨13, true, (356723/1000000)⟩⟩, ⟨.polynomial 41, [109, 107, 8], ⟨45, true, (195277/500000)⟩⟩, ⟨.polynomial 43, [108, 104, 8], ⟨57, true, (327539/1000000)⟩⟩, ⟨.polynomial 71, [78, 5, 46], ⟨57, false, (259447/500000)⟩⟩]
def state13 : List Endpoint := [⟨57, false, (259447/500000)⟩, ⟨57, true, (327539/1000000)⟩, ⟨45, true, (195277/500000)⟩, ⟨13, true, (356723/1000000)⟩, ⟨267, true, (4797/50000)⟩, ⟨168, true, (105553/1000000)⟩, ⟨78, true, (190231/1000000)⟩, ⟨147, true, (170899/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨57, false, (259447/500000)⟩, ⟨57, true, (327539/1000000)⟩, ⟨45, true, (195277/500000)⟩, ⟨13, true, (356723/1000000)⟩, ⟨267, true, (4797/50000)⟩, ⟨168, true, (105553/1000000)⟩, ⟨78, true, (190231/1000000)⟩, ⟨147, true, (170899/1000000)⟩, ⟨357, true, (14507/125000)⟩, ⟨679, true, (12071/100000)⟩, ⟨567, true, (141539/1000000)⟩, ⟨789, true, (12907/100000)⟩, ⟨137, true, (8431/62500)⟩, ⟨359, true, (32293/250000)⟩, ⟨59, true, (114677/1000000)⟩, ⟨358, true, (100459/1000000)⟩, ⟨589, true, (56323/500000)⟩, ⟨138, true, (59803/500000)⟩, ⟨389, true, (114313/1000000)⟩, ⟨36, true, (170723/1000000)⟩, ⟨69, true, (48849/500000)⟩, ⟨468, true, (65421/200000)⟩, ⟨239, true, (7547/20000)⟩, ⟨123, true, (64877/200000)⟩, ⟨79, false, (260787/500000)⟩, ⟨58, true, (352423/500000)⟩, ⟨39, true, (722183/1000000)⟩, ⟨37, true, (27997/125000)⟩, ⟨367, true, (122333/1000000)⟩, ⟨237, true, (51/320)⟩, ⟨478, true, (129109/1000000)⟩, ⟨378, true, (1903/20000)⟩, ⟨569, true, (51041/500000)⟩, ⟨689, false, (151009/250000)⟩, ⟨179, true, (91933/500000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨235, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨345, true, (62153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 31, 33, 34, 36, 37, 38, 39, 41, 43, 46, 50, 61, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [71, 20, 9], ⟨79, true, (19463/62500)⟩⟩, ⟨.polynomial 72, [70, 5, 57], ⟨246, true, (14097/50000)⟩⟩, ⟨.polynomial 73, [69, 6, 56], ⟨127, true, (14097/50000)⟩⟩, ⟨.polynomial 47, [11, 31, 13], ⟨356, true, (47491/125000)⟩⟩, ⟨.polynomial 48, [16, 63, 38], ⟨139, true, (205881/500000)⟩⟩, ⟨.polynomial 49, [33, 64, 14], ⟨369, true, (336043/1000000)⟩⟩, ⟨.polynomial 50, [13, 36, 59], ⟨148, true, (24563/62500)⟩⟩, ⟨.polynomial 52, [80, 7], ⟨15, true, (137483/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (137483/1000000)⟩, ⟨148, true, (24563/62500)⟩, ⟨369, true, (336043/1000000)⟩, ⟨139, true, (205881/500000)⟩, ⟨356, true, (47491/125000)⟩, ⟨127, true, (14097/50000)⟩, ⟨246, true, (14097/50000)⟩, ⟨79, true, (19463/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 53, [5, 48], ⟨279, true, (31573/250000)⟩⟩, ⟨.polynomial 74, [30, 42], ⟨489, true, (33491/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [61, 6, 85, 29, 36, 24], ⟨69, true, (49527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 7, 86, 30, 83, 6, 66], ⟨169, true, (31713/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 20, 13, 39, 84, 7, 67], ⟨179, true, (212227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 73, 87, 32, 19, 44, 66], ⟨678, true, (26777/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [63, 8, 3, 33, 16, 79, 71], ⟨456, true, (10797/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [64, 74, 14, 42, 66, 29], ⟨57, false, (514047/1000000)⟩⟩]
def state15 : List Endpoint := [⟨57, false, (514047/1000000)⟩, ⟨456, true, (10797/50000)⟩, ⟨678, true, (26777/250000)⟩, ⟨179, true, (212227/1000000)⟩, ⟨169, true, (31713/250000)⟩, ⟨69, true, (49527/500000)⟩, ⟨489, true, (33491/250000)⟩, ⟨279, true, (31573/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 75, 15, 43, 41, 31, 32], ⟨578, true, (21343/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [65, 2, 92, 94, 62, 7, 33], ⟨689, false, (150043/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [2, 28, 89, 93, 43, 24], ⟨68, true, (80967/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [65, 2, 25, 20, 64, 35], ⟨789, false, (66801/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [44, 29, 9, 91, 101, 49, 42], ⟨236, true, (78153/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [64, 29, 89, 50, 87, 15, 53], ⟨679, true, (7813/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 58, 89, 20, 92, 85, 39], ⟨368, true, (101603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 30, 20, 92, 93, 86, 40], ⟨378, true, (47919/500000)⟩⟩]
def state16 : List Endpoint := [⟨378, true, (47919/500000)⟩, ⟨368, true, (101603/1000000)⟩, ⟨679, true, (7813/62500)⟩, ⟨236, true, (78153/500000)⟩, ⟨789, false, (66801/200000)⟩, ⟨68, true, (80967/500000)⟩, ⟨689, false, (150043/250000)⟩, ⟨578, true, (21343/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨378, true, (47919/500000)⟩, ⟨368, true, (101603/1000000)⟩, ⟨679, true, (7813/62500)⟩, ⟨236, true, (78153/500000)⟩, ⟨789, false, (66801/200000)⟩, ⟨68, true, (80967/500000)⟩, ⟨689, false, (150043/250000)⟩, ⟨57, false, (514047/1000000)⟩, ⟨678, true, (26777/250000)⟩, ⟨179, true, (212227/1000000)⟩, ⟨169, true, (31713/250000)⟩, ⟨69, true, (49527/500000)⟩, ⟨489, true, (33491/250000)⟩, ⟨279, true, (31573/250000)⟩, ⟨15, true, (137483/1000000)⟩, ⟨148, true, (24563/62500)⟩, ⟨369, true, (336043/1000000)⟩, ⟨57, true, (327539/1000000)⟩, ⟨13, true, (356723/1000000)⟩, ⟨168, true, (105553/1000000)⟩, ⟨789, true, (12907/100000)⟩, ⟨137, true, (8431/62500)⟩, ⟨359, true, (32293/250000)⟩, ⟨59, true, (114677/1000000)⟩, ⟨389, true, (114313/1000000)⟩, ⟨239, true, (7547/20000)⟩, ⟨123, true, (64877/200000)⟩, ⟨39, true, (722183/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨45, false, (673456777929/1000000000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (20650172799/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 27, 29, 35, 36, 37, 38, 42, 46, 47, 50, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,8, true⟩, [32, 9, 51, 21, 55, 15, 12], ⟨478, true, (35361/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [31, 21, 10, 46, 19, 69, 28], ⟨37, true, (117043/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [32, 22, 11, 47, 28, 63, 27], ⟨237, true, (174607/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [33, 23, 12, 48, 55, 4, 19], ⟨367, true, (32101/250000)⟩⟩, ⟨.polynomial 55, [66, 0], ⟨35, true, (364127/500000)⟩⟩, ⟨.polynomial 56, [67, 1], ⟨39, true, (364127/500000)⟩⟩, ⟨.polynomial 57, [68, 14], ⟨58, true, (353479/500000)⟩⟩, ⟨.polynomial 58, [69, 15], ⟨89, true, (353479/500000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (353479/500000)⟩, ⟨58, true, (353479/500000)⟩, ⟨39, true, (364127/500000)⟩, ⟨35, true, (364127/500000)⟩, ⟨367, true, (32101/250000)⟩, ⟨237, true, (174607/1000000)⟩, ⟨37, true, (117043/500000)⟩, ⟨478, true, (35361/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 75, [77, 19, 65], ⟨29, true, (142527/500000)⟩⟩, ⟨.polynomial 0, [50, 7, 60], ⟨79, false, (63933/125000)⟩⟩, ⟨.polynomial 60, [75, 15, 29], ⟨18, true, (360487/1000000)⟩⟩, ⟨.polynomial 61, [73, 22, 13], ⟨79, true, (158531/500000)⟩⟩, ⟨.polynomial 62, [15, 70, 64], ⟨123, true, (171153/500000)⟩⟩, ⟨.polynomial 63, [10, 26, 64], ⟨239, true, (393899/1000000)⟩⟩, ⟨.polynomial 64, [35, 65, 23], ⟨139, true, (440123/1000000)⟩⟩, ⟨.polynomial 65, [63, 14, 23], ⟨468, true, (21347/62500)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (21347/62500)⟩, ⟨139, true, (440123/1000000)⟩, ⟨239, true, (393899/1000000)⟩, ⟨123, true, (171153/500000)⟩, ⟨79, true, (158531/500000)⟩, ⟨18, true, (360487/1000000)⟩, ⟨79, false, (63933/125000)⟩, ⟨29, true, (142527/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 66, [11, 78, 14, 82, 23], ⟨36, true, (174103/1000000)⟩⟩, ⟨.polynomial 67, [0, 40, 11, 83, 60], ⟨69, true, (100141/1000000)⟩⟩, ⟨.polynomial 68, [16, 0, 12, 80, 8], ⟨36, true, (178251/1000000)⟩⟩, ⟨.polynomial 76, [90, 43, 13, 80, 54], ⟨38, true, (20857/200000)⟩⟩, ⟨.polynomial 4, [0, 74, 14, 75, 64], ⟨389, true, (115327/1000000)⟩⟩, ⟨.polynomial 5, [8, 76, 82, 77, 57], ⟨138, true, (2443/20000)⟩⟩, ⟨.polynomial 7, [15, 71, 45, 72, 62], ⟨589, true, (56731/500000)⟩⟩, ⟨.polynomial 12, [3, 73, 16, 78, 62], ⟨358, true, (2017/20000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (2017/20000)⟩, ⟨589, true, (56731/500000)⟩, ⟨138, true, (2443/20000)⟩, ⟨389, true, (115327/1000000)⟩, ⟨38, true, (20857/200000)⟩, ⟨36, true, (178251/1000000)⟩, ⟨69, true, (100141/1000000)⟩, ⟨36, true, (174103/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [18, 71, 87, 46, 56], ⟨59, true, (57783/500000)⟩⟩, ⟨.polynomial 69, [79, 72, 10, 74, 56], ⟨359, true, (27249/200000)⟩⟩, ⟨.polynomial 19, [71, 21, 26, 40, 4, 43, 64], ⟨137, true, (137991/1000000)⟩⟩, ⟨.polynomial 21, [27, 2, 6, 44, 78, 20, 70], ⟨789, true, (130863/1000000)⟩⟩, ⟨.polynomial 26, [94, 1, 90, 81, 45, 80, 70], ⟨567, true, (143069/1000000)⟩⟩, ⟨.polynomial 27, [91, 14, 17, 81, 11, 2, 71], ⟨679, true, (25717/200000)⟩⟩, ⟨.polynomial 28, [23, 81, 7, 28, 5, 30, 67], ⟨357, true, (23597/200000)⟩⟩, ⟨.polynomial 29, [59, 82, 95, 85, 98, 16, 72], ⟨147, true, (174929/1000000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (174929/1000000)⟩, ⟨357, true, (23597/200000)⟩, ⟨679, true, (25717/200000)⟩, ⟨567, true, (143069/1000000)⟩, ⟨789, true, (130863/1000000)⟩, ⟨137, true, (137991/1000000)⟩, ⟨359, true, (27249/200000)⟩, ⟨59, true, (57783/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [96, 11, 77, 26, 21, 83, 64], ⟨78, true, (1547/8000)⟩⟩, ⟨.polynomial 33, [13, 43, 12, 98, 25, 85, 74], ⟨168, true, (106971/1000000)⟩⟩, ⟨.polynomial 77, [14, 43, 13, 98, 28, 79, 71], ⟨137, true, (139273/1000000)⟩⟩, ⟨.polynomial 70, [106, 5, 21, 97, 26, 31, 76], ⟨267, true, (20319/200000)⟩⟩, ⟨.polynomial 40, [17, 101, 88], ⟨13, true, (364251/1000000)⟩⟩, ⟨.polynomial 43, [103, 99, 8], ⟨57, true, (329069/1000000)⟩⟩, ⟨.polynomial 44, [100, 20, 8], ⟨79, true, (160863/500000)⟩⟩, ⟨.polynomial 72, [99, 3, 87], ⟨246, true, (57519/200000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (57519/200000)⟩, ⟨79, true, (160863/500000)⟩, ⟨57, true, (329069/1000000)⟩, ⟨13, true, (364251/1000000)⟩, ⟨267, true, (20319/200000)⟩, ⟨137, true, (139273/1000000)⟩, ⟨168, true, (106971/1000000)⟩, ⟨78, true, (1547/8000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨246, true, (57519/200000)⟩, ⟨79, true, (160863/500000)⟩, ⟨57, true, (329069/1000000)⟩, ⟨13, true, (364251/1000000)⟩, ⟨267, true, (20319/200000)⟩, ⟨137, true, (139273/1000000)⟩, ⟨168, true, (106971/1000000)⟩, ⟨78, true, (1547/8000)⟩, ⟨147, true, (174929/1000000)⟩, ⟨357, true, (23597/200000)⟩, ⟨679, true, (25717/200000)⟩, ⟨567, true, (143069/1000000)⟩, ⟨789, true, (130863/1000000)⟩, ⟨359, true, (27249/200000)⟩, ⟨59, true, (57783/500000)⟩, ⟨358, true, (2017/20000)⟩, ⟨589, true, (56731/500000)⟩, ⟨138, true, (2443/20000)⟩, ⟨389, true, (115327/1000000)⟩, ⟨38, true, (20857/200000)⟩, ⟨36, true, (178251/1000000)⟩, ⟨468, true, (21347/62500)⟩, ⟨239, true, (393899/1000000)⟩, ⟨123, true, (171153/500000)⟩, ⟨79, false, (63933/125000)⟩, ⟨58, true, (353479/500000)⟩, ⟨39, true, (364127/500000)⟩, ⟨367, true, (32101/250000)⟩, ⟨237, true, (174607/1000000)⟩, ⟨37, true, (117043/500000)⟩, ⟨378, true, (47919/500000)⟩, ⟨789, false, (66801/200000)⟩, ⟨689, false, (150043/250000)⟩, ⟨179, true, (212227/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 30, 33, 34, 36, 37, 38, 40, 44, 46, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 73, [63, 4, 51], ⟨127, true, (57519/200000)⟩⟩, ⟨.polynomial 47, [10, 28, 12], ⟨356, true, (194729/500000)⟩⟩, ⟨.polynomial 48, [7, 58, 35], ⟨139, true, (889/2000)⟩⟩, ⟨.polynomial 49, [30, 59, 13], ⟨369, true, (349989/1000000)⟩⟩, ⟨.polynomial 53, [3, 43], ⟨279, true, (5153/40000)⟩⟩, ⟨.polynomial 74, [26, 37], ⟨489, true, (14117/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [54, 4, 77, 26, 32, 20], ⟨69, true, (20173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [55, 5, 78, 27, 53, 20], ⟨369, false, (551071/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, false, (551071/1000000)⟩, ⟨69, true, (20173/200000)⟩, ⟨489, true, (14117/100000)⟩, ⟨279, true, (5153/40000)⟩, ⟨369, true, (349989/1000000)⟩, ⟨139, true, (889/2000)⟩, ⟨356, true, (194729/500000)⟩, ⟨127, true, (57519/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 6, 79, 28, 76, 5, 60], ⟨169, true, (130329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 18, 11, 38, 77, 6, 61], ⟨179, true, (112543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 67, 80, 30, 17, 40, 60], ⟨678, true, (26913/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [57, 67, 12, 40, 59, 25], ⟨57, false, (501859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [58, 68, 13, 41, 37, 27, 28], ⟨578, true, (171591/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [1, 24, 80, 84, 38, 20], ⟨68, true, (166841/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [2, 25, 81, 85, 57, 30, 45], ⟨689, false, (592349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [59, 2, 22, 17, 58, 31], ⟨789, false, (328747/1000000)⟩⟩]
def state23 : List Endpoint := [⟨789, false, (328747/1000000)⟩, ⟨689, false, (592349/1000000)⟩, ⟨68, true, (166841/1000000)⟩, ⟨578, true, (171591/1000000)⟩, ⟨57, false, (501859/1000000)⟩, ⟨678, true, (26913/250000)⟩, ⟨179, true, (112543/500000)⟩, ⟨169, true, (130329/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [40, 26, 9, 83, 91, 44, 38], ⟨236, true, (81903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 52, 80, 17, 83, 77, 34], ⟨368, true, (20523/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 26, 17, 83, 84, 78, 35], ⟨378, true, (96109/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 29, 75, 46, 79, 40, 13], ⟨478, true, (14617/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [56, 32, 10, 70, 23, 39, 46], ⟨37, true, (237689/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [57, 33, 11, 71, 44, 87, 43], ⟨237, true, (90419/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [58, 34, 12, 72, 79, 4, 18], ⟨367, true, (65387/500000)⟩⟩, ⟨.polynomial 55, [90, 0], ⟨35, true, (11416/15625)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (11416/15625)⟩, ⟨367, true, (65387/500000)⟩, ⟨237, true, (90419/500000)⟩, ⟨37, true, (237689/1000000)⟩, ⟨478, true, (14617/100000)⟩, ⟨378, true, (96109/1000000)⟩, ⟨368, true, (20523/200000)⟩, ⟨236, true, (81903/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨35, true, (11416/15625)⟩, ⟨367, true, (65387/500000)⟩, ⟨237, true, (90419/500000)⟩, ⟨37, true, (237689/1000000)⟩, ⟨478, true, (14617/100000)⟩, ⟨378, true, (96109/1000000)⟩, ⟨236, true, (81903/500000)⟩, ⟨789, false, (328747/1000000)⟩, ⟨689, false, (592349/1000000)⟩, ⟨68, true, (166841/1000000)⟩, ⟨57, false, (501859/1000000)⟩, ⟨678, true, (26913/250000)⟩, ⟨179, true, (112543/500000)⟩, ⟨169, true, (130329/1000000)⟩, ⟨69, true, (20173/200000)⟩, ⟨489, true, (14117/100000)⟩, ⟨279, true, (5153/40000)⟩, ⟨57, true, (329069/1000000)⟩, ⟨137, true, (139273/1000000)⟩, ⟨168, true, (106971/1000000)⟩, ⟨679, true, (25717/200000)⟩, ⟨789, true, (130863/1000000)⟩, ⟨359, true, (27249/200000)⟩, ⟨59, true, (57783/500000)⟩, ⟨389, true, (115327/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 26, 29, 30, 34, 36, 37, 38, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [58, 1], ⟨39, true, (11416/15625)⟩⟩, ⟨.polynomial 57, [59, 12], ⟨58, true, (353751/500000)⟩⟩, ⟨.polynomial 58, [60, 13], ⟨89, true, (353751/500000)⟩⟩, ⟨.polynomial 75, [67, 17, 56], ⟨29, true, (57373/200000)⟩⟩, ⟨.polynomial 0, [41, 7, 51], ⟨79, false, (507861/1000000)⟩⟩, ⟨.polynomial 60, [66, 14, 24], ⟨18, true, (91703/250000)⟩⟩, ⟨.polynomial 61, [64, 20, 26], ⟨79, true, (6449/20000)⟩⟩, ⟨.polynomial 62, [13, 61, 55], ⟨123, true, (174903/500000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (174903/500000)⟩, ⟨79, true, (6449/20000)⟩, ⟨18, true, (91703/250000)⟩, ⟨79, false, (507861/1000000)⟩, ⟨29, true, (57373/200000)⟩, ⟨89, true, (353751/500000)⟩, ⟨58, true, (353751/500000)⟩, ⟨39, true, (11416/15625)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [10, 24, 55], ⟨239, true, (402663/1000000)⟩⟩, ⟨.polynomial 64, [27, 56, 21], ⟨139, true, (457359/1000000)⟩⟩, ⟨.polynomial 65, [54, 14, 21], ⟨468, true, (173411/500000)⟩⟩, ⟨.polynomial 78, [52, 23, 32], ⟨189, true, (448949/1000000)⟩⟩, ⟨.polynomial 66, [12, 70, 15, 74, 22], ⟨36, true, (179439/1000000)⟩⟩, ⟨.polynomial 67, [0, 36, 12, 75, 52], ⟨69, true, (50637/500000)⟩⟩, ⟨.polynomial 68, [17, 0, 13, 72, 9], ⟨36, true, (18119/100000)⟩⟩, ⟨.polynomial 76, [81, 39, 14, 72, 47], ⟨38, true, (1636/15625)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (1636/15625)⟩, ⟨36, true, (18119/100000)⟩, ⟨69, true, (50637/500000)⟩, ⟨36, true, (179439/1000000)⟩, ⟨189, true, (448949/1000000)⟩, ⟨468, true, (173411/500000)⟩, ⟨139, true, (457359/1000000)⟩, ⟨239, true, (402663/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [0, 66, 15, 67, 56], ⟨389, true, (115727/1000000)⟩⟩, ⟨.polynomial 79, [17, 64, 20, 39, 54], ⟨357, true, (119649/1000000)⟩⟩, ⟨.polynomial 5, [10, 69, 75, 70, 51], ⟨138, true, (24643/200000)⟩⟩, ⟨.polynomial 12, [3, 65, 17, 70, 55], ⟨358, true, (10097/100000)⟩⟩, ⟨.polynomial 14, [19, 63, 79, 42, 49], ⟨59, true, (58419/500000)⟩⟩, ⟨.polynomial 69, [71, 64, 11, 66, 49], ⟨359, true, (139601/1000000)⟩⟩, ⟨.polynomial 80, [67, 10, 37, 65, 50], ⟨589, true, (114889/1000000)⟩⟩, ⟨.polynomial 21, [28, 2, 6, 40, 70, 21, 62], ⟨789, true, (16431/125000)⟩⟩]
def state27 : List Endpoint := [⟨789, true, (16431/125000)⟩, ⟨589, true, (114889/1000000)⟩, ⟨359, true, (139601/1000000)⟩, ⟨59, true, (58419/500000)⟩, ⟨358, true, (10097/100000)⟩, ⟨138, true, (24643/200000)⟩, ⟨357, true, (119649/1000000)⟩, ⟨389, true, (115727/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [86, 42, 82, 73, 41, 72, 62], ⟨567, true, (35867/250000)⟩⟩, ⟨.polynomial 27, [83, 15, 18, 73, 11, 43, 63], ⟨679, true, (66117/500000)⟩⟩, ⟨.polynomial 29, [51, 73, 86, 76, 89, 16, 63], ⟨147, true, (4421/25000)⟩⟩, ⟨.polynomial 31, [87, 10, 68, 26, 21, 74, 56], ⟨78, true, (194709/1000000)⟩⟩, ⟨.polynomial 33, [12, 41, 11, 89, 25, 76, 65], ⟨168, true, (53787/500000)⟩⟩, ⟨.polynomial 77, [13, 41, 12, 89, 28, 70, 63], ⟨137, true, (14129/100000)⟩⟩, ⟨.polynomial 70, [96, 4, 21, 88, 26, 31, 67], ⟨267, true, (5203/50000)⟩⟩, ⟨.polynomial 40, [16, 92, 79], ⟨13, true, (36719/100000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (36719/100000)⟩, ⟨267, true, (5203/50000)⟩, ⟨137, true, (14129/100000)⟩, ⟨168, true, (53787/500000)⟩, ⟨78, true, (194709/1000000)⟩, ⟨147, true, (4421/25000)⟩, ⟨679, true, (66117/500000)⟩, ⟨567, true, (35867/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [94, 90, 7], ⟨57, true, (82367/250000)⟩⟩, ⟨.polynomial 44, [91, 19, 7], ⟨79, true, (81627/250000)⟩⟩, ⟨.polynomial 72, [90, 3, 78], ⟨246, true, (14503/50000)⟩⟩, ⟨.polynomial 73, [89, 4, 77], ⟨127, true, (14503/50000)⟩⟩, ⟨.polynomial 47, [18, 37, 11], ⟨356, true, (393891/1000000)⟩⟩, ⟨.polynomial 48, [7, 84, 49], ⟨139, true, (28711/62500)⟩⟩, ⟨.polynomial 49, [39, 85, 12], ⟨369, true, (44501/125000)⟩⟩, ⟨.polynomial 53, [3, 69], ⟨279, true, (12993/100000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (12993/100000)⟩, ⟨369, true, (44501/125000)⟩, ⟨139, true, (28711/62500)⟩, ⟨356, true, (393891/1000000)⟩, ⟨127, true, (14503/50000)⟩, ⟨246, true, (14503/50000)⟩, ⟨79, true, (81627/250000)⟩, ⟨57, true, (82367/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [29, 48], ⟨489, true, (146001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 4, 103, 26, 40, 20], ⟨69, true, (12721/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 5, 104, 27, 101, 4, 85], ⟨169, true, (131909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [82, 25, 10, 46, 80, 21], ⟨379, false, (128779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 26, 11, 47, 103, 6, 87], ⟨179, true, (57711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 93, 106, 30, 17, 50, 86], ⟨678, true, (2697/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [83, 93, 12, 49, 85, 25], ⟨57, false, (497239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 94, 13, 50, 45, 27, 24], ⟨578, true, (172183/1000000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (172183/1000000)⟩, ⟨57, false, (497239/1000000)⟩, ⟨678, true, (2697/25000)⟩, ⟨179, true, (57711/250000)⟩, ⟨379, false, (128779/500000)⟩, ⟨169, true, (131909/1000000)⟩, ⟨69, true, (12721/125000)⟩, ⟨489, true, (146001/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨578, true, (172183/1000000)⟩, ⟨57, false, (497239/1000000)⟩, ⟨678, true, (2697/25000)⟩, ⟨179, true, (57711/250000)⟩, ⟨379, false, (128779/500000)⟩, ⟨169, true, (131909/1000000)⟩, ⟨69, true, (12721/125000)⟩, ⟨489, true, (146001/1000000)⟩, ⟨279, true, (12993/100000)⟩, ⟨369, true, (44501/125000)⟩, ⟨127, true, (14503/50000)⟩, ⟨246, true, (14503/50000)⟩, ⟨57, true, (82367/250000)⟩, ⟨13, true, (36719/100000)⟩, ⟨137, true, (14129/100000)⟩, ⟨168, true, (53787/500000)⟩, ⟨78, true, (194709/1000000)⟩, ⟨147, true, (4421/25000)⟩, ⟨679, true, (66117/500000)⟩, ⟨567, true, (35867/250000)⟩, ⟨789, true, (16431/125000)⟩, ⟨589, true, (114889/1000000)⟩, ⟨359, true, (139601/1000000)⟩, ⟨59, true, (58419/500000)⟩, ⟨138, true, (24643/200000)⟩, ⟨389, true, (115727/1000000)⟩, ⟨38, true, (1636/15625)⟩, ⟨468, true, (173411/500000)⟩, ⟨239, true, (402663/1000000)⟩, ⟨123, true, (174903/500000)⟩, ⟨79, false, (507861/1000000)⟩, ⟨58, true, (353751/500000)⟩, ⟨39, true, (11416/15625)⟩, ⟨367, true, (65387/500000)⟩, ⟨237, true, (90419/500000)⟩, ⟨789, false, (328747/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 37, 39, 40, 43, 46, 47, 49, 50, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [1, 19, 69, 73, 31, 16], ⟨68, true, (168743/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [2, 20, 70, 74, 49, 23, 5], ⟨369, false, (546939/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [3, 21, 71, 75, 47, 23, 37], ⟨689, false, (588461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [49, 3, 19, 15, 48, 24], ⟨789, false, (81631/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [34, 22, 10, 73, 81, 38, 32], ⟨236, true, (167307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 42, 70, 16, 73, 67, 29], ⟨368, true, (25763/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 23, 16, 73, 74, 68, 30], ⟨378, true, (48111/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [5, 25, 65, 40, 69, 34, 14], ⟨478, true, (148831/1000000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (148831/1000000)⟩, ⟨378, true, (48111/500000)⟩, ⟨368, true, (25763/250000)⟩, ⟨236, true, (167307/1000000)⟩, ⟨789, false, (81631/250000)⟩, ⟨689, false, (588461/1000000)⟩, ⟨369, false, (546939/1000000)⟩, ⟨68, true, (168743/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [46, 28, 11, 60, 21, 34, 40], ⟨37, true, (239071/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [47, 29, 12, 61, 38, 77, 37], ⟨237, true, (183659/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [48, 30, 13, 62, 69, 4, 19], ⟨367, true, (131811/1000000)⟩⟩, ⟨.polynomial 55, [80, 0], ⟨35, true, (731661/1000000)⟩⟩, ⟨.polynomial 56, [81, 1], ⟨39, true, (731661/1000000)⟩⟩, ⟨.polynomial 57, [82, 15], ⟨58, true, (70773/100000)⟩⟩, ⟨.polynomial 58, [83, 16], ⟨89, true, (70773/100000)⟩⟩, ⟨.polynomial 75, [90, 21, 79], ⟨29, true, (35971/125000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (35971/125000)⟩, ⟨89, true, (70773/100000)⟩, ⟨58, true, (70773/100000)⟩, ⟨39, true, (731661/1000000)⟩, ⟨35, true, (731661/1000000)⟩, ⟨367, true, (131811/1000000)⟩, ⟨237, true, (183659/1000000)⟩, ⟨37, true, (239071/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [64, 7, 74], ⟨79, false, (506479/1000000)⟩⟩, ⟨.polynomial 60, [89, 16, 32], ⟨18, true, (369317/1000000)⟩⟩, ⟨.polynomial 61, [87, 24, 36], ⟨79, true, (163501/500000)⟩⟩, ⟨.polynomial 62, [14, 84, 78], ⟨123, true, (353307/1000000)⟩⟩, ⟨.polynomial 63, [10, 28, 78], ⟨239, true, (406589/1000000)⟩⟩, ⟨.polynomial 64, [35, 79, 24], ⟨139, true, (232567/500000)⟩⟩, ⟨.polynomial 65, [77, 14, 24], ⟨468, true, (349711/1000000)⟩⟩, ⟨.polynomial 78, [75, 26, 43], ⟨189, true, (113823/250000)⟩⟩]
def state33 : List Endpoint := [⟨189, true, (113823/250000)⟩, ⟨468, true, (349711/1000000)⟩, ⟨139, true, (232567/500000)⟩, ⟨239, true, (406589/1000000)⟩, ⟨123, true, (353307/1000000)⟩, ⟨79, true, (163501/500000)⟩, ⟨18, true, (369317/1000000)⟩, ⟨79, false, (506479/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨189, true, (113823/250000)⟩, ⟨468, true, (349711/1000000)⟩, ⟨139, true, (232567/500000)⟩, ⟨239, true, (406589/1000000)⟩, ⟨123, true, (353307/1000000)⟩, ⟨79, true, (163501/500000)⟩, ⟨18, true, (369317/1000000)⟩, ⟨79, false, (506479/1000000)⟩, ⟨29, true, (35971/125000)⟩, ⟨89, true, (70773/100000)⟩, ⟨58, true, (70773/100000)⟩, ⟨39, true, (731661/1000000)⟩, ⟨35, true, (731661/1000000)⟩, ⟨367, true, (131811/1000000)⟩, ⟨237, true, (183659/1000000)⟩, ⟨37, true, (239071/1000000)⟩, ⟨378, true, (48111/500000)⟩, ⟨789, false, (81631/250000)⟩, ⟨689, false, (588461/1000000)⟩, ⟨57, false, (497239/1000000)⟩, ⟨179, true, (57711/250000)⟩, ⟨169, true, (131909/1000000)⟩, ⟨489, true, (146001/1000000)⟩, ⟨57, true, (82367/250000)⟩, ⟨137, true, (14129/100000)⟩, ⟨359, true, (139601/1000000)⟩, ⟨59, true, (58419/500000)⟩, ⟨389, true, (115727/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 25, 27, 29, 31, 36, 38, 46, 47, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 66, [12, 61, 15, 65, 19], ⟨36, true, (90779/500000)⟩⟩, ⟨.polynomial 67, [0, 27, 12, 66, 43], ⟨69, true, (101927/1000000)⟩⟩, ⟨.polynomial 68, [17, 0, 13, 63, 9], ⟨36, true, (9123/50000)⟩⟩, ⟨.polynomial 76, [72, 30, 14, 63, 38], ⟨38, true, (52441/500000)⟩⟩, ⟨.polynomial 4, [0, 57, 15, 58, 47], ⟨389, true, (115901/1000000)⟩⟩, ⟨.polynomial 79, [17, 55, 20, 30, 45], ⟨357, true, (24189/200000)⟩⟩, ⟨.polynomial 5, [10, 60, 66, 61, 42], ⟨138, true, (1933/15625)⟩⟩, ⟨.polynomial 12, [3, 56, 17, 61, 46], ⟨358, true, (5051/50000)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (5051/50000)⟩, ⟨138, true, (1933/15625)⟩, ⟨357, true, (24189/200000)⟩, ⟨389, true, (115901/1000000)⟩, ⟨38, true, (52441/500000)⟩, ⟨36, true, (9123/50000)⟩, ⟨69, true, (101927/1000000)⟩, ⟨36, true, (90779/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [19, 54, 70, 33, 40], ⟨59, true, (11743/100000)⟩⟩, ⟨.polynomial 69, [62, 55, 11, 57, 40], ⟨359, true, (70557/500000)⟩⟩, ⟨.polynomial 80, [58, 10, 32, 56, 41], ⟨589, true, (14633/125000)⟩⟩, ⟨.polynomial 21, [27, 2, 6, 34, 61, 21, 53], ⟨789, true, (131671/1000000)⟩⟩, ⟨.polynomial 26, [77, 36, 73, 64, 35, 63, 53], ⟨567, true, (143811/1000000)⟩⟩, ⟨.polynomial 27, [74, 15, 18, 64, 11, 37, 54], ⟨679, true, (33609/250000)⟩⟩, ⟨.polynomial 29, [42, 64, 77, 67, 80, 16, 54], ⟨147, true, (177703/1000000)⟩⟩, ⟨.polynomial 31, [78, 10, 59, 26, 21, 65, 47], ⟨78, true, (195257/1000000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (195257/1000000)⟩, ⟨147, true, (177703/1000000)⟩, ⟨679, true, (33609/250000)⟩, ⟨567, true, (143811/1000000)⟩, ⟨789, true, (131671/1000000)⟩, ⟨589, true, (14633/125000)⟩, ⟨359, true, (70557/500000)⟩, ⟨59, true, (11743/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [12, 37, 11, 80, 25, 67, 56], ⟨168, true, (26961/250000)⟩⟩, ⟨.polynomial 77, [13, 37, 12, 80, 28, 61, 54], ⟨137, true, (142191/1000000)⟩⟩, ⟨.polynomial 70, [87, 4, 21, 79, 26, 31, 58], ⟨267, true, (26309/250000)⟩⟩, ⟨.polynomial 40, [16, 83, 70], ⟨13, true, (18423/50000)⟩⟩, ⟨.polynomial 43, [85, 81, 7], ⟨57, true, (329811/1000000)⟩⟩, ⟨.polynomial 44, [82, 19, 7], ⟨79, true, (329363/1000000)⟩⟩, ⟨.polynomial 72, [81, 3, 69], ⟨246, true, (72809/250000)⟩⟩, ⟨.polynomial 73, [80, 4, 68], ⟨127, true, (72809/250000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (72809/250000)⟩, ⟨246, true, (72809/250000)⟩, ⟨79, true, (329363/1000000)⟩, ⟨57, true, (329811/1000000)⟩, ⟨13, true, (18423/50000)⟩, ⟨267, true, (26309/250000)⟩, ⟨137, true, (142191/1000000)⟩, ⟨168, true, (26961/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [18, 37, 11], ⟨356, true, (396567/1000000)⟩⟩, ⟨.polynomial 48, [7, 75, 45], ⟨139, true, (93207/200000)⟩⟩, ⟨.polynomial 49, [39, 76, 12], ⟨369, true, (359247/1000000)⟩⟩, ⟨.polynomial 53, [3, 60], ⟨279, true, (16307/125000)⟩⟩, ⟨.polynomial 74, [29, 46], ⟨489, true, (74273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [71, 4, 94, 26, 40, 20], ⟨69, true, (102171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 5, 95, 27, 92, 4, 76], ⟨169, true, (16577/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [73, 25, 10, 46, 71, 21], ⟨379, false, (255273/1000000)⟩⟩]
def state37 : List Endpoint := [⟨379, false, (255273/1000000)⟩, ⟨169, true, (16577/125000)⟩, ⟨69, true, (102171/1000000)⟩, ⟨489, true, (74273/500000)⟩, ⟨279, true, (16307/125000)⟩, ⟨369, true, (359247/1000000)⟩, ⟨139, true, (93207/200000)⟩, ⟨356, true, (396567/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 26, 11, 47, 94, 6, 78], ⟨179, true, (46699/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 84, 97, 30, 17, 49, 77], ⟨678, true, (53987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [74, 84, 12, 49, 76, 25], ⟨57, false, (247717/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [75, 85, 13, 50, 45, 27, 24], ⟨578, true, (172881/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [1, 23, 97, 101, 46, 20], ⟨68, true, (169503/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [2, 24, 98, 102, 77, 27, 5], ⟨369, false, (136291/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [3, 25, 99, 103, 75, 27, 55], ⟨689, false, (586587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [77, 3, 23, 18, 76, 28], ⟨789, false, (81269/250000)⟩⟩]
def state38 : List Endpoint := [⟨789, false, (81269/250000)⟩, ⟨689, false, (586587/1000000)⟩, ⟨369, false, (136291/250000)⟩, ⟨68, true, (169503/1000000)⟩, ⟨578, true, (172881/1000000)⟩, ⟨57, false, (247717/500000)⟩, ⟨678, true, (53987/500000)⟩, ⟨179, true, (46699/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨789, false, (81269/250000)⟩, ⟨689, false, (586587/1000000)⟩, ⟨369, false, (136291/250000)⟩, ⟨68, true, (169503/1000000)⟩, ⟨678, true, (53987/500000)⟩, ⟨179, true, (46699/200000)⟩, ⟨169, true, (16577/125000)⟩, ⟨69, true, (102171/1000000)⟩, ⟨489, true, (74273/500000)⟩, ⟨279, true, (16307/125000)⟩, ⟨369, true, (359247/1000000)⟩, ⟨127, true, (72809/250000)⟩, ⟨246, true, (72809/250000)⟩, ⟨57, true, (329811/1000000)⟩, ⟨13, true, (18423/50000)⟩, ⟨137, true, (142191/1000000)⟩, ⟨168, true, (26961/250000)⟩, ⟨147, true, (177703/1000000)⟩, ⟨679, true, (33609/250000)⟩, ⟨789, true, (131671/1000000)⟩, ⟨359, true, (70557/500000)⟩, ⟨59, true, (11743/100000)⟩, ⟨138, true, (1933/15625)⟩, ⟨389, true, (115901/1000000)⟩, ⟨38, true, (52441/500000)⟩, ⟨468, true, (349711/1000000)⟩, ⟨239, true, (406589/1000000)⟩, ⟨123, true, (353307/1000000)⟩, ⟨79, false, (506479/1000000)⟩, ⟨39, true, (731661/1000000)⟩, ⟨367, true, (131811/1000000)⟩, ⟨237, true, (183659/1000000)⟩, ⟨37, true, (239071/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 6, 7, 9, 10, 11, 12, 13, 16, 17, 19, 20, 22, 23, 25, 26, 28, 30, 31, 33, 35, 36, 41, 43, 44, 47, 51, 53, 54, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [28, 18, 7, 66, 32, 29], ⟨36, true, (7303/40000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [29, 19, 8, 67, 75, 32, 27], ⟨236, true, (168869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 36, 64, 14, 67, 61, 24], ⟨368, true, (51629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 20, 14, 67, 68, 62, 25], ⟨378, true, (3851/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 22, 59, 34, 63, 29, 12], ⟨478, true, (75111/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 24, 10, 54, 19, 29, 34], ⟨37, true, (119829/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [41, 25, 11, 55, 33, 71, 32], ⟨237, true, (9247/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [42, 26, 12, 56, 63, 4, 17], ⟨367, true, (33089/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (33089/250000)⟩, ⟨237, true, (9247/50000)⟩, ⟨37, true, (119829/500000)⟩, ⟨478, true, (75111/500000)⟩, ⟨378, true, (3851/40000)⟩, ⟨368, true, (51629/500000)⟩, ⟨236, true, (168869/1000000)⟩, ⟨36, true, (7303/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [74, 0], ⟨35, true, (366103/500000)⟩⟩, ⟨.polynomial 56, [75, 1], ⟨39, true, (366103/500000)⟩⟩, ⟨.polynomial 57, [76, 14], ⟨58, true, (44239/62500)⟩⟩, ⟨.polynomial 58, [77, 15], ⟨89, true, (44239/62500)⟩⟩, ⟨.polynomial 75, [84, 19, 73], ⟨29, true, (288171/1000000)⟩⟩, ⟨.polynomial 0, [58, 7, 68], ⟨79, false, (126473/250000)⟩⟩, ⟨.polynomial 60, [83, 17, 30], ⟨18, true, (370347/1000000)⟩⟩, ⟨.polynomial 61, [81, 22, 33], ⟨79, true, (329607/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (329607/1000000)⟩, ⟨18, true, (370347/1000000)⟩, ⟨79, false, (126473/250000)⟩, ⟨29, true, (288171/1000000)⟩, ⟨89, true, (44239/62500)⟩, ⟨58, true, (44239/62500)⟩, ⟨39, true, (366103/500000)⟩, ⟨35, true, (366103/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [14, 78, 72], ⟨123, true, (354869/1000000)⟩⟩, ⟨.polynomial 63, [10, 26, 72], ⟨239, true, (102099/250000)⟩⟩, ⟨.polynomial 64, [33, 73, 23], ⟨139, true, (234343/500000)⟩⟩, ⟨.polynomial 65, [71, 14, 23], ⟨468, true, (87799/250000)⟩⟩, ⟨.polynomial 78, [69, 25, 39], ⟨189, true, (229083/500000)⟩⟩, ⟨.polynomial 67, [20, 42, 11, 91, 68], ⟨69, true, (25561/250000)⟩⟩, ⟨.polynomial 68, [16, 0, 12, 88, 8], ⟨36, true, (572/3125)⟩⟩, ⟨.polynomial 76, [97, 46, 13, 88, 63], ⟨38, true, (104971/1000000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (104971/1000000)⟩, ⟨36, true, (572/3125)⟩, ⟨69, true, (25561/250000)⟩, ⟨189, true, (229083/500000)⟩, ⟨468, true, (87799/250000)⟩, ⟨139, true, (234343/500000)⟩, ⟨239, true, (102099/250000)⟩, ⟨123, true, (354869/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [0, 82, 14, 83, 72], ⟨389, true, (11599/100000)⟩⟩, ⟨.polynomial 79, [16, 80, 19, 45, 70], ⟨357, true, (1899/15625)⟩⟩, ⟨.polynomial 5, [9, 85, 91, 86, 67], ⟨138, true, (61967/500000)⟩⟩, ⟨.polynomial 12, [3, 81, 16, 86, 71], ⟨358, true, (101043/1000000)⟩⟩, ⟨.polynomial 14, [18, 79, 95, 48, 65], ⟨59, true, (29427/250000)⟩⟩, ⟨.polynomial 69, [87, 80, 10, 82, 65], ⟨359, true, (70903/500000)⟩⟩, ⟨.polynomial 80, [83, 9, 38, 81, 66], ⟨589, true, (118119/1000000)⟩⟩, ⟨.polynomial 21, [27, 2, 6, 44, 86, 20, 78], ⟨789, true, (65899/500000)⟩⟩]
def state42 : List Endpoint := [⟨789, true, (65899/500000)⟩, ⟨589, true, (118119/1000000)⟩, ⟨359, true, (70903/500000)⟩, ⟨59, true, (29427/250000)⟩, ⟨358, true, (101043/1000000)⟩, ⟨138, true, (61967/500000)⟩, ⟨357, true, (1899/15625)⟩, ⟨389, true, (11599/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨789, true, (65899/500000)⟩, ⟨589, true, (118119/1000000)⟩, ⟨359, true, (70903/500000)⟩, ⟨59, true, (29427/250000)⟩, ⟨358, true, (101043/1000000)⟩, ⟨138, true, (61967/500000)⟩, ⟨357, true, (1899/15625)⟩, ⟨389, true, (11599/100000)⟩, ⟨38, true, (104971/1000000)⟩, ⟨36, true, (572/3125)⟩, ⟨69, true, (25561/250000)⟩, ⟨468, true, (87799/250000)⟩, ⟨139, true, (234343/500000)⟩, ⟨239, true, (102099/250000)⟩, ⟨123, true, (354869/1000000)⟩, ⟨79, true, (329607/1000000)⟩, ⟨18, true, (370347/1000000)⟩, ⟨79, false, (126473/250000)⟩, ⟨29, true, (288171/1000000)⟩, ⟨89, true, (44239/62500)⟩, ⟨58, true, (44239/62500)⟩, ⟨39, true, (366103/500000)⟩, ⟨367, true, (33089/250000)⟩, ⟨237, true, (9247/50000)⟩, ⟨37, true, (119829/500000)⟩, ⟨378, true, (3851/40000)⟩, ⟨789, false, (81269/250000)⟩, ⟨689, false, (586587/1000000)⟩, ⟨179, true, (46699/200000)⟩, ⟨169, true, (16577/125000)⟩, ⟨57, true, (329811/1000000)⟩, ⟨137, true, (142191/1000000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 32, 33, 37, 38, 45, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 26, [69, 31, 65, 56, 30, 55, 45], ⟨567, true, (35997/250000)⟩⟩, ⟨.polynomial 27, [66, 13, 16, 56, 11, 32, 46], ⟨679, true, (135519/1000000)⟩⟩, ⟨.polynomial 29, [34, 56, 69, 59, 72, 14, 46], ⟨147, true, (178097/1000000)⟩⟩, ⟨.polynomial 31, [70, 10, 51, 24, 19, 57, 39], ⟨78, true, (39101/200000)⟩⟩, ⟨.polynomial 33, [12, 33, 11, 72, 23, 59, 48], ⟨168, true, (53983/500000)⟩⟩, ⟨.polynomial 77, [13, 33, 12, 72, 26, 53, 46], ⟨137, true, (71309/500000)⟩⟩, ⟨.polynomial 70, [79, 4, 19, 71, 24, 28, 50], ⟨267, true, (6613/62500)⟩⟩, ⟨.polynomial 40, [16, 75, 62], ⟨13, true, (4613/12500)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (4613/12500)⟩, ⟨267, true, (6613/62500)⟩, ⟨137, true, (71309/500000)⟩, ⟨168, true, (53983/500000)⟩, ⟨78, true, (39101/200000)⟩, ⟨147, true, (178097/1000000)⟩, ⟨679, true, (135519/1000000)⟩, ⟨567, true, (35997/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [77, 73, 7], ⟨57, true, (82497/250000)⟩⟩, ⟨.polynomial 71, [0, 51, 5], ⟨578, false, (350737/1000000)⟩⟩, ⟨.polynomial 44, [75, 20, 8], ⟨79, true, (330763/1000000)⟩⟩, ⟨.polynomial 72, [74, 4, 62], ⟨246, true, (9119/31250)⟩⟩, ⟨.polynomial 73, [73, 5, 61], ⟨127, true, (9119/31250)⟩⟩, ⟨.polynomial 47, [19, 35, 12], ⟨356, true, (9947/25000)⟩⟩, ⟨.polynomial 48, [8, 68, 42], ⟨139, true, (469113/1000000)⟩⟩, ⟨.polynomial 49, [37, 69, 13], ⟨369, true, (2887/8000)⟩⟩]
def state44 : List Endpoint := [⟨369, true, (2887/8000)⟩, ⟨139, true, (469113/1000000)⟩, ⟨356, true, (9947/25000)⟩, ⟨127, true, (9119/31250)⟩, ⟨246, true, (9119/31250)⟩, ⟨79, true, (330763/1000000)⟩, ⟨578, false, (350737/1000000)⟩, ⟨57, true, (82497/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [3, 53], ⟨279, true, (130713/1000000)⟩⟩, ⟨.polynomial 74, [28, 44], ⟨489, true, (7491/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [64, 4, 87, 27, 39, 21], ⟨69, true, (20473/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 5, 88, 28, 85, 4, 69], ⟨169, true, (132943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [66, 26, 11, 44, 64, 22], ⟨379, false, (127129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 27, 12, 45, 87, 6, 71], ⟨179, true, (23473/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 90, 31, 18, 47, 70], ⟨678, true, (6751/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [67, 77, 12, 47, 69, 26], ⟨57, false, (24733/50000)⟩⟩]
def state45 : List Endpoint := [⟨57, false, (24733/50000)⟩, ⟨678, true, (6751/62500)⟩, ⟨179, true, (23473/100000)⟩, ⟨379, false, (127129/500000)⟩, ⟨169, true, (132943/1000000)⟩, ⟨69, true, (20473/200000)⟩, ⟨489, true, (7491/50000)⟩, ⟨279, true, (130713/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [68, 78, 13, 48, 44, 28, 25], ⟨578, true, (86609/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [1, 24, 90, 94, 45, 21], ⟨68, true, (169833/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [2, 25, 91, 95, 70, 28, 5], ⟨369, false, (8506/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [3, 26, 92, 96, 69, 17], ⟨568, false, (122539/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [4, 27, 93, 97, 69, 29, 54], ⟨689, false, (9151/15625)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [46, 27, 10, 94, 53, 50], ⟨36, true, (183097/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [47, 28, 11, 95, 103, 53, 43], ⟨236, true, (10599/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 64, 92, 19, 95, 89, 36], ⟨368, true, (103353/1000000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (103353/1000000)⟩, ⟨236, true, (10599/62500)⟩, ⟨36, true, (183097/1000000)⟩, ⟨689, false, (9151/15625)⟩, ⟨568, false, (122539/200000)⟩, ⟨369, false, (8506/15625)⟩, ⟨68, true, (169833/1000000)⟩, ⟨578, true, (86609/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 29, 19, 95, 96, 90, 37], ⟨378, true, (96299/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 31, 87, 55, 91, 44, 15], ⟨478, true, (150923/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [6, 11, 9, 33, 35, 5], ⟨789, false, (161977/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [69, 35, 13, 83, 27, 43, 56], ⟨37, true, (239951/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [70, 36, 14, 84, 50, 100, 49], ⟨237, true, (185529/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [71, 37, 15, 85, 92, 5, 21], ⟨367, true, (66313/500000)⟩⟩, ⟨.polynomial 55, [103, 0], ⟨35, true, (183119/250000)⟩⟩, ⟨.polynomial 56, [104, 1], ⟨39, true, (183119/250000)⟩⟩]
def state47 : List Endpoint := [⟨39, true, (183119/250000)⟩, ⟨35, true, (183119/250000)⟩, ⟨367, true, (66313/500000)⟩, ⟨237, true, (185529/1000000)⟩, ⟨37, true, (239951/1000000)⟩, ⟨789, false, (161977/500000)⟩, ⟨478, true, (150923/1000000)⟩, ⟨378, true, (96299/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨39, true, (183119/250000)⟩, ⟨35, true, (183119/250000)⟩, ⟨367, true, (66313/500000)⟩, ⟨237, true, (185529/1000000)⟩, ⟨37, true, (239951/1000000)⟩, ⟨789, false, (161977/500000)⟩, ⟨478, true, (150923/1000000)⟩, ⟨378, true, (96299/1000000)⟩, ⟨236, true, (10599/62500)⟩, ⟨36, true, (183097/1000000)⟩, ⟨689, false, (9151/15625)⟩, ⟨68, true, (169833/1000000)⟩, ⟨678, true, (6751/62500)⟩, ⟨179, true, (23473/100000)⟩, ⟨169, true, (132943/1000000)⟩, ⟨69, true, (20473/200000)⟩, ⟨489, true, (7491/50000)⟩, ⟨279, true, (130713/1000000)⟩, ⟨57, true, (82497/250000)⟩, ⟨137, true, (71309/500000)⟩, ⟨168, true, (53983/500000)⟩, ⟨679, true, (135519/1000000)⟩, ⟨789, true, (65899/500000)⟩, ⟨359, true, (70903/500000)⟩, ⟨59, true, (29427/250000)⟩, ⟨389, true, (11599/100000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨48, false, (149619/200000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 17, 18, 20, 21, 22, 23, 31, 34, 35, 38, 40, 42, 43, 47, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [59, 12], ⟨58, true, (353933/500000)⟩⟩, ⟨.polynomial 58, [60, 13], ⟨89, true, (353933/500000)⟩⟩, ⟨.polynomial 75, [67, 17, 56], ⟨29, true, (57673/200000)⟩⟩, ⟨.polynomial 0, [41, 7, 51], ⟨79, false, (505599/1000000)⟩⟩, ⟨.polynomial 60, [66, 15, 24], ⟨18, true, (370799/1000000)⟩⟩, ⟨.polynomial 61, [64, 20, 26], ⟨79, true, (82721/250000)⟩⟩, ⟨.polynomial 62, [14, 61, 55], ⟨123, true, (5556/15625)⟩⟩, ⟨.polynomial 63, [10, 24, 55], ⟨239, true, (204621/500000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (204621/500000)⟩, ⟨123, true, (5556/15625)⟩, ⟨79, true, (82721/250000)⟩, ⟨18, true, (370799/1000000)⟩, ⟨79, false, (505599/1000000)⟩, ⟨29, true, (57673/200000)⟩, ⟨89, true, (353933/500000)⟩, ⟨58, true, (353933/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [27, 56, 21], ⟨139, true, (117587/250000)⟩⟩, ⟨.polynomial 65, [54, 15, 21], ⟨468, true, (351939/1000000)⟩⟩, ⟨.polynomial 78, [52, 23, 32], ⟨189, true, (57441/125000)⟩⟩, ⟨.polynomial 67, [20, 35, 11, 74, 51], ⟨69, true, (102401/1000000)⟩⟩, ⟨.polynomial 68, [16, 0, 12, 71, 8], ⟨36, true, (18333/100000)⟩⟩, ⟨.polynomial 76, [80, 38, 13, 71, 46], ⟨38, true, (21003/200000)⟩⟩, ⟨.polynomial 4, [0, 65, 14, 66, 55], ⟨389, true, (23207/200000)⟩⟩, ⟨.polynomial 79, [16, 63, 19, 38, 53], ⟨357, true, (121813/1000000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (121813/1000000)⟩, ⟨389, true, (23207/200000)⟩, ⟨38, true, (21003/200000)⟩, ⟨36, true, (18333/100000)⟩, ⟨69, true, (102401/1000000)⟩, ⟨189, true, (57441/125000)⟩, ⟨468, true, (351939/1000000)⟩, ⟨139, true, (117587/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 5, [9, 68, 74, 69, 50], ⟨138, true, (24807/200000)⟩⟩, ⟨.polynomial 12, [3, 64, 16, 69, 54], ⟨358, true, (101053/1000000)⟩⟩, ⟨.polynomial 14, [18, 62, 78, 41, 48], ⟨59, true, (58919/500000)⟩⟩, ⟨.polynomial 69, [70, 63, 10, 65, 48], ⟨359, true, (14213/100000)⟩⟩, ⟨.polynomial 80, [66, 9, 36, 64, 49], ⟨589, true, (14829/125000)⟩⟩, ⟨.polynomial 21, [28, 2, 6, 39, 69, 20, 61], ⟨789, true, (6593/50000)⟩⟩, ⟨.polynomial 26, [85, 41, 81, 72, 40, 71, 61], ⟨567, true, (144073/1000000)⟩⟩, ⟨.polynomial 27, [82, 14, 17, 72, 11, 42, 62], ⟨679, true, (136037/1000000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (136037/1000000)⟩, ⟨567, true, (144073/1000000)⟩, ⟨789, true, (6593/50000)⟩, ⟨589, true, (14829/125000)⟩, ⟨359, true, (14213/100000)⟩, ⟨59, true, (58919/500000)⟩, ⟨358, true, (101053/1000000)⟩, ⟨138, true, (24807/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [50, 72, 85, 75, 88, 15, 62], ⟨147, true, (178281/1000000)⟩⟩, ⟨.polynomial 31, [86, 10, 67, 25, 20, 73, 55], ⟨78, true, (9781/50000)⟩⟩, ⟨.polynomial 33, [12, 40, 11, 88, 24, 75, 64], ⟨168, true, (13503/125000)⟩⟩, ⟨.polynomial 77, [13, 40, 12, 88, 27, 69, 62], ⟨137, true, (142821/1000000)⟩⟩, ⟨.polynomial 70, [95, 4, 20, 87, 25, 30, 66], ⟨267, true, (53041/500000)⟩⟩, ⟨.polynomial 40, [16, 91, 78], ⟨13, true, (36933/100000)⟩⟩, ⟨.polynomial 43, [93, 89, 7], ⟨57, true, (330073/1000000)⟩⟩, ⟨.polynomial 71, [0, 67, 5], ⟨578, false, (350537/1000000)⟩⟩]
def state51 : List Endpoint := [⟨578, false, (350537/1000000)⟩, ⟨57, true, (330073/1000000)⟩, ⟨13, true, (36933/100000)⟩, ⟨267, true, (53041/500000)⟩, ⟨137, true, (142821/1000000)⟩, ⟨168, true, (13503/125000)⟩, ⟨78, true, (9781/50000)⟩, ⟨147, true, (178281/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [91, 20, 8], ⟨79, true, (165719/500000)⟩⟩, ⟨.polynomial 72, [90, 4, 78], ⟨246, true, (146041/500000)⟩⟩, ⟨.polynomial 73, [89, 5, 77], ⟨127, true, (146041/500000)⟩⟩, ⟨.polynomial 47, [19, 37, 12], ⟨356, true, (24907/62500)⟩⟩, ⟨.polynomial 48, [8, 84, 49], ⟨139, true, (470551/1000000)⟩⟩, ⟨.polynomial 49, [39, 85, 13], ⟨369, true, (361663/1000000)⟩⟩, ⟨.polynomial 53, [3, 69], ⟨279, true, (26167/200000)⟩⟩, ⟨.polynomial 74, [29, 49], ⟨489, true, (30091/200000)⟩⟩]
def state52 : List Endpoint := [⟨489, true, (30091/200000)⟩, ⟨279, true, (26167/200000)⟩, ⟨369, true, (361663/1000000)⟩, ⟨139, true, (470551/1000000)⟩, ⟨356, true, (24907/62500)⟩, ⟨127, true, (146041/500000)⟩, ⟨246, true, (146041/500000)⟩, ⟨79, true, (165719/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 4, 103, 27, 40, 21], ⟨69, true, (102459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 5, 104, 28, 101, 4, 85], ⟨169, true, (16637/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [82, 26, 11, 46, 80, 22], ⟨379, false, (253759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 27, 12, 47, 103, 6, 87], ⟨179, true, (235309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 93, 106, 31, 18, 51, 86], ⟨678, true, (27009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [83, 93, 12, 49, 85, 26], ⟨57, false, (123569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 94, 13, 50, 45, 28, 25], ⟨578, true, (86691/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [1, 24, 106, 110, 46, 21], ⟨68, true, (84997/500000)⟩⟩]
def state53 : List Endpoint := [⟨68, true, (84997/500000)⟩, ⟨578, true, (86691/500000)⟩, ⟨57, false, (123569/250000)⟩, ⟨678, true, (27009/250000)⟩, ⟨179, true, (235309/1000000)⟩, ⟨379, false, (253759/1000000)⟩, ⟨169, true, (16637/125000)⟩, ⟨69, true, (102459/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨68, true, (84997/500000)⟩, ⟨578, true, (86691/500000)⟩, ⟨57, false, (123569/250000)⟩, ⟨678, true, (27009/250000)⟩, ⟨179, true, (235309/1000000)⟩, ⟨379, false, (253759/1000000)⟩, ⟨169, true, (16637/125000)⟩, ⟨69, true, (102459/1000000)⟩, ⟨489, true, (30091/200000)⟩, ⟨279, true, (26167/200000)⟩, ⟨369, true, (361663/1000000)⟩, ⟨127, true, (146041/500000)⟩, ⟨246, true, (146041/500000)⟩, ⟨578, false, (350537/1000000)⟩, ⟨57, true, (330073/1000000)⟩, ⟨13, true, (36933/100000)⟩, ⟨137, true, (142821/1000000)⟩, ⟨168, true, (13503/125000)⟩, ⟨147, true, (178281/1000000)⟩, ⟨679, true, (136037/1000000)⟩, ⟨567, true, (144073/1000000)⟩, ⟨789, true, (6593/50000)⟩, ⟨589, true, (14829/125000)⟩, ⟨359, true, (14213/100000)⟩, ⟨59, true, (58919/500000)⟩, ⟨138, true, (24807/200000)⟩, ⟨389, true, (23207/200000)⟩, ⟨38, true, (21003/200000)⟩, ⟨468, true, (351939/1000000)⟩, ⟨239, true, (204621/500000)⟩, ⟨123, true, (5556/15625)⟩, ⟨79, false, (505599/1000000)⟩, ⟨39, true, (183119/250000)⟩, ⟨367, true, (66313/500000)⟩, ⟨237, true, (185529/1000000)⟩, ⟨37, true, (239951/1000000)⟩, ⟨789, false, (161977/500000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨58, false, (87623/100000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 38, 40, 41, 44, 48, 50, 51, 52, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [2, 20, 68, 72, 48, 23, 5], ⟨369, false, (68/125)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [3, 21, 69, 73, 48, 14], ⟨568, false, (612453/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [4, 22, 70, 74, 48, 24, 38], ⟨689, false, (58513/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [34, 22, 10, 71, 38, 35], ⟨36, true, (183357/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 23, 11, 72, 80, 38, 33], ⟨236, true, (531/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 43, 69, 17, 72, 66, 30], ⟨368, true, (25849/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 24, 17, 72, 73, 67, 31], ⟨378, true, (9631/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 26, 64, 40, 68, 35, 15], ⟨478, true, (75637/500000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (75637/500000)⟩, ⟨378, true, (9631/100000)⟩, ⟨368, true, (25849/250000)⟩, ⟨236, true, (531/3125)⟩, ⟨36, true, (183357/1000000)⟩, ⟨689, false, (58513/100000)⟩, ⟨568, false, (612453/1000000)⟩, ⟨369, false, (68/125)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [6, 11, 9, 28, 30, 5], ⟨789, false, (161671/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [48, 30, 13, 61, 24, 36, 41], ⟨37, true, (7503/31250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [49, 31, 14, 62, 40, 77, 39], ⟨237, true, (46451/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [50, 32, 15, 63, 69, 5, 21], ⟨367, true, (33189/250000)⟩⟩, ⟨.polynomial 55, [80, 0], ⟨35, true, (366303/500000)⟩⟩, ⟨.polynomial 56, [81, 1], ⟨39, true, (366303/500000)⟩⟩, ⟨.polynomial 57, [82, 17], ⟨58, true, (353943/500000)⟩⟩, ⟨.polynomial 58, [83, 18], ⟨89, true, (353943/500000)⟩⟩]
def state55 : List Endpoint := [⟨89, true, (353943/500000)⟩, ⟨58, true, (353943/500000)⟩, ⟨39, true, (366303/500000)⟩, ⟨35, true, (366303/500000)⟩, ⟨367, true, (33189/250000)⟩, ⟨237, true, (46451/250000)⟩, ⟨37, true, (7503/31250)⟩, ⟨789, false, (161671/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 75, [90, 23, 79], ⟨29, true, (288459/1000000)⟩⟩, ⟨.polynomial 0, [65, 7, 74], ⟨79, false, (252727/500000)⟩⟩, ⟨.polynomial 60, [89, 18, 35], ⟨18, true, (185509/500000)⟩⟩, ⟨.polynomial 61, [87, 26, 38], ⟨79, true, (41437/125000)⟩⟩, ⟨.polynomial 62, [15, 84, 78], ⟨123, true, (4449/12500)⟩⟩, ⟨.polynomial 63, [10, 30, 78], ⟨239, true, (409639/1000000)⟩⟩, ⟨.polynomial 64, [38, 79, 26], ⟨139, true, (47113/100000)⟩⟩, ⟨.polynomial 65, [78, 15, 26], ⟨468, true, (35231/100000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (35231/100000)⟩, ⟨139, true, (47113/100000)⟩, ⟨239, true, (409639/1000000)⟩, ⟨123, true, (4449/12500)⟩, ⟨79, true, (41437/125000)⟩, ⟨18, true, (185509/500000)⟩, ⟨79, false, (252727/500000)⟩, ⟨29, true, (288459/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨468, true, (35231/100000)⟩, ⟨139, true, (47113/100000)⟩, ⟨239, true, (409639/1000000)⟩, ⟨123, true, (4449/12500)⟩, ⟨79, true, (41437/125000)⟩, ⟨18, true, (185509/500000)⟩, ⟨79, false, (252727/500000)⟩, ⟨29, true, (288459/1000000)⟩, ⟨89, true, (353943/500000)⟩, ⟨58, true, (353943/500000)⟩, ⟨39, true, (366303/500000)⟩, ⟨35, true, (366303/500000)⟩, ⟨367, true, (33189/250000)⟩, ⟨237, true, (46451/250000)⟩, ⟨37, true, (7503/31250)⟩, ⟨789, false, (161671/500000)⟩, ⟨378, true, (9631/100000)⟩, ⟨36, true, (183357/1000000)⟩, ⟨689, false, (58513/100000)⟩, ⟨179, true, (235309/1000000)⟩, ⟨169, true, (16637/125000)⟩, ⟨489, true, (30091/200000)⟩, ⟨57, true, (330073/1000000)⟩, ⟨137, true, (142821/1000000)⟩, ⟨789, true, (6593/50000)⟩, ⟨359, true, (14213/100000)⟩, ⟨59, true, (58919/500000)⟩, ⟨389, true, (23207/200000)⟩, ⟨14, true, (358077/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 28, 30, 32, 38, 40, 45, 47, 48, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 78, [42, 19, 24], ⟨189, true, (460169/1000000)⟩⟩, ⟨.polynomial 67, [18, 27, 11, 63, 41], ⟨69, true, (102477/1000000)⟩⟩, ⟨.polynomial 68, [16, 0, 12, 60, 8], ⟨36, true, (11467/62500)⟩⟩, ⟨.polynomial 76, [69, 30, 13, 60, 38], ⟨38, true, (105037/1000000)⟩⟩, ⟨.polynomial 4, [0, 54, 14, 55, 45], ⟨389, true, (116057/1000000)⟩⟩, ⟨.polynomial 79, [16, 52, 19, 30, 43], ⟨357, true, (24389/200000)⟩⟩, ⟨.polynomial 5, [9, 57, 63, 58, 42], ⟨138, true, (124083/1000000)⟩⟩, ⟨.polynomial 14, [17, 51, 66, 32, 39], ⟨59, true, (117899/1000000)⟩⟩]
def state57 : List Endpoint := [⟨59, true, (117899/1000000)⟩, ⟨138, true, (124083/1000000)⟩, ⟨357, true, (24389/200000)⟩, ⟨389, true, (116057/1000000)⟩, ⟨38, true, (105037/1000000)⟩, ⟨36, true, (11467/62500)⟩, ⟨69, true, (102477/1000000)⟩, ⟨189, true, (460169/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [58, 52, 9, 54, 39], ⟨359, true, (71141/500000)⟩⟩, ⟨.polynomial 80, [55, 8, 30, 53, 40], ⟨589, true, (118881/1000000)⟩⟩, ⟨.polynomial 21, [26, 2, 5, 32, 57, 19, 50], ⟨789, true, (13189/100000)⟩⟩, ⟨.polynomial 26, [73, 34, 69, 60, 33, 59, 50], ⟨567, true, (72057/500000)⟩⟩, ⟨.polynomial 27, [70, 13, 16, 60, 10, 35, 51], ⟨679, true, (34071/250000)⟩⟩, ⟨.polynomial 29, [41, 60, 73, 63, 76, 14, 51], ⟨147, true, (2787/15625)⟩⟩, ⟨.polynomial 31, [74, 9, 56, 24, 19, 61, 46], ⟨78, true, (48919/250000)⟩⟩, ⟨.polynomial 33, [11, 35, 10, 76, 23, 63, 53], ⟨168, true, (108051/1000000)⟩⟩]
def state58 : List Endpoint := [⟨168, true, (108051/1000000)⟩, ⟨78, true, (48919/250000)⟩, ⟨147, true, (2787/15625)⟩, ⟨679, true, (34071/250000)⟩, ⟨567, true, (72057/500000)⟩, ⟨789, true, (13189/100000)⟩, ⟨589, true, (118881/1000000)⟩, ⟨359, true, (71141/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [12, 35, 11, 76, 26, 58, 53], ⟨137, true, (142917/1000000)⟩⟩, ⟨.polynomial 70, [83, 4, 19, 75, 24, 29, 55], ⟨267, true, (106213/1000000)⟩⟩, ⟨.polynomial 40, [15, 79, 66], ⟨13, true, (5773/15625)⟩⟩, ⟨.polynomial 43, [81, 77, 7], ⟨57, true, (165057/500000)⟩⟩, ⟨.polynomial 44, [78, 18, 7], ⟨79, true, (331761/1000000)⟩⟩, ⟨.polynomial 72, [77, 3, 66], ⟨246, true, (292213/1000000)⟩⟩, ⟨.polynomial 73, [76, 4, 65], ⟨127, true, (292213/1000000)⟩⟩, ⟨.polynomial 47, [17, 35, 11], ⟨356, true, (79763/200000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (79763/200000)⟩, ⟨127, true, (292213/1000000)⟩, ⟨246, true, (292213/1000000)⟩, ⟨79, true, (331761/1000000)⟩, ⟨57, true, (165057/500000)⟩, ⟨13, true, (5773/15625)⟩, ⟨267, true, (106213/1000000)⟩, ⟨137, true, (142917/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 48, [7, 71, 43], ⟨139, true, (235613/500000)⟩⟩, ⟨.polynomial 49, [37, 72, 12], ⟨369, true, (9051/25000)⟩⟩, ⟨.polynomial 53, [3, 59], ⟨279, true, (65447/500000)⟩⟩, ⟨.polynomial 74, [27, 45], ⟨489, true, (150797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [68, 4, 90, 25, 38, 20], ⟨69, true, (20501/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 5, 91, 26, 88, 4, 73], ⟨169, true, (8323/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [70, 24, 10, 44, 68, 21], ⟨379, false, (63379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 25, 11, 45, 90, 6, 75], ⟨179, true, (235581/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (235581/1000000)⟩, ⟨379, false, (63379/250000)⟩, ⟨169, true, (8323/62500)⟩, ⟨69, true, (20501/200000)⟩, ⟨489, true, (150797/1000000)⟩, ⟨279, true, (65447/500000)⟩, ⟨369, true, (9051/25000)⟩, ⟨139, true, (235613/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 80, 93, 29, 17, 48, 74], ⟨678, true, (54023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [71, 80, 12, 47, 73, 25], ⟨57, false, (247043/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [0, 22, 92, 96, 43, 19], ⟨68, true, (85037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [1, 23, 93, 97, 73, 26, 4], ⟨369, false, (543813/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [2, 24, 94, 98, 73, 26, 51], ⟨689, false, (73107/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [43, 24, 8, 95, 51, 47], ⟨36, true, (36697/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [44, 25, 9, 96, 104, 51, 40], ⟨236, true, (170079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 68, 93, 17, 96, 90, 32], ⟨368, true, (103417/1000000)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (103417/1000000)⟩, ⟨236, true, (170079/1000000)⟩, ⟨36, true, (36697/200000)⟩, ⟨689, false, (73107/125000)⟩, ⟨369, false, (543813/1000000)⟩, ⟨68, true, (85037/500000)⟩, ⟨57, false, (247043/500000)⟩, ⟨678, true, (54023/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨368, true, (103417/1000000)⟩, ⟨236, true, (170079/1000000)⟩, ⟨36, true, (36697/200000)⟩, ⟨689, false, (73107/125000)⟩, ⟨369, false, (543813/1000000)⟩, ⟨68, true, (85037/500000)⟩, ⟨678, true, (54023/500000)⟩, ⟨179, true, (235581/1000000)⟩, ⟨169, true, (8323/62500)⟩, ⟨69, true, (20501/200000)⟩, ⟨489, true, (150797/1000000)⟩, ⟨279, true, (65447/500000)⟩, ⟨369, true, (9051/25000)⟩, ⟨127, true, (292213/1000000)⟩, ⟨57, true, (165057/500000)⟩, ⟨13, true, (5773/15625)⟩, ⟨137, true, (142917/1000000)⟩, ⟨168, true, (108051/1000000)⟩, ⟨147, true, (2787/15625)⟩, ⟨679, true, (34071/250000)⟩, ⟨789, true, (13189/100000)⟩, ⟨359, true, (71141/500000)⟩, ⟨59, true, (117899/1000000)⟩, ⟨138, true, (124083/1000000)⟩, ⟨389, true, (116057/1000000)⟩, ⟨38, true, (105037/1000000)⟩, ⟨468, true, (35231/100000)⟩, ⟨239, true, (409639/1000000)⟩, ⟨123, true, (4449/12500)⟩, ⟨39, true, (366303/500000)⟩, ⟨367, true, (33189/250000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (26272820817/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨234, false, (32755444931/50000000000)⟩, ⟨89, false, (87623/100000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259073245793/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 17, 20, 21, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 40, 42, 43, 50, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [36, 18, 13, 58, 59, 53, 23], ⟨378, true, (19263/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [5, 20, 50, 31, 54, 27, 11], ⟨478, true, (30291/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [34, 22, 9, 46, 17, 27, 31], ⟨37, true, (240167/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [35, 23, 10, 47, 31, 62, 30], ⟨237, true, (185933/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [36, 24, 11, 48, 54, 4, 16], ⟨367, true, (66409/500000)⟩⟩, ⟨.polynomial 55, [65, 0], ⟨35, true, (183167/250000)⟩⟩, ⟨.polynomial 56, [66, 1], ⟨39, true, (183167/250000)⟩⟩, ⟨.polynomial 57, [67, 13], ⟨58, true, (88487/125000)⟩⟩]
def state62 : List Endpoint := [⟨58, true, (88487/125000)⟩, ⟨39, true, (183167/250000)⟩, ⟨35, true, (183167/250000)⟩, ⟨367, true, (66409/500000)⟩, ⟨237, true, (185933/1000000)⟩, ⟨37, true, (240167/1000000)⟩, ⟨478, true, (30291/200000)⟩, ⟨378, true, (19263/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 58, [68, 14], ⟨89, true, (88487/125000)⟩⟩, ⟨.polynomial 75, [75, 18, 64], ⟨29, true, (57701/200000)⟩⟩, ⟨.polynomial 0, [50, 7, 59], ⟨79, false, (505383/1000000)⟩⟩, ⟨.polynomial 60, [74, 16, 28], ⟨18, true, (2969/8000)⟩⟩, ⟨.polynomial 61, [72, 21, 31], ⟨79, true, (331789/1000000)⟩⟩, ⟨.polynomial 62, [14, 69, 63], ⟨123, true, (356079/1000000)⟩⟩, ⟨.polynomial 63, [10, 25, 63], ⟨239, true, (409827/1000000)⟩⟩, ⟨.polynomial 64, [31, 64, 22], ⟨139, true, (235749/500000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (235749/500000)⟩, ⟨239, true, (409827/1000000)⟩, ⟨123, true, (356079/1000000)⟩, ⟨79, true, (331789/1000000)⟩, ⟨18, true, (2969/8000)⟩, ⟨79, false, (505383/1000000)⟩, ⟨29, true, (57701/200000)⟩, ⟨89, true, (88487/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [63, 14, 22], ⟨468, true, (352501/1000000)⟩⟩, ⟨.polynomial 67, [19, 39, 10, 81, 59], ⟨69, true, (102513/1000000)⟩⟩, ⟨.polynomial 68, [15, 0, 11, 78, 7], ⟨36, true, (9177/50000)⟩⟩, ⟨.polynomial 76, [87, 43, 12, 78, 56], ⟨38, true, (105047/1000000)⟩⟩, ⟨.polynomial 4, [0, 72, 13, 73, 63], ⟨389, true, (116067/1000000)⟩⟩, ⟨.polynomial 79, [15, 70, 18, 42, 61], ⟨357, true, (122007/1000000)⟩⟩, ⟨.polynomial 5, [8, 75, 81, 76, 60], ⟨138, true, (62053/500000)⟩⟩, ⟨.polynomial 14, [16, 69, 84, 44, 57], ⟨59, true, (14741/125000)⟩⟩]
def state64 : List Endpoint := [⟨59, true, (14741/125000)⟩, ⟨138, true, (62053/500000)⟩, ⟨357, true, (122007/1000000)⟩, ⟨389, true, (116067/1000000)⟩, ⟨38, true, (105047/1000000)⟩, ⟨36, true, (9177/50000)⟩, ⟨69, true, (102513/1000000)⟩, ⟨468, true, (352501/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [76, 70, 8, 72, 57], ⟨359, true, (142353/1000000)⟩⟩, ⟨.polynomial 21, [24, 1, 4, 39, 74, 17, 67], ⟨789, true, (2061/15625)⟩⟩, ⟨.polynomial 26, [90, 42, 86, 77, 40, 76, 67], ⟨567, true, (72067/500000)⟩⟩, ⟨.polynomial 27, [87, 11, 14, 77, 9, 43, 68], ⟨679, true, (341/2500)⟩⟩, ⟨.polynomial 31, [90, 7, 72, 21, 16, 77, 62], ⟨78, true, (195703/1000000)⟩⟩, ⟨.polynomial 33, [9, 37, 8, 92, 20, 79, 69], ⟨168, true, (3377/31250)⟩⟩, ⟨.polynomial 77, [10, 37, 9, 92, 23, 74, 69], ⟨137, true, (71481/500000)⟩⟩, ⟨.polynomial 70, [99, 3, 16, 91, 21, 26, 71], ⟨267, true, (26569/250000)⟩⟩]
def state65 : List Endpoint := [⟨267, true, (26569/250000)⟩, ⟨137, true, (71481/500000)⟩, ⟨168, true, (3377/31250)⟩, ⟨78, true, (195703/1000000)⟩, ⟨679, true, (341/2500)⟩, ⟨567, true, (72067/500000)⟩, ⟨789, true, (2061/15625)⟩, ⟨359, true, (142353/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨267, true, (26569/250000)⟩, ⟨137, true, (71481/500000)⟩, ⟨168, true, (3377/31250)⟩, ⟨78, true, (195703/1000000)⟩, ⟨679, true, (341/2500)⟩, ⟨567, true, (72067/500000)⟩, ⟨789, true, (2061/15625)⟩, ⟨359, true, (142353/1000000)⟩, ⟨59, true, (14741/125000)⟩, ⟨138, true, (62053/500000)⟩, ⟨357, true, (122007/1000000)⟩, ⟨389, true, (116067/1000000)⟩, ⟨38, true, (105047/1000000)⟩, ⟨36, true, (9177/50000)⟩, ⟨69, true, (102513/1000000)⟩, ⟨468, true, (352501/1000000)⟩, ⟨239, true, (409827/1000000)⟩, ⟨123, true, (356079/1000000)⟩, ⟨79, false, (505383/1000000)⟩, ⟨58, true, (88487/125000)⟩, ⟨39, true, (183167/250000)⟩, ⟨367, true, (66409/500000)⟩, ⟨237, true, (185933/1000000)⟩, ⟨37, true, (240167/1000000)⟩, ⟨378, true, (19263/200000)⟩, ⟨689, false, (73107/125000)⟩, ⟨179, true, (235581/1000000)⟩, ⟨146, true, (172077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1242461728033/2200000000000)⟩, ⟨124, false, (174373/200000)⟩, ⟨239, false, (187847/250000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 24, 25, 27, 28, 29, 31, 35, 39, 63, 64, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 40, [13, 54, 42], ⟨13, true, (18477/50000)⟩⟩, ⟨.polynomial 43, [56, 52, 6], ⟨57, true, (165067/500000)⟩⟩, ⟨.polynomial 44, [53, 16, 6], ⟨79, true, (331913/1000000)⟩⟩, ⟨.polynomial 72, [52, 3, 43], ⟨246, true, (73069/250000)⟩⟩, ⟨.polynomial 73, [51, 4, 42], ⟨127, true, (73069/250000)⟩⟩, ⟨.polynomial 47, [15, 26, 10], ⟨356, true, (398959/1000000)⟩⟩, ⟨.polynomial 48, [7, 47, 32], ⟨139, true, (471543/1000000)⟩⟩, ⟨.polynomial 49, [28, 48, 11], ⟨369, true, (181109/500000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (181109/500000)⟩, ⟨139, true, (471543/1000000)⟩, ⟨356, true, (398959/1000000)⟩, ⟨127, true, (73069/250000)⟩, ⟨246, true, (73069/250000)⟩, ⟨79, true, (331913/1000000)⟩, ⟨57, true, (165067/500000)⟩, ⟨13, true, (18477/50000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 53, [3, 38], ⟨279, true, (65461/500000)⟩⟩, ⟨.polynomial 74, [24, 34], ⟨489, true, (150973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [45, 4, 65, 23, 30, 18], ⟨69, true, (102527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 5, 66, 24, 63, 4, 50], ⟨169, true, (133201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [47, 22, 10, 35, 45, 19], ⟨379, false, (126699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 23, 11, 36, 65, 6, 52], ⟨179, true, (235709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [48, 56, 68, 27, 17, 38, 51], ⟨678, true, (2161/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [48, 56, 12, 38, 50, 23], ⟨57, false, (246997/500000)⟩⟩]
def state67 : List Endpoint := [⟨57, false, (246997/500000)⟩, ⟨678, true, (2161/20000)⟩, ⟨179, true, (235709/1000000)⟩, ⟨379, false, (126699/500000)⟩, ⟨169, true, (133201/1000000)⟩, ⟨69, true, (102527/1000000)⟩, ⟨489, true, (150973/1000000)⟩, ⟨279, true, (65461/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [0, 21, 67, 71, 35, 19], ⟨68, true, (2658/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [1, 22, 68, 72, 50, 24, 4], ⟨369, false, (271861/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [36, 22, 7, 69, 41, 38], ⟨36, true, (183547/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [37, 23, 8, 70, 77, 41, 35], ⟨236, true, (34031/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 47, 67, 16, 70, 65, 29], ⟨368, true, (103427/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [3, 25, 62, 42, 66, 36, 11], ⟨478, true, (151547/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [50, 28, 8, 59, 21, 34, 42], ⟨37, true, (240201/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [51, 29, 9, 60, 40, 73, 39], ⟨237, true, (92997/500000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (92997/500000)⟩, ⟨37, true, (240201/1000000)⟩, ⟨478, true, (151547/1000000)⟩, ⟨368, true, (103427/1000000)⟩, ⟨236, true, (34031/200000)⟩, ⟨36, true, (183547/1000000)⟩, ⟨369, false, (271861/500000)⟩, ⟨68, true, (2658/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨237, true, (92997/500000)⟩, ⟨37, true, (240201/1000000)⟩, ⟨478, true, (151547/1000000)⟩, ⟨368, true, (103427/1000000)⟩, ⟨236, true, (34031/200000)⟩, ⟨36, true, (183547/1000000)⟩, ⟨68, true, (2658/15625)⟩, ⟨678, true, (2161/20000)⟩, ⟨179, true, (235709/1000000)⟩, ⟨169, true, (133201/1000000)⟩, ⟨69, true, (102527/1000000)⟩, ⟨279, true, (65461/500000)⟩, ⟨369, true, (181109/500000)⟩, ⟨57, true, (165067/500000)⟩, ⟨137, true, (71481/500000)⟩, ⟨168, true, (3377/31250)⟩, ⟨679, true, (341/2500)⟩, ⟨789, true, (2061/15625)⟩, ⟨359, true, (142353/1000000)⟩, ⟨59, true, (14741/125000)⟩, ⟨389, true, (116067/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (187847/250000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨13, false, (65510230293/100000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨34, false, (1027616097/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (108453396543/200000000000)⟩, ⟨349, true, (714154435513/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 15, 16, 22, 25, 26, 28, 30, 31, 32, 35, 52, 53, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [21, 17, 8, 28, 31, 3, 12], ⟨367, true, (132847/1000000)⟩⟩, ⟨.polynomial 55, [40, 0], ⟨35, true, (732697/1000000)⟩⟩, ⟨.polynomial 56, [41, 1], ⟨39, true, (732697/1000000)⟩⟩, ⟨.polynomial 57, [42, 10], ⟨58, true, (7079/10000)⟩⟩, ⟨.polynomial 0, [28, 5, 34], ⟨79, false, (505349/1000000)⟩⟩, ⟨.polynomial 60, [47, 11, 20], ⟨18, true, (46397/125000)⟩⟩, ⟨.polynomial 61, [45, 16, 22], ⟨79, true, (331927/1000000)⟩⟩, ⟨.polynomial 62, [11, 43, 38], ⟨123, true, (71231/200000)⟩⟩]
def state69 : List Endpoint := [⟨123, true, (71231/200000)⟩, ⟨79, true, (331927/1000000)⟩, ⟨18, true, (46397/125000)⟩, ⟨79, false, (505349/1000000)⟩, ⟨58, true, (7079/10000)⟩, ⟨39, true, (732697/1000000)⟩, ⟨35, true, (732697/1000000)⟩, ⟨367, true, (132847/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 63, [8, 19, 38], ⟨239, true, (102479/250000)⟩⟩, ⟨.polynomial 81, [45, 44, 18], ⟨129, true, (319201/1000000)⟩⟩, ⟨.polynomial 64, [24, 40, 18], ⟨139, true, (471671/1000000)⟩⟩, ⟨.polynomial 67, [16, 30, 8, 54, 37], ⟨69, true, (102531/1000000)⟩⟩, ⟨.polynomial 68, [13, 0, 9, 51, 7], ⟨36, true, (183573/1000000)⟩⟩, ⟨.polynomial 76, [59, 33, 10, 51, 36], ⟨38, true, (26263/250000)⟩⟩, ⟨.polynomial 4, [0, 47, 11, 48, 41], ⟨389, true, (14509/125000)⟩⟩, ⟨.polynomial 79, [13, 45, 16, 33, 39], ⟨357, true, (122037/1000000)⟩⟩]
def state70 : List Endpoint := [⟨357, true, (122037/1000000)⟩, ⟨389, true, (14509/125000)⟩, ⟨38, true, (26263/250000)⟩, ⟨36, true, (183573/1000000)⟩, ⟨69, true, (102531/1000000)⟩, ⟨139, true, (471671/1000000)⟩, ⟨129, true, (319201/1000000)⟩, ⟨239, true, (102479/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 14, [13, 45, 56, 34, 38], ⟨59, true, (117941/1000000)⟩⟩, ⟨.polynomial 26, [60, 31, 56, 49, 30, 48, 42], ⟨567, true, (144143/1000000)⟩⟩, ⟨.polynomial 27, [57, 7, 11, 49, 6, 32, 43], ⟨679, true, (17057/125000)⟩⟩, ⟨.polynomial 31, [60, 4, 47, 16, 13, 49, 41], ⟨78, true, (48929/250000)⟩⟩, ⟨.polynomial 40, [7, 62, 51], ⟨13, true, (369573/1000000)⟩⟩, ⟨.polynomial 82, [65, 1, 23], ⟨48, true, (440263/1000000)⟩⟩, ⟨.polynomial 43, [65, 61, 4], ⟨57, true, (330143/1000000)⟩⟩, ⟨.polynomial 44, [62, 11, 4], ⟨79, true, (331987/1000000)⟩⟩]
def state71 : List Endpoint := [⟨79, true, (331987/1000000)⟩, ⟨57, true, (330143/1000000)⟩, ⟨48, true, (440263/1000000)⟩, ⟨13, true, (369573/1000000)⟩, ⟨78, true, (48929/250000)⟩, ⟨679, true, (17057/125000)⟩, ⟨567, true, (144143/1000000)⟩, ⟨59, true, (117941/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨79, true, (331987/1000000)⟩, ⟨57, true, (330143/1000000)⟩, ⟨48, true, (440263/1000000)⟩, ⟨13, true, (369573/1000000)⟩, ⟨78, true, (48929/250000)⟩, ⟨679, true, (17057/125000)⟩, ⟨567, true, (144143/1000000)⟩, ⟨59, true, (117941/1000000)⟩, ⟨357, true, (122037/1000000)⟩, ⟨129, true, (319201/1000000)⟩, ⟨239, true, (102479/250000)⟩, ⟨123, true, (71231/200000)⟩, ⟨58, true, (7079/10000)⟩, ⟨39, true, (732697/1000000)⟩, ⟨367, true, (132847/1000000)⟩, ⟨237, true, (92997/500000)⟩, ⟨37, true, (240201/1000000)⟩, ⟨39, false, (461202013391/550000000000)⟩, ⟨35, false, (437847/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 20, 21, 23, 24, 25, 48, 50, 52, 53, 54, 55, 58, 59, 61, 62, 63, 66, 67, 68, 69, 70] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 45, [15, 25, 8], ⟨235, true, (401031/1000000)⟩⟩, ⟨.polynomial 49, [15, 22, 6], ⟨369, true, (362303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [19, 23, 2, 18, 20, 9], ⟨57, false, (9879/20000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [0, 9, 30, 32, 15, 7], ⟨68, true, (170131/1000000)⟩⟩]
def state72 : List Endpoint := [⟨68, true, (170131/1000000)⟩, ⟨57, false, (9879/20000)⟩, ⟨369, true, (362303/1000000)⟩, ⟨235, true, (401031/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-732697/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-369573/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-440263/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-401031/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-102479/250000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-319201/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-170131/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-48929/250000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-331987/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-362303/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-330143/1000000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,7,4,5) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[9]), (1,[3, 8]), (-1,[0, 8])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-7079/10000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-71231/200000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (732697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((732697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (369573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((369573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (440263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((440263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (401031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((401031/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (102479/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((102479/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (319201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((319201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (170131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((170131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (48929/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((48929/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := hb (⟨79, true, (331987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((331987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (362303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((362303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (330143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((330143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,7,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (7079/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((7079/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (71231/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((71231/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((124477/1000000),(8739/20000)), ((126497/1000000),(45947/100000)), ((94379/125000),(218377/250000)), ((28229/50000),(859671/1000000)), ((28229/50000),(218377/250000)), ((28229/50000),(859671/1000000)), ((126491/1000000),(8443/20000)), ((299041/1000000),(628749/1000000)), ((5371/12500),(85173/125000)), ((20889/62500),(149209/250000)), ((898627/1000000),1), ((124469/1000000),(419729/1000000)), ((10539/50000),(31657/55000)), ((881163/1000000),1)]

def box0 : Box := [((12377/100000),(449831/1000000)), ((62153/500000),(232889/500000)), ((754889/1000000),(437847/500000)), ((564033/1000000),(174373/200000)), ((516421/1000000),(437847/500000)), ((136451/250000),(174373/200000)), ((62153/500000),(7028/15625)), ((286213/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((57243/200000),(131493/200000)), ((172961/200000),1), ((12377/100000),(215801/500000)), ((149913/1000000),(31657/55000)), ((439561/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(754889/1000000)⟩, ⟨0,13,true,(439561/500000)⟩, ⟨1,0,false,(449831/1000000)⟩, ⟨1,5,true,(136451/250000)⟩, ⟨2,3,true,(564033/1000000)⟩, ⟨2,11,false,(215801/500000)⟩, ⟨3,1,false,(474663/1000000)⟩, ⟨4,1,false,(232889/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12377/100000),(449831/1000000)), ((62153/500000),(232889/500000)), ((754889/1000000),(437847/500000)), ((564033/1000000),(174373/200000)), ((516421/1000000),(437847/500000)), ((136451/250000),(862927/1000000)), ((125819/1000000),(27641/62500)), ((293901/1000000),(632741/1000000)), ((190969/500000),(696803/1000000)), ((159743/500000),(131493/200000)), ((28011/31250),1), ((12377/100000),(215801/500000)), ((7889/40000),(31657/55000)), ((439561/500000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(7889/40000)⟩, ⟨6,10,true,(28011/31250)⟩, ⟨7,5,false,(862927/1000000)⟩, ⟨8,6,true,(125819/1000000)⟩, ⟨9,7,false,(632741/1000000)⟩, ⟨10,7,true,(293901/1000000)⟩, ⟨11,9,true,(159743/500000)⟩, ⟨12,6,false,(27641/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12377/100000),(449831/1000000)), ((62153/500000),(232889/500000)), ((754889/1000000),(437847/500000)), ((564033/1000000),(862927/1000000)), ((516421/1000000),(437847/500000)), ((564033/1000000),(862927/1000000)), ((125819/1000000),(106297/250000)), ((293901/1000000),(632741/1000000)), ((10611/25000),(686813/1000000)), ((163091/500000),(64669/100000)), ((28011/31250),1), ((12377/100000),(215801/500000)), ((7889/40000),(31657/55000)), ((439561/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(686813/1000000)⟩, ⟨14,9,true,(163091/500000)⟩, ⟨15,8,true,(10611/25000)⟩, ⟨16,6,false,(106297/250000)⟩, ⟨17,9,false,(32491/50000)⟩, ⟨18,9,false,(64669/100000)⟩, ⟨19,3,false,(862927/1000000)⟩, ⟨19,5,true,(564033/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((3107/25000),(449831/1000000)), ((125871/1000000),(232889/500000)), ((754889/1000000),(874181/1000000)), ((564033/1000000),(862621/1000000)), ((564033/1000000),(874181/1000000)), ((564033/1000000),(862621/1000000)), ((125819/1000000),(106297/250000)), ((293901/1000000),(632741/1000000)), ((10611/25000),(686813/1000000)), ((163091/500000),(641717/1000000)), ((28011/31250),1), ((12377/100000),(215801/500000)), ((7889/40000),(31657/55000)), ((439561/500000),1)]
def cutGroup3 : List Cut := [⟨20,2,false,(874181/1000000)⟩, ⟨21,4,false,(874181/1000000)⟩, ⟨22,3,false,(862621/1000000)⟩, ⟨23,5,false,(862621/1000000)⟩, ⟨24,1,true,(125871/1000000)⟩, ⟨25,4,true,(564033/1000000)⟩, ⟨26,9,false,(641717/1000000)⟩, ⟨27,0,true,(3107/25000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3107/25000),(439857/1000000)), ((62979/500000),(92853/200000)), ((377497/500000),(874181/1000000)), ((564033/1000000),(862621/1000000)), ((564033/1000000),(874181/1000000)), ((564033/1000000),(862621/1000000)), ((125819/1000000),(106297/250000)), ((293901/1000000),(632741/1000000)), ((10611/25000),(686813/1000000)), ((163091/500000),(641717/1000000)), ((28011/31250),1), ((62147/500000),(52727/125000)), ((7889/40000),(31657/55000)), ((880603/1000000),1)]
def cutGroup4 : List Cut := [⟨28,1,true,(62979/500000)⟩, ⟨0,2,true,(377497/500000)⟩, ⟨0,13,true,(880603/1000000)⟩, ⟨1,0,false,(439857/1000000)⟩, ⟨2,11,false,(211179/500000)⟩, ⟨29,11,false,(52727/125000)⟩, ⟨30,11,true,(62147/500000)⟩, ⟨4,1,false,(92853/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3107/25000),(439857/1000000)), ((62979/500000),(230653/500000)), ((377497/500000),(21851/25000)), ((564033/1000000),(862621/1000000)), ((564033/1000000),(874181/1000000)), ((564033/1000000),(860113/1000000)), ((126387/1000000),(106297/250000)), ((73603/250000),(314669/500000)), ((10611/25000),(686813/1000000)), ((163091/500000),(641717/1000000)), ((898107/1000000),1), ((62147/500000),(52727/125000)), ((209361/1000000),(31657/55000)), ((880603/1000000),1)]
def cutGroup5 : List Cut := [⟨31,1,false,(230653/500000)⟩, ⟨5,12,true,(209361/1000000)⟩, ⟨6,2,false,(21851/25000)⟩, ⟨6,10,true,(898107/1000000)⟩, ⟨7,5,false,(860113/1000000)⟩, ⟨8,6,true,(126387/1000000)⟩, ⟨9,7,false,(314669/500000)⟩, ⟨10,7,true,(73603/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3107/25000),(439857/1000000)), ((62979/500000),(230653/500000)), ((377497/500000),(21851/25000)), ((564033/1000000),(860113/1000000)), ((564033/1000000),(21851/25000)), ((564033/1000000),(860113/1000000)), ((126387/1000000),(423143/1000000)), ((296841/1000000),(314669/500000)), ((2681/6250),(683689/1000000)), ((33283/100000),(600453/1000000)), ((898107/1000000),1), ((62147/500000),(52727/125000)), ((209361/1000000),(31657/55000)), ((880603/1000000),1)]
def cutGroup6 : List Cut := [⟨32,7,true,(296841/1000000)⟩, ⟨13,8,false,(683689/1000000)⟩, ⟨14,9,true,(33283/100000)⟩, ⟨15,8,true,(2681/6250)⟩, ⟨16,6,false,(423143/1000000)⟩, ⟨17,9,false,(600453/1000000)⟩, ⟨19,3,false,(860113/1000000)⟩, ⟨33,4,false,(21851/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((24893/200000),(439857/1000000)), ((63207/500000),(230653/500000)), ((377497/500000),(873607/1000000)), ((564033/1000000),(107499/125000)), ((564033/1000000),(873607/1000000)), ((564033/1000000),(107499/125000)), ((126387/1000000),(423143/1000000)), ((296841/1000000),(314669/500000)), ((2681/6250),(683689/1000000)), ((33283/100000),(600453/1000000)), ((898107/1000000),1), ((124317/1000000),(52727/125000)), ((209361/1000000),(31657/55000)), ((880603/1000000),1)]
def cutGroup7 : List Cut := [⟨34,0,true,(124317/1000000)⟩, ⟨35,11,true,(124317/1000000)⟩, ⟨20,2,false,(873607/1000000)⟩, ⟨21,4,false,(873607/1000000)⟩, ⟨22,3,false,(107499/125000)⟩, ⟨23,5,false,(107499/125000)⟩, ⟨24,1,true,(63207/500000)⟩, ⟨27,0,true,(24893/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((24893/200000),(8739/20000)), ((126439/1000000),(45947/100000)), ((94379/125000),(873607/1000000)), ((28229/50000),(107499/125000)), ((564033/1000000),(873607/1000000)), ((564033/1000000),(107499/125000)), ((126387/1000000),(423143/1000000)), ((296841/1000000),(314669/500000)), ((2681/6250),(683689/1000000)), ((33283/100000),(600453/1000000)), ((898107/1000000),1), ((124469/1000000),(419729/1000000)), ((209361/1000000),(31657/55000)), ((881163/1000000),1)]
def cutGroup8 : List Cut := [⟨28,1,true,(126439/1000000)⟩, ⟨0,2,true,(94379/125000)⟩, ⟨0,13,true,(881163/1000000)⟩, ⟨1,0,false,(8739/20000)⟩, ⟨2,3,true,(28229/50000)⟩, ⟨2,11,false,(419729/1000000)⟩, ⟨30,11,true,(124469/1000000)⟩, ⟨31,1,false,(45947/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((24893/200000),(8739/20000)), ((126439/1000000),(45947/100000)), ((94379/125000),(21839/25000)), ((28229/50000),(107499/125000)), ((564033/1000000),(873607/1000000)), ((564033/1000000),(214923/250000)), ((126491/1000000),(423143/1000000)), ((299041/1000000),(628749/1000000)), ((2681/6250),(85173/125000)), ((33283/100000),(600453/1000000)), ((898627/1000000),1), ((124469/1000000),(419729/1000000)), ((10539/50000),(31657/55000)), ((881163/1000000),1)]
def cutGroup9 : List Cut := [⟨5,12,true,(10539/50000)⟩, ⟨6,2,false,(21839/25000)⟩, ⟨6,10,true,(898627/1000000)⟩, ⟨7,5,false,(214923/250000)⟩, ⟨8,6,true,(126491/1000000)⟩, ⟨9,7,false,(628749/1000000)⟩, ⟨32,7,true,(299041/1000000)⟩, ⟨13,8,false,(85173/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124477/1000000),(8739/20000)), ((126439/1000000),(45947/100000)), ((94379/125000),(21839/25000)), ((28229/50000),(214923/250000)), ((564033/1000000),(21839/25000)), ((28229/50000),(214923/250000)), ((126491/1000000),(8443/20000)), ((299041/1000000),(628749/1000000)), ((5371/12500),(85173/125000)), ((20889/62500),(149209/250000)), ((898627/1000000),1), ((124469/1000000),(419729/1000000)), ((10539/50000),(31657/55000)), ((881163/1000000),1)]
def cutGroup10 : List Cut := [⟨14,9,true,(20889/62500)⟩, ⟨15,8,true,(5371/12500)⟩, ⟨16,6,false,(8443/20000)⟩, ⟨17,9,false,(149209/250000)⟩, ⟨19,3,false,(214923/250000)⟩, ⟨19,5,true,(28229/50000)⟩, ⟨33,4,false,(21839/25000)⟩, ⟨34,0,true,(124477/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,2,false,(218377/250000)⟩, ⟨21,4,false,(218377/250000)⟩, ⟨22,3,false,(859671/1000000)⟩, ⟨23,5,false,(859671/1000000)⟩, ⟨24,1,true,(126497/1000000)⟩, ⟨25,4,true,(28229/50000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-12252086649/125000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((9103660683/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-14644186817/275000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-352445023/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12795630219/100000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-106804389293/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-25162211497/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-53283873863/250000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((24437299491/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6073465617/55000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-9426416101/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-206663281327/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4051275223/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6839900939/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht14 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6403839041/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((31352482413/50000000000))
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

def seeds : List Endpoint := [⟨189, false, (37880693927/55000000000)⟩, ⟨158, false, (204965119847/250000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨148, false, (367601/500000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (81226556877/250000000000)⟩, ⟨135, false, (218377/250000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨345, false, (102173515323/250000000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨127, false, (552518225669/1000000000000)⟩, ⟨258, false, (818975247073/1000000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨245, false, (31308504993/50000000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨235, false, (747011/1000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨17, false, (31309339281/62500000000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨14, false, (367597/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨38, false, (52993449241/125000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨24, false, (63117761787/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (55149449137/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (7681647017/62500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1928974573/15625000000)⟩, ⟨134, true, (28229/50000)⟩, ⟨345, true, (31623/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (30512903049/100000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (12941399403/34375000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (3086997309/31250000000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (57096106037/125000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (37880693927/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((37880693927/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (204965119847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((204965119847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (21771/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((21771/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (367601/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((367601/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (334347226557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((334347226557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (21771/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((21771/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (81226556877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((81226556877/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (218377/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((218377/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (11256310221/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((11256310221/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (859671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((859671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (102173515323/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((102173515323/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (615216759133/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((615216759133/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (552518225669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((552518225669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (818975247073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((818975247073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (859671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((859671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (31308504993/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31308504993/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (642183693381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((642183693381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (747011/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747011/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (642183693381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((642183693381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (3009626141/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((3009626141/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (31309339281/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((31309339281/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (27360312127/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((27360312127/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (119537100643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((119537100643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (367601/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((367601/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (367597/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((367597/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (31352482413/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((31352482413/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2300163367331/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2300163367331/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (52993449241/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((52993449241/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (80274730069/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((80274730069/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218377/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218377/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (201550043817/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((201550043817/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (63117761787/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((63117761787/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (55149449137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-55149449137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (7681647017/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-7681647017/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (147826484677/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-147826484677/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (769073893299/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-769073893299/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1928974573/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1928974573/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (28229/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-28229/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31623/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31623/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (30512903049/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-30512903049/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (12941399403/34375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-12941399403/34375000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (3086997309/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-3086997309/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (22370281003/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-22370281003/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (57096106037/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-57096106037/125000000000))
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
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(-1,[17, 389]), (-1,[178, 39]), (1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(-1,[127, 389]), (-1,[178, 239]), (1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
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
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 9 0 3 5 7
def clause : Clause := [[(1,[35, 179]), (-1,[357, 19]), (-1,[57, 139]), (-1,[37, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [[(-1,[23, 567]), (-1,[235, 67]), (1,[35, 267]), (-1,[25, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (1,[157, 39]), (-1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,6,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(-1,[38, 178]), (-1,[18, 378]), (1,[78, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def terms : SignedPoly := earSupportTerms (3,8,4,6,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 3 8 4 6 0 true (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 81, 44], ⟨45, true, (148149/500000)⟩⟩, ⟨.polynomial 1, [69, 58, 46], ⟨239, true, (284783/1000000)⟩⟩, ⟨.polynomial 2, [96, 72, 92, 88, 29], ⟨28, true, (114473/1000000)⟩⟩, ⟨.polynomial 3, [92, 84, 91, 86, 29], ⟨36, true, (85337/500000)⟩⟩, ⟨.polynomial 4, [92, 78, 91, 82, 31], ⟨15, true, (21637/200000)⟩⟩, ⟨.polynomial 5, [91, 57, 90, 58, 36], ⟨389, true, (118857/1000000)⟩⟩, ⟨.polynomial 6, [1, 56, 86, 57, 36], ⟨157, true, (100191/500000)⟩⟩, ⟨.polynomial 7, [86, 49, 85, 50, 33], ⟨589, true, (58361/500000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (58361/500000)⟩, ⟨157, true, (100191/500000)⟩, ⟨389, true, (118857/1000000)⟩, ⟨15, true, (21637/200000)⟩, ⟨36, true, (85337/500000)⟩, ⟨28, true, (114473/1000000)⟩, ⟨239, true, (284783/1000000)⟩, ⟨45, true, (148149/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 47, 59, 50, 13], ⟨359, true, (4791/31250)⟩⟩, ⟨.polynomial 9, [96, 48, 83, 60, 15], ⟨15, true, (58651/500000)⟩⟩, ⟨.polynomial 10, [76, 59, 72, 65, 27], ⟨146, true, (36453/200000)⟩⟩, ⟨.polynomial 11, [97, 54, 90, 64, 35], ⟨358, true, (6371/62500)⟩⟩, ⟨.polynomial 12, [87, 45, 82, 48, 12], ⟨78, true, (131383/1000000)⟩⟩, ⟨.polynomial 13, [98, 52, 87, 4, 19], ⟨59, true, (57101/500000)⟩⟩, ⟨.polynomial 14, [78, 53, 73, 56, 16], ⟨259, true, (140001/1000000)⟩⟩, ⟨.polynomial 15, [84, 98, 64, 108, 77, 104, 40], ⟨236, true, (25673/200000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (25673/200000)⟩, ⟨259, true, (140001/1000000)⟩, ⟨59, true, (57101/500000)⟩, ⟨78, true, (131383/1000000)⟩, ⟨358, true, (6371/62500)⟩, ⟨146, true, (36453/200000)⟩, ⟨15, true, (58651/500000)⟩, ⟨359, true, (4791/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 104, 62, 6, 64, 96, 38], ⟨137, true, (125343/1000000)⟩⟩, ⟨.polynomial 17, [0, 3, 62, 7, 64, 97, 47], ⟨179, true, (117989/1000000)⟩⟩, ⟨.polynomial 18, [64, 4, 12, 98, 63, 97, 48], ⟨789, true, (12401/100000)⟩⟩, ⟨.polynomial 19, [57, 105, 64, 98, 10, 6, 39], ⟨357, true, (21721/200000)⟩⟩, ⟨.polynomial 20, [56, 18, 1, 89, 2, 87, 20], ⟨237, true, (5231/50000)⟩⟩, ⟨.polynomial 21, [72, 79, 60, 5, 12, 83, 27], ⟨256, true, (58831/500000)⟩⟩, ⟨.polynomial 22, [98, 10, 58, 110, 97, 2, 30], ⟨78, true, (28227/200000)⟩⟩, ⟨.polynomial 23, [22, 72, 104, 78, 106, 74, 52], ⟨456, true, (105149/500000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (105149/500000)⟩, ⟨78, true, (28227/200000)⟩, ⟨256, true, (58831/500000)⟩, ⟨237, true, (5231/50000)⟩, ⟨357, true, (21721/200000)⟩, ⟨789, true, (12401/100000)⟩, ⟨179, true, (117989/1000000)⟩, ⟨137, true, (125343/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [105, 7, 97, 75, 104, 73, 53], ⟨567, true, (28837/200000)⟩⟩, ⟨.polynomial 25, [98, 72, 96, 74, 97, 8, 54], ⟨679, true, (49479/500000)⟩⟩, ⟨.polynomial 26, [110, 71, 102, 78, 108, 73, 53], ⟨147, true, (2427/15625)⟩⟩, ⟨.polynomial 27, [107, 21, 4, 18, 106, 72, 54], ⟨578, true, (142679/1000000)⟩⟩, ⟨.polynomial 28, [104, 22, 64, 113, 103, 73, 34], ⟨78, true, (179203/1000000)⟩⟩, ⟨.polynomial 29, [90, 23, 65, 27, 89, 74, 35], ⟨278, true, (127569/1000000)⟩⟩, ⟨.polynomial 30, [3, 24, 66, 82, 71, 75, 36], ⟨478, true, (51027/500000)⟩⟩, ⟨.polynomial 31, [119, 67, 19, 107, 117, 24, 53], ⟨137, true, (659/5000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (659/5000)⟩, ⟨478, true, (51027/500000)⟩, ⟨278, true, (127569/1000000)⟩, ⟨78, true, (179203/1000000)⟩, ⟨578, true, (142679/1000000)⟩, ⟨147, true, (2427/15625)⟩, ⟨679, true, (49479/500000)⟩, ⟨567, true, (28837/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (659/5000)⟩, ⟨478, true, (51027/500000)⟩, ⟨278, true, (127569/1000000)⟩, ⟨78, true, (179203/1000000)⟩, ⟨578, true, (142679/1000000)⟩, ⟨147, true, (2427/15625)⟩, ⟨679, true, (49479/500000)⟩, ⟨567, true, (28837/200000)⟩, ⟨456, true, (105149/500000)⟩, ⟨256, true, (58831/500000)⟩, ⟨237, true, (5231/50000)⟩, ⟨357, true, (21721/200000)⟩, ⟨789, true, (12401/100000)⟩, ⟨236, true, (25673/200000)⟩, ⟨259, true, (140001/1000000)⟩, ⟨59, true, (57101/500000)⟩, ⟨358, true, (6371/62500)⟩, ⟨146, true, (36453/200000)⟩, ⟨359, true, (4791/31250)⟩, ⟨589, true, (58361/500000)⟩, ⟨36, true, (85337/500000)⟩, ⟨28, true, (114473/1000000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨158, false, (204965119847/250000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨148, false, (367601/500000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (81226556877/250000000000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨345, false, (102173515323/250000000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨127, false, (552518225669/1000000000000)⟩, ⟨258, false, (818975247073/1000000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨245, false, (31308504993/50000000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨235, false, (747011/1000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨17, false, (31309339281/62500000000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨38, false, (52993449241/125000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨24, false, (63117761787/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (7681647017/62500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1928974573/15625000000)⟩, ⟨134, true, (28229/50000)⟩, ⟨345, true, (31623/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (30512903049/100000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 20, 21, 23, 24, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 74, 75, 77, 80, 81, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 98, 99, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 120, 123, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [93, 55, 75, 80, 86, 71, 25], ⟨27, true, (54591/500000)⟩⟩, ⟨.polynomial 33, [85, 55, 5, 80, 4, 58, 44], ⟨179, true, (61549/500000)⟩⟩, ⟨.polynomial 34, [92, 55, 18, 80, 91, 9, 45], ⟨367, true, (20593/200000)⟩⟩, ⟨.polynomial 35, [94, 88, 12], ⟨25, true, (151831/500000)⟩⟩, ⟨.polynomial 36, [24, 86, 67], ⟨13, true, (178337/500000)⟩⟩, ⟨.polynomial 37, [92, 90, 13], ⟨45, true, (198149/500000)⟩⟩, ⟨.polynomial 38, [93, 88, 23], ⟨14, true, (73653/200000)⟩⟩, ⟨.polynomial 39, [92, 85, 14], ⟨57, true, (66037/200000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (66037/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨45, true, (198149/500000)⟩, ⟨13, true, (178337/500000)⟩, ⟨25, true, (151831/500000)⟩, ⟨367, true, (20593/200000)⟩, ⟨179, true, (61549/500000)⟩, ⟨27, true, (54591/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [18, 82, 19], ⟨235, true, (12249/40000)⟩⟩, ⟨.polynomial 41, [22, 82, 72], ⟨123, true, (62873/200000)⟩⟩, ⟨.polynomial 42, [21, 7, 17], ⟨356, true, (71151/200000)⟩⟩, ⟨.polynomial 43, [11, 72, 9], ⟨139, true, (173949/500000)⟩⟩, ⟨.polynomial 44, [17, 13, 67], ⟨148, true, (175191/500000)⟩⟩, ⟨.polynomial 45, [71, 14, 66], ⟨468, true, (144027/500000)⟩⟩, ⟨.polynomial 46, [67, 20, 26], ⟨689, true, (4937/15625)⟩⟩, ⟨.polynomial 47, [10, 57], ⟨37, true, (36403/200000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (36403/200000)⟩, ⟨689, true, (4937/15625)⟩, ⟨468, true, (144027/500000)⟩, ⟨148, true, (175191/500000)⟩, ⟨139, true, (173949/500000)⟩, ⟨356, true, (71151/200000)⟩, ⟨123, true, (62873/200000)⟩, ⟨235, true, (12249/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [97, 60], ⟨15, true, (29719/200000)⟩⟩, ⟨.polynomial 49, [7, 51], ⟨237, true, (144577/1000000)⟩⟩, ⟨.polynomial 50, [5, 40], ⟨489, true, (22897/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [71, 94, 105, 18, 108, 96, 85], ⟨378, true, (95777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [72, 95, 106, 19, 13, 96], ⟨147, true, (156517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [71, 10, 106, 41, 109, 36], ⟨69, true, (48101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 11, 107, 42, 101, 10, 79], ⟨169, true, (60069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 34, 15, 7, 111, 38], ⟨79, true, (286127/1000000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (286127/1000000)⟩, ⟨169, true, (60069/500000)⟩, ⟨69, true, (48101/500000)⟩, ⟨147, true, (156517/1000000)⟩, ⟨378, true, (95777/1000000)⟩, ⟨489, true, (22897/200000)⟩, ⟨237, true, (144577/1000000)⟩, ⟨15, true, (29719/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 35, 16, 8, 7, 88], ⟨157, true, (60497/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 36, 17, 9, 104, 13, 82], ⟨179, true, (189351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 89, 108, 46, 29, 6, 81], ⟨678, true, (21177/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [74, 88, 3, 11, 117, 45], ⟨357, true, (55263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [75, 89, 4, 12, 111, 44, 47], ⟨578, true, (170983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [75, 37, 114, 116, 81, 66], ⟨246, false, (536823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [76, 38, 115, 117, 81, 62], ⟨346, false, (25107/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [77, 39, 116, 118, 78, 96, 49], ⟨369, false, (262051/500000)⟩⟩]
def state7 : List Endpoint := [⟨369, false, (262051/500000)⟩, ⟨346, false, (25107/40000)⟩, ⟨246, false, (536823/1000000)⟩, ⟨578, true, (170983/1000000)⟩, ⟨357, true, (55263/500000)⟩, ⟨678, true, (21177/200000)⟩, ⟨179, true, (189351/1000000)⟩, ⟨157, true, (60497/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [78, 40, 117, 119, 77, 58], ⟨468, false, (56671/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [79, 41, 118, 120, 76, 93], ⟨568, false, (602031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [80, 42, 119, 121, 75, 15, 53], ⟨689, false, (145383/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [79, 42, 113, 120, 129, 26, 17], ⟨236, true, (18063/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [78, 92, 114, 118, 125, 98, 16], ⟨368, true, (103797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [75, 100, 110, 1, 51, 55, 94], ⟨569, true, (5427/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 17, 110, 113, 115, 104, 100], ⟨378, true, (19247/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [74, 10, 41, 113, 109, 1, 24], ⟨679, true, (6037/50000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (6037/50000)⟩, ⟨378, true, (19247/200000)⟩, ⟨569, true, (5427/50000)⟩, ⟨368, true, (103797/1000000)⟩, ⟨236, true, (18063/125000)⟩, ⟨689, false, (145383/250000)⟩, ⟨568, false, (602031/1000000)⟩, ⟨468, false, (56671/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (6037/50000)⟩, ⟨378, true, (19247/200000)⟩, ⟨569, true, (5427/50000)⟩, ⟨368, true, (103797/1000000)⟩, ⟨236, true, (18063/125000)⟩, ⟨689, false, (145383/250000)⟩, ⟨568, false, (602031/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨369, false, (262051/500000)⟩, ⟨346, false, (25107/40000)⟩, ⟨246, false, (536823/1000000)⟩, ⟨578, true, (170983/1000000)⟩, ⟨357, true, (55263/500000)⟩, ⟨678, true, (21177/200000)⟩, ⟨179, true, (189351/1000000)⟩, ⟨157, true, (60497/250000)⟩, ⟨169, true, (60069/500000)⟩, ⟨69, true, (48101/500000)⟩, ⟨489, true, (22897/200000)⟩, ⟨15, true, (29719/200000)⟩, ⟨468, true, (144027/500000)⟩, ⟨356, true, (71151/200000)⟩, ⟨123, true, (62873/200000)⟩, ⟨235, true, (12249/40000)⟩, ⟨57, true, (66037/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨45, true, (198149/500000)⟩, ⟨13, true, (178337/500000)⟩, ⟨25, true, (151831/500000)⟩, ⟨367, true, (20593/200000)⟩, ⟨137, true, (659/5000)⟩, ⟨78, true, (179203/1000000)⟩, ⟨567, true, (28837/200000)⟩, ⟨789, true, (12401/100000)⟩, ⟨59, true, (57101/500000)⟩, ⟨146, true, (36453/200000)⟩, ⟨359, true, (4791/31250)⟩, ⟨589, true, (58361/500000)⟩, ⟨28, true, (114473/1000000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨158, false, (204965119847/250000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (81226556877/250000000000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨235, false, (747011/1000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨17, false, (31309339281/62500000000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨38, false, (52993449241/125000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1928974573/15625000000)⟩, ⟨134, true, (28229/50000)⟩, ⟨345, true, (31623/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 43, 47, 52, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 119, 121, 122, 125, 126, 127, 128, 129, 131, 132, 134] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [9, 67, 29, 75, 36, 68, 2], ⟨579, true, (3281/31250)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [9, 1, 71, 30, 75, 21, 19], ⟨478, true, (16479/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [42, 66, 13, 17, 25, 24, 85], ⟨237, true, (20419/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 67, 14, 18, 24, 74, 6], ⟨367, true, (15749/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [10, 17, 15, 36, 32, 97, 42], ⟨27, true, (135193/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [11, 18, 16, 37, 42, 10], ⟨789, false, (39931/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 39, 20, 70, 33, 98, 97], ⟨37, true, (234539/1000000)⟩⟩, ⟨.polynomial 51, [89, 55], ⟨249, true, (393227/1000000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (393227/1000000)⟩, ⟨37, true, (234539/1000000)⟩, ⟨789, false, (39931/125000)⟩, ⟨27, true, (135193/1000000)⟩, ⟨367, true, (15749/125000)⟩, ⟨237, true, (20419/125000)⟩, ⟨478, true, (16479/125000)⟩, ⟨579, true, (3281/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [92, 4], ⟨35, true, (362921/500000)⟩⟩, ⟨.polynomial 53, [93, 5], ⟨39, true, (362921/500000)⟩⟩, ⟨.polynomial 54, [94, 23], ⟨58, true, (141147/200000)⟩⟩, ⟨.polynomial 55, [95, 24], ⟨89, true, (141147/200000)⟩⟩, ⟨.polynomial 56, [7, 101, 93], ⟨24, true, (321193/1000000)⟩⟩, ⟨.polynomial 57, [106, 30, 91], ⟨29, true, (141101/500000)⟩⟩, ⟨.polynomial 58, [98, 31, 14], ⟨79, true, (154971/500000)⟩⟩, ⟨.polynomial 59, [12, 95, 27], ⟨235, true, (183439/500000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (183439/500000)⟩, ⟨79, true, (154971/500000)⟩, ⟨29, true, (141101/500000)⟩, ⟨24, true, (321193/1000000)⟩, ⟨89, true, (141147/200000)⟩, ⟨58, true, (141147/200000)⟩, ⟨39, true, (362921/500000)⟩, ⟨35, true, (362921/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [20, 95, 87], ⟨123, true, (41313/125000)⟩⟩, ⟨.polynomial 61, [96, 95, 33], ⟨129, true, (153069/500000)⟩⟩, ⟨.polynomial 62, [48, 88, 32], ⟨139, true, (414151/1000000)⟩⟩, ⟨.polynomial 63, [86, 17, 32], ⟨468, true, (330717/1000000)⟩⟩, ⟨.polynomial 64, [35, 31, 84], ⟨158, true, (505971/1000000)⟩⟩, ⟨.polynomial 2, [116, 9, 7, 113, 80], ⟨28, true, (58103/500000)⟩⟩, ⟨.polynomial 65, [13, 106, 15, 110, 78], ⟨36, true, (93397/500000)⟩⟩, ⟨.polynomial 66, [0, 57, 13, 111, 85], ⟨69, true, (101699/1000000)⟩⟩]
def state11 : List Endpoint := [⟨69, true, (101699/1000000)⟩, ⟨36, true, (93397/500000)⟩, ⟨28, true, (58103/500000)⟩, ⟨158, true, (505971/1000000)⟩, ⟨468, true, (330717/1000000)⟩, ⟨139, true, (414151/1000000)⟩, ⟨129, true, (153069/500000)⟩, ⟨123, true, (41313/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [112, 55, 13, 108, 80], ⟨68, true, (4303/25000)⟩⟩, ⟨.polynomial 5, [117, 98, 15, 99, 88], ⟨389, true, (12253/100000)⟩⟩, ⟨.polynomial 68, [17, 96, 19, 62, 85], ⟨357, true, (61847/500000)⟩⟩, ⟨.polynomial 69, [10, 101, 110, 103, 79], ⟨138, true, (16203/125000)⟩⟩, ⟨.polynomial 70, [97, 94, 96, 7, 71], ⟨589, true, (31983/250000)⟩⟩, ⟨.polynomial 11, [121, 98, 18, 103, 86], ⟨358, true, (103421/1000000)⟩⟩, ⟨.polynomial 13, [20, 96, 115, 66, 74], ⟨59, true, (59247/500000)⟩⟩, ⟨.polynomial 14, [23, 97, 13, 99, 72], ⟨259, true, (239/1600)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (239/1600)⟩, ⟨59, true, (59247/500000)⟩, ⟨358, true, (103421/1000000)⟩, ⟨589, true, (31983/250000)⟩, ⟨138, true, (16203/125000)⟩, ⟨357, true, (61847/500000)⟩, ⟨389, true, (12253/100000)⟩, ⟨68, true, (4303/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (239/1600)⟩, ⟨59, true, (59247/500000)⟩, ⟨358, true, (103421/1000000)⟩, ⟨589, true, (31983/250000)⟩, ⟨138, true, (16203/125000)⟩, ⟨357, true, (61847/500000)⟩, ⟨389, true, (12253/100000)⟩, ⟨68, true, (4303/25000)⟩, ⟨69, true, (101699/1000000)⟩, ⟨36, true, (93397/500000)⟩, ⟨28, true, (58103/500000)⟩, ⟨468, true, (330717/1000000)⟩, ⟨139, true, (414151/1000000)⟩, ⟨123, true, (41313/125000)⟩, ⟨235, true, (183439/500000)⟩, ⟨79, true, (154971/500000)⟩, ⟨24, true, (321193/1000000)⟩, ⟨58, true, (141147/200000)⟩, ⟨39, true, (362921/500000)⟩, ⟨35, true, (362921/500000)⟩, ⟨249, true, (393227/1000000)⟩, ⟨37, true, (234539/1000000)⟩, ⟨789, false, (39931/125000)⟩, ⟨367, true, (15749/125000)⟩, ⟨237, true, (20419/125000)⟩, ⟨579, true, (3281/31250)⟩, ⟨378, true, (19247/200000)⟩, ⟨569, true, (5427/50000)⟩, ⟨689, false, (145383/250000)⟩, ⟨468, false, (56671/100000)⟩, ⟨369, false, (262051/500000)⟩, ⟨246, false, (536823/1000000)⟩, ⟨578, true, (170983/1000000)⟩, ⟨678, true, (21177/200000)⟩, ⟨15, true, (29719/200000)⟩, ⟨57, true, (66037/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨45, true, (198149/500000)⟩, ⟨25, true, (151831/500000)⟩, ⟨146, true, (36453/200000)⟩, ⟨359, true, (4791/31250)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨158, false, (204965119847/250000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (81226556877/250000000000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨235, false, (747011/1000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨17, false, (31309339281/62500000000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨38, false, (52993449241/125000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28229/50000)⟩, ⟨345, true, (31623/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 37, 39, 40, 42, 43, 45, 51, 56, 57, 58, 60, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [27, 94, 79, 19, 0, 9, 61], ⟨256, true, (31533/250000)⟩⟩, ⟨.polynomial 72, [82, 19, 26, 95, 1, 22, 65], ⟨279, true, (32141/250000)⟩⟩, ⟨.polynomial 16, [68, 21, 28, 36, 6, 37, 59], ⟨137, true, (142317/1000000)⟩⟩, ⟨.polynomial 18, [29, 4, 9, 38, 75, 20, 67], ⟨789, true, (33627/250000)⟩⟩, ⟨.polynomial 23, [41, 77, 92, 81, 94, 78, 67], ⟨456, true, (224779/1000000)⟩⟩, ⟨.polynomial 24, [93, 2, 89, 79, 40, 78, 68], ⟨567, true, (30811/200000)⟩⟩, ⟨.polynomial 25, [90, 18, 21, 79, 14, 3, 69], ⟨679, true, (127397/1000000)⟩⟩, ⟨.polynomial 26, [43, 79, 93, 82, 96, 19, 68], ⟨147, true, (4507/25000)⟩⟩]
def state13 : List Endpoint := [⟨147, true, (4507/25000)⟩, ⟨679, true, (127397/1000000)⟩, ⟨567, true, (30811/200000)⟩, ⟨456, true, (224779/1000000)⟩, ⟨789, true, (33627/250000)⟩, ⟨137, true, (142317/1000000)⟩, ⟨279, true, (32141/250000)⟩, ⟨256, true, (31533/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [92, 14, 41, 26, 15, 80, 38], ⟨78, true, (198927/1000000)⟩⟩, ⟨.polynomial 74, [78, 15, 42, 84, 20, 81, 39], ⟨478, true, (136927/1000000)⟩⟩, ⟨.polynomial 75, [15, 95, 45, 22, 31, 78, 74], ⟨179, true, (3042/15625)⟩⟩, ⟨.polynomial 76, [105, 5, 25, 95, 49, 34, 75], ⟨267, true, (99261/1000000)⟩⟩, ⟨.polynomial 35, [104, 100, 11], ⟨25, true, (78033/250000)⟩⟩, ⟨.polynomial 37, [103, 101, 8], ⟨45, true, (410779/1000000)⟩⟩, ⟨.polynomial 39, [102, 98, 8], ⟨57, true, (68011/200000)⟩⟩, ⟨.polynomial 77, [0, 6, 47], ⟨58, true, (141993/200000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (141993/200000)⟩, ⟨57, true, (68011/200000)⟩, ⟨45, true, (410779/1000000)⟩, ⟨25, true, (78033/250000)⟩, ⟨267, true, (99261/1000000)⟩, ⟨179, true, (3042/15625)⟩, ⟨478, true, (136927/1000000)⟩, ⟨78, true, (198927/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [1, 73, 7], ⟨578, false, (84137/250000)⟩⟩, ⟨.polynomial 78, [101, 25, 10], ⟨79, true, (20131/62500)⟩⟩, ⟨.polynomial 40, [42, 99, 23], ⟨235, true, (190023/500000)⟩⟩, ⟨.polynomial 79, [43, 17, 91], ⟨239, true, (96229/250000)⟩⟩, ⟨.polynomial 80, [100, 8, 87], ⟨127, true, (285261/1000000)⟩⟩, ⟨.polynomial 42, [26, 44, 15], ⟨356, true, (403741/1000000)⟩⟩, ⟨.polynomial 43, [19, 94, 11], ⟨139, true, (86001/200000)⟩⟩, ⟨.polynomial 81, [46, 95, 16], ⟨369, true, (346389/1000000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (346389/1000000)⟩, ⟨139, true, (86001/200000)⟩, ⟨356, true, (403741/1000000)⟩, ⟨127, true, (285261/1000000)⟩, ⟨239, true, (96229/250000)⟩, ⟨235, true, (190023/500000)⟩, ⟨79, true, (20131/62500)⟩, ⟨578, false, (84137/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [93, 14, 57], ⟨468, true, (83953/250000)⟩⟩, ⟨.polynomial 82, [0, 53], ⟨489, true, (144917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [90, 4, 114, 35, 44, 27], ⟨69, true, (102617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 5, 115, 36, 112, 4, 95], ⟨169, true, (128879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [92, 33, 13, 49, 92], ⟨37, false, (409759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [93, 34, 14, 50, 91, 76], ⟨378, false, (232313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [94, 35, 15, 51, 64, 104], ⟨157, true, (62809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 36, 16, 52, 116, 8, 99], ⟨179, true, (44839/200000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (44839/200000)⟩, ⟨157, true, (62809/250000)⟩, ⟨378, false, (232313/1000000)⟩, ⟨37, false, (409759/1000000)⟩, ⟨169, true, (128879/1000000)⟩, ⟨69, true, (102617/1000000)⟩, ⟨489, true, (144917/1000000)⟩, ⟨468, true, (83953/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [95, 105, 119, 41, 23, 58, 98], ⟨678, true, (13601/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [94, 9, 6, 42, 19, 111, 103], ⟨456, true, (228711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [95, 106, 16, 55, 18, 36, 37], ⟨578, true, (88867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [95, 1, 123, 125, 51, 22], ⟨26, true, (9393/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [94, 30, 120, 124, 130, 17, 60], ⟨236, true, (81257/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [95, 31, 121, 125, 8, 42], ⟨367, false, (3536/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [96, 32, 122, 126, 95, 21], ⟨568, false, (75051/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [97, 33, 123, 127, 94, 42, 61], ⟨689, false, (572197/1000000)⟩⟩]
def state17 : List Endpoint := [⟨689, false, (572197/1000000)⟩, ⟨568, false, (75051/125000)⟩, ⟨367, false, (3536/15625)⟩, ⟨236, true, (81257/500000)⟩, ⟨26, true, (9393/100000)⟩, ⟨578, true, (88867/500000)⟩, ⟨456, true, (228711/1000000)⟩, ⟨678, true, (13601/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨689, false, (572197/1000000)⟩, ⟨568, false, (75051/125000)⟩, ⟨367, false, (3536/15625)⟩, ⟨236, true, (81257/500000)⟩, ⟨26, true, (9393/100000)⟩, ⟨578, true, (88867/500000)⟩, ⟨456, true, (228711/1000000)⟩, ⟨678, true, (13601/125000)⟩, ⟨179, true, (44839/200000)⟩, ⟨157, true, (62809/250000)⟩, ⟨378, false, (232313/1000000)⟩, ⟨169, true, (128879/1000000)⟩, ⟨69, true, (102617/1000000)⟩, ⟨489, true, (144917/1000000)⟩, ⟨468, true, (83953/250000)⟩, ⟨369, true, (346389/1000000)⟩, ⟨356, true, (403741/1000000)⟩, ⟨127, true, (285261/1000000)⟩, ⟨239, true, (96229/250000)⟩, ⟨57, true, (68011/200000)⟩, ⟨267, true, (99261/1000000)⟩, ⟨78, true, (198927/1000000)⟩, ⟨147, true, (4507/25000)⟩, ⟨567, true, (30811/200000)⟩, ⟨789, true, (33627/250000)⟩, ⟨137, true, (142317/1000000)⟩, ⟨256, true, (31533/250000)⟩, ⟨259, true, (239/1600)⟩, ⟨59, true, (59247/500000)⟩, ⟨358, true, (103421/1000000)⟩, ⟨589, true, (31983/250000)⟩, ⟨138, true, (16203/125000)⟩, ⟨357, true, (61847/500000)⟩, ⟨36, true, (93397/500000)⟩, ⟨28, true, (58103/500000)⟩, ⟨123, true, (41313/125000)⟩, ⟨24, true, (321193/1000000)⟩, ⟨39, true, (362921/500000)⟩, ⟨249, true, (393227/1000000)⟩, ⟨367, true, (15749/125000)⟩, ⟨237, true, (20419/125000)⟩, ⟨378, true, (19247/200000)⟩, ⟨569, true, (5427/50000)⟩, ⟨468, false, (56671/100000)⟩, ⟨369, false, (262051/500000)⟩, ⟨246, false, (536823/1000000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨359, true, (4791/31250)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨158, false, (204965119847/250000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨139, false, (69/100)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨235, false, (747011/1000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨17, false, (31309339281/62500000000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28229/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 25, 28, 31, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 49, 50, 53, 56, 58, 60, 63, 64, 66, 67, 69, 70, 71, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [64, 74, 90, 93, 97, 31, 41], ⟨368, true, (26333/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [62, 33, 88, 41, 86, 16, 43], ⟨679, true, (15993/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 82, 88, 5, 29, 51, 77], ⟨569, true, (54949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 25, 20, 91, 92, 86, 34], ⟨378, true, (48481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [49, 80, 24, 92, 31, 81, 1], ⟨579, true, (105693/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 3,4, false⟩, [60, 13, 84, 30, 89, 87], ⟨347, true, (133777/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [50, 4, 85, 45, 89, 20, 19], ⟨478, true, (74283/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [50, 14, 0, 83, 43, 11, 41], ⟨27, true, (141219/1000000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (141219/1000000)⟩, ⟨478, true, (74283/500000)⟩, ⟨347, true, (133777/1000000)⟩, ⟨579, true, (105693/1000000)⟩, ⟨378, true, (48481/500000)⟩, ⟨569, true, (54949/500000)⟩, ⟨679, true, (15993/125000)⟩, ⟨368, true, (26333/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 81, 13, 17, 24, 88, 7], ⟨367, true, (132027/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [10, 16, 14, 32, 39, 9], ⟨789, false, (298501/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [60, 34, 18, 83, 45, 99, 28], ⟨237, true, (447/2500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 35, 9, 18, 44, 108, 48], ⟨37, true, (246223/1000000)⟩⟩, ⟨.polynomial 52, [102, 3], ⟨35, true, (731877/1000000)⟩⟩, ⟨.polynomial 53, [103, 4], ⟨39, true, (731877/1000000)⟩⟩, ⟨.polynomial 55, [104, 21], ⟨89, true, (354329/500000)⟩⟩, ⟨.polynomial 56, [7, 110, 103], ⟨24, true, (327219/1000000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (327219/1000000)⟩, ⟨89, true, (354329/500000)⟩, ⟨39, true, (731877/1000000)⟩, ⟨35, true, (731877/1000000)⟩, ⟨37, true, (246223/1000000)⟩, ⟨237, true, (447/2500)⟩, ⟨789, false, (298501/1000000)⟩, ⟨367, true, (132027/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 83, [20, 110, 42], ⟨25, true, (156531/500000)⟩⟩, ⟨.polynomial 57, [21, 29, 102], ⟨29, true, (289547/1000000)⟩⟩, ⟨.polynomial 84, [6, 113, 12], ⟨34, true, (473/1000)⟩⟩, ⟨.polynomial 0, [115, 113, 25], ⟨45, true, (414711/1000000)⟩⟩, ⟨.polynomial 85, [39, 41, 25], ⟨58, true, (179179/250000)⟩⟩, ⟨.polynomial 58, [111, 33, 19], ⟨79, true, (323561/1000000)⟩⟩, ⟨.polynomial 59, [11, 109, 54], ⟨235, true, (197747/500000)⟩⟩, ⟨.polynomial 60, [26, 109, 103], ⟨123, true, (174257/500000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (174257/500000)⟩, ⟨235, true, (197747/500000)⟩, ⟨79, true, (323561/1000000)⟩, ⟨58, true, (179179/250000)⟩, ⟨45, true, (414711/1000000)⟩, ⟨34, true, (473/1000)⟩, ⟨29, true, (289547/1000000)⟩, ⟨25, true, (156531/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨123, true, (174257/500000)⟩, ⟨235, true, (197747/500000)⟩, ⟨79, true, (323561/1000000)⟩, ⟨58, true, (179179/250000)⟩, ⟨45, true, (414711/1000000)⟩, ⟨34, true, (473/1000)⟩, ⟨29, true, (289547/1000000)⟩, ⟨25, true, (156531/500000)⟩, ⟨24, true, (327219/1000000)⟩, ⟨89, true, (354329/500000)⟩, ⟨39, true, (731877/1000000)⟩, ⟨35, true, (731877/1000000)⟩, ⟨37, true, (246223/1000000)⟩, ⟨237, true, (447/2500)⟩, ⟨789, false, (298501/1000000)⟩, ⟨367, true, (132027/1000000)⟩, ⟨478, true, (74283/500000)⟩, ⟨579, true, (105693/1000000)⟩, ⟨378, true, (48481/500000)⟩, ⟨569, true, (54949/500000)⟩, ⟨368, true, (26333/250000)⟩, ⟨689, false, (572197/1000000)⟩, ⟨367, false, (3536/15625)⟩, ⟨578, true, (88867/500000)⟩, ⟨678, true, (13601/125000)⟩, ⟨179, true, (44839/200000)⟩, ⟨157, true, (62809/250000)⟩, ⟨378, false, (232313/1000000)⟩, ⟨169, true, (128879/1000000)⟩, ⟨57, true, (68011/200000)⟩, ⟨78, true, (198927/1000000)⟩, ⟨137, true, (142317/1000000)⟩, ⟨59, true, (59247/500000)⟩, ⟨358, true, (103421/1000000)⟩, ⟨249, true, (393227/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨369, false, (262051/500000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨359, true, (4791/31250)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨234, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28229/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 26, 29, 31, 32, 33, 34, 35, 43, 45, 49, 52, 53, 62, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [73, 72, 28], ⟨129, true, (314879/1000000)⟩⟩, ⟨.polynomial 62, [32, 67, 26], ⟨139, true, (57439/125000)⟩⟩, ⟨.polynomial 63, [65, 18, 26], ⟨468, true, (175187/500000)⟩⟩, ⟨.polynomial 64, [29, 26, 63], ⟨158, true, (52197/100000)⟩⟩, ⟨.polynomial 2, [90, 13, 10, 88, 60], ⟨28, true, (58757/500000)⟩⟩, ⟨.polynomial 86, [13, 86, 12, 88, 60], ⟨26, true, (47481/500000)⟩⟩, ⟨.polynomial 65, [17, 83, 18, 87, 59], ⟨36, true, (1189/6250)⟩⟩, ⟨.polynomial 66, [0, 39, 17, 88, 65], ⟨69, true, (103727/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (103727/1000000)⟩, ⟨36, true, (1189/6250)⟩, ⟨26, true, (47481/500000)⟩, ⟨28, true, (58757/500000)⟩, ⟨158, true, (52197/100000)⟩, ⟨468, true, (175187/500000)⟩, ⟨139, true, (57439/125000)⟩, ⟨129, true, (314879/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [89, 38, 11, 85, 61], ⟨68, true, (44523/250000)⟩⟩, ⟨.polynomial 87, [14, 75, 21, 78, 65], ⟨347, true, (134917/1000000)⟩⟩, ⟨.polynomial 5, [94, 79, 20, 80, 69], ⟨389, true, (61613/500000)⟩⟩, ⟨.polynomial 68, [22, 77, 23, 51, 67], ⟨357, true, (126507/1000000)⟩⟩, ⟨.polynomial 69, [12, 82, 88, 83, 62], ⟨138, true, (16529/125000)⟩⟩, ⟨.polynomial 88, [24, 78, 17, 46, 65], ⟨345, true, (15841/125000)⟩⟩, ⟨.polynomial 89, [18, 76, 51, 78, 58], ⟨59, true, (60157/500000)⟩⟩, ⟨.polynomial 70, [80, 77, 79, 11, 59], ⟨589, true, (131349/1000000)⟩⟩]
def state22 : List Endpoint := [⟨589, true, (131349/1000000)⟩, ⟨59, true, (60157/500000)⟩, ⟨345, true, (15841/125000)⟩, ⟨138, true, (16529/125000)⟩, ⟨357, true, (126507/1000000)⟩, ⟨389, true, (61613/500000)⟩, ⟨347, true, (134917/1000000)⟩, ⟨68, true, (44523/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [100, 81, 19, 86, 70], ⟨358, true, (10481/100000)⟩⟩, ⟨.polynomial 14, [51, 79, 16, 81, 59], ⟨259, true, (75621/500000)⟩⟩, ⟨.polynomial 90, [87, 80, 16, 82, 60], ⟨359, true, (78939/500000)⟩⟩, ⟨.polynomial 71, [38, 105, 91, 30, 1, 12, 75], ⟨256, true, (63997/500000)⟩⟩, ⟨.polynomial 72, [94, 30, 37, 106, 2, 32, 78], ⟨279, true, (26361/200000)⟩⟩, ⟨.polynomial 91, [11, 6, 87, 25, 90, 50, 79], ⟨479, true, (21451/125000)⟩⟩, ⟨.polynomial 16, [82, 33, 40, 59, 9, 51, 74], ⟨137, true, (36389/250000)⟩⟩, ⟨.polynomial 18, [41, 8, 12, 52, 89, 26, 81], ⟨789, true, (137633/1000000)⟩⟩]
def state23 : List Endpoint := [⟨789, true, (137633/1000000)⟩, ⟨137, true, (36389/250000)⟩, ⟨479, true, (21451/125000)⟩, ⟨279, true, (26361/200000)⟩, ⟨256, true, (63997/500000)⟩, ⟨359, true, (78939/500000)⟩, ⟨259, true, (75621/500000)⟩, ⟨358, true, (10481/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [105, 1, 101, 92, 53, 91, 81], ⟨567, true, (155953/1000000)⟩⟩, ⟨.polynomial 25, [102, 23, 27, 92, 17, 2, 82], ⟨679, true, (13691/100000)⟩⟩, ⟨.polynomial 26, [64, 92, 105, 95, 108, 24, 82], ⟨147, true, (46331/250000)⟩⟩, ⟨.polynomial 92, [64, 93, 106, 8, 56, 25, 83], ⟨157, true, (128001/500000)⟩⟩, ⟨.polynomial 73, [105, 17, 52, 38, 19, 94, 64], ⟨78, true, (205411/1000000)⟩⟩, ⟨.polynomial 93, [113, 57, 18, 109, 38, 96, 85], ⟨168, true, (109729/1000000)⟩⟩, ⟨.polynomial 94, [114, 55, 19, 109, 40, 90, 81], ⟨137, true, (2913/20000)⟩⟩, ⟨.polynomial 76, [117, 6, 32, 108, 38, 46, 89], ⟨267, true, (106029/1000000)⟩⟩]
def state24 : List Endpoint := [⟨267, true, (106029/1000000)⟩, ⟨137, true, (2913/20000)⟩, ⟨168, true, (109729/1000000)⟩, ⟨78, true, (205411/1000000)⟩, ⟨157, true, (128001/500000)⟩, ⟨147, true, (46331/250000)⟩, ⟨679, true, (13691/100000)⟩, ⟨567, true, (155953/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 95, [10, 52, 98, 29, 101, 56, 53], ⟨347, true, (141717/1000000)⟩⟩, ⟨.polynomial 35, [27, 114, 13], ⟨25, true, (78989/250000)⟩⟩, ⟨.polynomial 39, [115, 111, 9], ⟨57, true, (341953/1000000)⟩⟩, ⟨.polynomial 77, [0, 6, 58], ⟨58, true, (362549/500000)⟩⟩, ⟨.polynomial 77, [1, 88, 7], ⟨578, false, (164083/500000)⟩⟩, ⟨.polynomial 78, [114, 29, 11], ⟨79, true, (333637/1000000)⟩⟩, ⟨.polynomial 40, [51, 112, 26], ⟨235, true, (398307/1000000)⟩⟩, ⟨.polynomial 79, [52, 18, 105], ⟨239, true, (80721/200000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (80721/200000)⟩, ⟨235, true, (398307/1000000)⟩, ⟨79, true, (333637/1000000)⟩, ⟨578, false, (164083/500000)⟩, ⟨58, true, (362549/500000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨25, true, (78989/250000)⟩, ⟨347, true, (141717/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨239, true, (80721/200000)⟩, ⟨235, true, (398307/1000000)⟩, ⟨79, true, (333637/1000000)⟩, ⟨578, false, (164083/500000)⟩, ⟨58, true, (362549/500000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨25, true, (78989/250000)⟩, ⟨347, true, (141717/1000000)⟩, ⟨267, true, (106029/1000000)⟩, ⟨137, true, (2913/20000)⟩, ⟨168, true, (109729/1000000)⟩, ⟨78, true, (205411/1000000)⟩, ⟨157, true, (128001/500000)⟩, ⟨147, true, (46331/250000)⟩, ⟨679, true, (13691/100000)⟩, ⟨567, true, (155953/1000000)⟩, ⟨789, true, (137633/1000000)⟩, ⟨479, true, (21451/125000)⟩, ⟨256, true, (63997/500000)⟩, ⟨359, true, (78939/500000)⟩, ⟨259, true, (75621/500000)⟩, ⟨358, true, (10481/100000)⟩, ⟨589, true, (131349/1000000)⟩, ⟨59, true, (60157/500000)⟩, ⟨345, true, (15841/125000)⟩, ⟨138, true, (16529/125000)⟩, ⟨357, true, (126507/1000000)⟩, ⟨36, true, (1189/6250)⟩, ⟨28, true, (58757/500000)⟩, ⟨468, true, (175187/500000)⟩, ⟨123, true, (174257/500000)⟩, ⟨45, true, (414711/1000000)⟩, ⟨24, true, (327219/1000000)⟩, ⟨39, true, (731877/1000000)⟩, ⟨35, true, (731877/1000000)⟩, ⟨37, true, (246223/1000000)⟩, ⟨237, true, (447/2500)⟩, ⟨789, false, (298501/1000000)⟩, ⟨367, true, (132027/1000000)⟩, ⟨378, true, (48481/500000)⟩, ⟨689, false, (572197/1000000)⟩, ⟨367, false, (3536/15625)⟩, ⟨179, true, (44839/200000)⟩, ⟨378, false, (232313/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 35, 37, 40, 44, 48, 50, 51, 52, 53, 54, 55, 58, 61, 62, 65, 67, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 96, [80, 8, 69], ⟨246, true, (292029/1000000)⟩⟩, ⟨.polynomial 80, [79, 9, 68], ⟨127, true, (292029/1000000)⟩⟩, ⟨.polynomial 42, [28, 40, 17], ⟨356, true, (414487/1000000)⟩⟩, ⟨.polynomial 43, [12, 75, 45], ⟨139, true, (92569/200000)⟩⟩, ⟨.polynomial 81, [42, 76, 18], ⟨369, true, (361937/1000000)⟩⟩, ⟨.polynomial 97, [3, 59], ⟨279, true, (33093/250000)⟩⟩, ⟨.polynomial 98, [47, 49], ⟨368, false, (58559/200000)⟩⟩, ⟨.polynomial 82, [36, 47], ⟨489, true, (77199/500000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (77199/500000)⟩, ⟨368, false, (58559/200000)⟩, ⟨279, true, (33093/250000)⟩, ⟨369, true, (361937/1000000)⟩, ⟨139, true, (92569/200000)⟩, ⟨356, true, (414487/1000000)⟩, ⟨127, true, (292029/1000000)⟩, ⟨246, true, (292029/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [72, 5, 94, 35, 41, 31], ⟨69, true, (104123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 6, 95, 36, 92, 5, 77], ⟨169, true, (16547/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [74, 36, 15, 45, 74], ⟨37, false, (50631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 37, 16, 46, 94, 7, 79], ⟨179, true, (237783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 85, 97, 39, 23, 51, 78], ⟨678, true, (27463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [75, 8, 4, 40, 44, 37, 83], ⟨456, true, (236409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [76, 86, 16, 49, 48, 33], ⟨357, true, (127851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [77, 87, 17, 50, 19, 36, 37], ⟨578, true, (18159/100000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (18159/100000)⟩, ⟨357, true, (127851/1000000)⟩, ⟨456, true, (236409/1000000)⟩, ⟨678, true, (27463/250000)⟩, ⟨179, true, (237783/1000000)⟩, ⟨37, false, (50631/125000)⟩, ⟨169, true, (16547/125000)⟩, ⟨69, true, (104123/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [77, 2, 102, 104, 48, 22], ⟨26, true, (95391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [78, 3, 103, 105, 79, 92, 36], ⟨369, false, (16357/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [77, 33, 100, 104, 22, 29], ⟨68, true, (22623/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [78, 34, 101, 105, 110, 20, 55], ⟨236, true, (16907/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [79, 35, 102, 106, 9, 5], ⟨367, false, (111309/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [80, 36, 103, 107, 79, 24], ⟨568, false, (598777/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [81, 37, 104, 108, 79, 44, 59], ⟨689, false, (283729/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 7, 34, 28, 81], ⟨78, false, (351987/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, false, (351987/1000000)⟩, ⟨689, false, (283729/500000)⟩, ⟨568, false, (598777/1000000)⟩, ⟨367, false, (111309/500000)⟩, ⟨236, true, (16907/100000)⟩, ⟨68, true, (22623/125000)⟩, ⟨369, false, (16357/31250)⟩, ⟨26, true, (95391/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 97, 102, 4, 44, 43, 92], ⟨569, true, (11083/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 72, 103, 24, 106, 101, 50], ⟨368, true, (106327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [81, 39, 24, 106, 107, 102, 51], ⟨378, true, (24311/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [80, 40, 36, 34, 46, 97, 95], ⟨579, true, (53493/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [10, 42, 100, 66, 104, 57, 20], ⟨478, true, (19277/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [73, 16, 0, 98, 61, 12, 57], ⟨27, true, (143959/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [74, 17, 1, 99, 82, 23], ⟨378, false, (111451/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [9, 18, 15, 46, 53, 8], ⟨789, false, (291459/1000000)⟩⟩]
def state29 : List Endpoint := [⟨789, false, (291459/1000000)⟩, ⟨378, false, (111451/500000)⟩, ⟨27, true, (143959/1000000)⟩, ⟨478, true, (19277/125000)⟩, ⟨579, true, (53493/500000)⟩, ⟨378, true, (24311/250000)⟩, ⟨368, true, (106327/1000000)⟩, ⟨569, true, (11083/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨789, false, (291459/1000000)⟩, ⟨378, false, (111451/500000)⟩, ⟨27, true, (143959/1000000)⟩, ⟨478, true, (19277/125000)⟩, ⟨579, true, (53493/500000)⟩, ⟨378, true, (24311/250000)⟩, ⟨368, true, (106327/1000000)⟩, ⟨569, true, (11083/100000)⟩, ⟨78, false, (351987/1000000)⟩, ⟨689, false, (283729/500000)⟩, ⟨367, false, (111309/500000)⟩, ⟨236, true, (16907/100000)⟩, ⟨68, true, (22623/125000)⟩, ⟨369, false, (16357/31250)⟩, ⟨26, true, (95391/1000000)⟩, ⟨578, true, (18159/100000)⟩, ⟨357, true, (127851/1000000)⟩, ⟨456, true, (236409/1000000)⟩, ⟨678, true, (27463/250000)⟩, ⟨179, true, (237783/1000000)⟩, ⟨169, true, (16547/125000)⟩, ⟨69, true, (104123/1000000)⟩, ⟨279, true, (33093/250000)⟩, ⟨369, true, (361937/1000000)⟩, ⟨239, true, (80721/200000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨347, true, (141717/1000000)⟩, ⟨137, true, (2913/20000)⟩, ⟨168, true, (109729/1000000)⟩, ⟨78, true, (205411/1000000)⟩, ⟨157, true, (128001/500000)⟩, ⟨679, true, (13691/100000)⟩, ⟨789, true, (137633/1000000)⟩, ⟨479, true, (21451/125000)⟩, ⟨256, true, (63997/500000)⟩, ⟨358, true, (10481/100000)⟩, ⟨59, true, (60157/500000)⟩, ⟨36, true, (1189/6250)⟩, ⟨123, true, (174257/500000)⟩, ⟨39, true, (731877/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨57, false, (119537100643/250000000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (147826484677/250000000000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 32, 37, 39, 41, 42, 43, 44, 46, 48, 49, 50, 53, 55, 59, 62, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [44, 32, 19, 62, 38, 77, 24], ⟨237, true, (93/500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [45, 33, 20, 63, 70, 7, 24], ⟨367, true, (26783/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 34, 33, 20, 39, 87, 41], ⟨37, true, (62723/250000)⟩⟩, ⟨.polynomial 52, [81, 1], ⟨35, true, (146753/200000)⟩⟩, ⟨.polynomial 53, [82, 2], ⟨39, true, (146753/200000)⟩⟩, ⟨.polynomial 55, [83, 23], ⟨89, true, (354851/500000)⟩⟩, ⟨.polynomial 56, [8, 89, 82], ⟨24, true, (329959/1000000)⟩⟩, ⟨.polynomial 83, [21, 89, 41], ⟨25, true, (63277/200000)⟩⟩]
def state30 : List Endpoint := [⟨25, true, (63277/200000)⟩, ⟨24, true, (329959/1000000)⟩, ⟨89, true, (354851/500000)⟩, ⟨39, true, (146753/200000)⟩, ⟨35, true, (146753/200000)⟩, ⟨37, true, (62723/250000)⟩, ⟨367, true, (26783/200000)⟩, ⟨237, true, (93/500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 99, [66, 5, 76], ⟨79, false, (123133/250000)⟩⟩, ⟨.polynomial 0, [93, 91, 26], ⟨45, true, (422409/1000000)⟩⟩, ⟨.polynomial 85, [35, 39, 25], ⟨58, true, (364477/500000)⟩⟩, ⟨.polynomial 100, [92, 23, 39], ⟨18, true, (383713/1000000)⟩⟩, ⟨.polynomial 58, [90, 33, 43], ⟨79, true, (334033/1000000)⟩⟩, ⟨.polynomial 59, [12, 88, 29], ⟨235, true, (406851/1000000)⟩⟩, ⟨.polynomial 60, [25, 88, 83], ⟨123, true, (35507/100000)⟩⟩, ⟨.polynomial 101, [91, 37, 48], ⟨249, true, (19849/50000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (19849/50000)⟩, ⟨123, true, (35507/100000)⟩, ⟨235, true, (406851/1000000)⟩, ⟨79, true, (334033/1000000)⟩, ⟨18, true, (383713/1000000)⟩, ⟨58, true, (364477/500000)⟩, ⟨45, true, (422409/1000000)⟩, ⟨79, false, (123133/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [90, 89, 36], ⟨129, true, (39797/125000)⟩⟩, ⟨.polynomial 62, [44, 85, 36], ⟨139, true, (476433/1000000)⟩⟩, ⟨.polynomial 63, [83, 21, 36], ⟨468, true, (89267/250000)⟩⟩, ⟨.polynomial 64, [49, 34, 81], ⟨158, true, (16581/31250)⟩⟩, ⟨.polynomial 102, [107, 9, 12, 105, 80], ⟨28, true, (59061/500000)⟩⟩, ⟨.polynomial 86, [14, 103, 13, 105, 78], ⟨26, true, (95861/1000000)⟩⟩, ⟨.polynomial 65, [18, 100, 19, 104, 77], ⟨36, true, (47879/250000)⟩⟩, ⟨.polynomial 66, [0, 59, 18, 105, 83], ⟨69, true, (209/2000)⟩⟩]
def state32 : List Endpoint := [⟨69, true, (209/2000)⟩, ⟨36, true, (47879/250000)⟩, ⟨26, true, (95861/1000000)⟩, ⟨28, true, (59061/500000)⟩, ⟨158, true, (16581/31250)⟩, ⟨468, true, (89267/250000)⟩, ⟨139, true, (476433/1000000)⟩, ⟨129, true, (39797/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 103, [21, 0, 19, 102, 15], ⟨36, true, (191781/1000000)⟩⟩, ⟨.polynomial 67, [107, 54, 14, 103, 80], ⟨68, true, (90867/500000)⟩⟩, ⟨.polynomial 5, [111, 97, 21, 98, 87], ⟨389, true, (30861/250000)⟩⟩, ⟨.polynomial 88, [23, 94, 17, 62, 81], ⟨345, true, (32127/250000)⟩⟩, ⟨.polynomial 89, [18, 92, 69, 94, 75], ⟨59, true, (60979/500000)⟩⟩, ⟨.polynomial 70, [96, 93, 95, 9, 76], ⟨589, true, (133191/1000000)⟩⟩, ⟨.polynomial 11, [115, 97, 19, 102, 86], ⟨358, true, (53179/500000)⟩⟩, ⟨.polynomial 104, [116, 93, 19, 36, 39], ⟨138, true, (135561/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (135561/1000000)⟩, ⟨358, true, (53179/500000)⟩, ⟨589, true, (133191/1000000)⟩, ⟨59, true, (60979/500000)⟩, ⟨345, true, (32127/250000)⟩, ⟨389, true, (30861/250000)⟩, ⟨68, true, (90867/500000)⟩, ⟨36, true, (191781/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 14, [16, 96, 15, 98, 77], ⟨259, true, (15279/100000)⟩⟩, ⟨.polynomial 90, [104, 97, 15, 99, 78], ⟨359, true, (40373/250000)⟩⟩, ⟨.polynomial 71, [41, 121, 107, 30, 1, 9, 92], ⟨256, true, (128941/1000000)⟩⟩, ⟨.polynomial 72, [110, 30, 39, 122, 2, 32, 95], ⟨279, true, (133397/1000000)⟩⟩, ⟨.polynomial 91, [62, 7, 104, 26, 107, 61, 96], ⟨479, true, (174239/1000000)⟩⟩, ⟨.polynomial 16, [99, 33, 42, 78, 5, 62, 91], ⟨137, true, (147391/1000000)⟩⟩, ⟨.polynomial 18, [43, 9, 11, 63, 106, 27, 98], ⟨789, true, (139511/1000000)⟩⟩, ⟨.polynomial 24, [121, 1, 117, 109, 64, 108, 98], ⟨567, true, (78247/500000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (78247/500000)⟩, ⟨789, true, (139511/1000000)⟩, ⟨137, true, (147391/1000000)⟩, ⟨479, true, (174239/1000000)⟩, ⟨279, true, (133397/1000000)⟩, ⟨256, true, (128941/1000000)⟩, ⟨359, true, (40373/250000)⟩, ⟨259, true, (15279/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨567, true, (78247/500000)⟩, ⟨789, true, (139511/1000000)⟩, ⟨137, true, (147391/1000000)⟩, ⟨479, true, (174239/1000000)⟩, ⟨279, true, (133397/1000000)⟩, ⟨256, true, (128941/1000000)⟩, ⟨359, true, (40373/250000)⟩, ⟨259, true, (15279/100000)⟩, ⟨138, true, (135561/1000000)⟩, ⟨358, true, (53179/500000)⟩, ⟨589, true, (133191/1000000)⟩, ⟨59, true, (60979/500000)⟩, ⟨345, true, (32127/250000)⟩, ⟨389, true, (30861/250000)⟩, ⟨68, true, (90867/500000)⟩, ⟨36, true, (191781/1000000)⟩, ⟨69, true, (209/2000)⟩, ⟨26, true, (95861/1000000)⟩, ⟨28, true, (59061/500000)⟩, ⟨468, true, (89267/250000)⟩, ⟨139, true, (476433/1000000)⟩, ⟨123, true, (35507/100000)⟩, ⟨235, true, (406851/1000000)⟩, ⟨79, true, (334033/1000000)⟩, ⟨58, true, (364477/500000)⟩, ⟨45, true, (422409/1000000)⟩, ⟨79, false, (123133/250000)⟩, ⟨25, true, (63277/200000)⟩, ⟨24, true, (329959/1000000)⟩, ⟨89, true, (354851/500000)⟩, ⟨39, true, (146753/200000)⟩, ⟨35, true, (146753/200000)⟩, ⟨37, true, (62723/250000)⟩, ⟨367, true, (26783/200000)⟩, ⟨237, true, (93/500)⟩, ⟨789, false, (291459/1000000)⟩, ⟨378, false, (111451/500000)⟩, ⟨378, true, (24311/250000)⟩, ⟨368, true, (106327/1000000)⟩, ⟨689, false, (283729/500000)⟩, ⟨367, false, (111309/500000)⟩, ⟨369, false, (16357/31250)⟩, ⟨578, true, (18159/100000)⟩, ⟨678, true, (27463/250000)⟩, ⟨179, true, (237783/1000000)⟩, ⟨169, true, (16547/125000)⟩, ⟨468, false, (56671/100000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨129, false, (615216759133/1100000000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 49, 50, 53, 55, 58, 59, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [82, 20, 23, 74, 16, 2, 64], ⟨679, true, (141351/1000000)⟩⟩, ⟨.polynomial 105, [25, 74, 11, 33, 12, 38, 60], ⟨357, true, (129143/1000000)⟩⟩, ⟨.polynomial 26, [50, 75, 86, 77, 89, 22, 65], ⟨147, true, (37441/200000)⟩⟩, ⟨.polynomial 73, [85, 16, 46, 33, 17, 76, 44], ⟨78, true, (208219/1000000)⟩⟩, ⟨.polynomial 93, [93, 49, 17, 89, 33, 78, 67], ⟨168, true, (110337/1000000)⟩⟩, ⟨.polynomial 94, [94, 49, 18, 89, 35, 72, 64], ⟨137, true, (18457/125000)⟩⟩, ⟨.polynomial 76, [97, 6, 28, 88, 33, 39, 71], ⟨267, true, (108481/1000000)⟩⟩, ⟨.polynomial 95, [10, 45, 80, 26, 82, 50, 46], ⟨347, true, (72653/500000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (72653/500000)⟩, ⟨267, true, (108481/1000000)⟩, ⟨137, true, (18457/125000)⟩, ⟨168, true, (110337/1000000)⟩, ⟨78, true, (208219/1000000)⟩, ⟨147, true, (37441/200000)⟩, ⟨357, true, (129143/1000000)⟩, ⟨679, true, (141351/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [25, 94, 13], ⟨25, true, (158901/500000)⟩⟩, ⟨.polynomial 39, [95, 91, 9], ⟨57, true, (171247/500000)⟩⟩, ⟨.polynomial 77, [0, 6, 52], ⟨58, true, (732303/1000000)⟩⟩, ⟨.polynomial 77, [1, 71, 7], ⟨578, false, (324817/1000000)⟩⟩, ⟨.polynomial 78, [94, 28, 11], ⟨79, true, (338851/1000000)⟩⟩, ⟨.polynomial 79, [47, 17, 86], ⟨239, true, (412397/1000000)⟩⟩, ⟨.polynomial 96, [94, 7, 84], ⟨246, true, (294481/1000000)⟩⟩, ⟨.polynomial 80, [93, 8, 83], ⟨127, true, (294481/1000000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (294481/1000000)⟩, ⟨246, true, (294481/1000000)⟩, ⟨239, true, (412397/1000000)⟩, ⟨79, true, (338851/1000000)⟩, ⟨578, false, (324817/1000000)⟩, ⟨58, true, (732303/1000000)⟩, ⟨57, true, (171247/500000)⟩, ⟨25, true, (158901/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [14, 49, 16], ⟨356, true, (13111/31250)⟩⟩, ⟨.polynomial 43, [11, 90, 61], ⟨139, true, (478439/1000000)⟩⟩, ⟨.polynomial 81, [51, 91, 17], ⟨369, true, (184133/500000)⟩⟩, ⟨.polynomial 97, [3, 75], ⟨279, true, (33371/250000)⟩⟩, ⟨.polynomial 98, [60, 56], ⟨368, false, (142319/500000)⟩⟩, ⟨.polynomial 82, [40, 60], ⟨489, true, (79501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [87, 5, 108, 37, 52, 33], ⟨69, true, (52449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 6, 109, 38, 106, 5, 92], ⟨169, true, (33509/250000)⟩⟩]
def state37 : List Endpoint := [⟨169, true, (33509/250000)⟩, ⟨69, true, (52449/500000)⟩, ⟨489, true, (79501/500000)⟩, ⟨368, false, (142319/500000)⟩, ⟨279, true, (33371/250000)⟩, ⟨369, true, (184133/500000)⟩, ⟨139, true, (478439/1000000)⟩, ⟨356, true, (13111/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [89, 22, 14, 56, 89], ⟨37, false, (401871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [90, 23, 15, 57, 88, 31], ⟨379, false, (110923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 24, 16, 58, 109, 8, 95], ⟨179, true, (122063/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 101, 112, 42, 23, 64, 94], ⟨678, true, (1103/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [91, 9, 5, 43, 53, 40, 99], ⟨456, true, (242487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [92, 102, 16, 61, 94, 40], ⟨57, false, (477787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [93, 103, 17, 62, 61, 36], ⟨357, true, (65013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [94, 104, 18, 63, 20, 40, 41], ⟨578, true, (46001/250000)⟩⟩]
def state38 : List Endpoint := [⟨578, true, (46001/250000)⟩, ⟨357, true, (65013/500000)⟩, ⟨57, false, (477787/1000000)⟩, ⟨456, true, (242487/1000000)⟩, ⟨678, true, (1103/10000)⟩, ⟨179, true, (122063/500000)⟩, ⟨379, false, (110923/500000)⟩, ⟨37, false, (401871/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨578, true, (46001/250000)⟩, ⟨357, true, (65013/500000)⟩, ⟨57, false, (477787/1000000)⟩, ⟨456, true, (242487/1000000)⟩, ⟨678, true, (1103/10000)⟩, ⟨179, true, (122063/500000)⟩, ⟨379, false, (110923/500000)⟩, ⟨37, false, (401871/1000000)⟩, ⟨169, true, (33509/250000)⟩, ⟨69, true, (52449/500000)⟩, ⟨489, true, (79501/500000)⟩, ⟨368, false, (142319/500000)⟩, ⟨279, true, (33371/250000)⟩, ⟨369, true, (184133/500000)⟩, ⟨127, true, (294481/1000000)⟩, ⟨246, true, (294481/1000000)⟩, ⟨239, true, (412397/1000000)⟩, ⟨578, false, (324817/1000000)⟩, ⟨58, true, (732303/1000000)⟩, ⟨57, true, (171247/500000)⟩, ⟨25, true, (158901/500000)⟩, ⟨347, true, (72653/500000)⟩, ⟨137, true, (18457/125000)⟩, ⟨168, true, (110337/1000000)⟩, ⟨78, true, (208219/1000000)⟩, ⟨147, true, (37441/200000)⟩, ⟨679, true, (141351/1000000)⟩, ⟨567, true, (78247/500000)⟩, ⟨789, true, (139511/1000000)⟩, ⟨479, true, (174239/1000000)⟩, ⟨256, true, (128941/1000000)⟩, ⟨359, true, (40373/250000)⟩, ⟨259, true, (15279/100000)⟩, ⟨138, true, (135561/1000000)⟩, ⟨358, true, (53179/500000)⟩, ⟨589, true, (133191/1000000)⟩, ⟨59, true, (60979/500000)⟩, ⟨28, true, (59061/500000)⟩, ⟨468, true, (89267/250000)⟩, ⟨123, true, (35507/100000)⟩, ⟨79, false, (123133/250000)⟩, ⟨24, true, (329959/1000000)⟩, ⟨39, true, (146753/200000)⟩, ⟨37, true, (62723/250000)⟩, ⟨367, true, (26783/200000)⟩, ⟨237, true, (93/500)⟩, ⟨789, false, (291459/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 50, 51, 53, 58, 60, 62, 64, 65, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [62, 3, 86, 88, 41, 20], ⟨26, true, (96071/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 28, 83, 87, 19, 25], ⟨68, true, (18307/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [4, 29, 84, 88, 9, 3], ⟨367, false, (55029/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 30, 85, 89, 66, 34, 9], ⟨369, false, (130639/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [6, 31, 86, 90, 64, 21], ⟨568, false, (149479/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [7, 32, 87, 91, 64, 40, 51], ⟨689, false, (70687/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 6, 30, 25, 66], ⟨78, false, (43629/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [47, 33, 16, 89, 50, 49], ⟨36, true, (191983/1000000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (191983/1000000)⟩, ⟨78, false, (43629/125000)⟩, ⟨689, false, (70687/125000)⟩, ⟨568, false, (149479/250000)⟩, ⟨369, false, (130639/250000)⟩, ⟨367, false, (55029/250000)⟩, ⟨68, true, (18307/100000)⟩, ⟨26, true, (96071/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [48, 34, 17, 90, 99, 53, 24], ⟨236, true, (34623/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 83, 87, 0, 41, 40, 78], ⟨569, true, (111577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 60, 88, 25, 91, 86, 43], ⟨368, true, (107579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 36, 25, 91, 92, 87, 44], ⟨378, true, (24401/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 37, 34, 33, 43, 83, 81], ⟨579, true, (21583/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [9, 39, 86, 57, 89, 51, 23], ⟨478, true, (15691/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [61, 18, 0, 84, 55, 13, 51], ⟨27, true, (145211/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [62, 19, 1, 85, 70, 26], ⟨378, false, (108791/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, false, (108791/500000)⟩, ⟨27, true, (145211/1000000)⟩, ⟨478, true, (15691/100000)⟩, ⟨579, true, (21583/200000)⟩, ⟨378, true, (24401/250000)⟩, ⟨368, true, (107579/1000000)⟩, ⟨569, true, (111577/1000000)⟩, ⟨236, true, (34623/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [11, 20, 16, 43, 51, 10], ⟨789, false, (144299/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [68, 45, 22, 84, 56, 98, 33], ⟨237, true, (47303/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [69, 46, 23, 85, 92, 7, 31], ⟨367, true, (16917/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [13, 47, 45, 23, 11, 108, 61], ⟨37, true, (63231/250000)⟩⟩, ⟨.polynomial 52, [102, 1], ⟨35, true, (367593/500000)⟩⟩, ⟨.polynomial 53, [103, 2], ⟨39, true, (367593/500000)⟩⟩, ⟨.polynomial 56, [7, 109, 102], ⟨24, true, (331211/1000000)⟩⟩, ⟨.polynomial 83, [22, 109, 53], ⟨25, true, (79503/250000)⟩⟩]
def state41 : List Endpoint := [⟨25, true, (79503/250000)⟩, ⟨24, true, (331211/1000000)⟩, ⟨39, true, (367593/500000)⟩, ⟨35, true, (367593/500000)⟩, ⟨37, true, (63231/250000)⟩, ⟨367, true, (16917/125000)⟩, ⟨237, true, (47303/250000)⟩, ⟨789, false, (144299/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 99, [87, 4, 97], ⟨79, false, (981/2000)⟩⟩, ⟨.polynomial 0, [113, 111, 28], ⟨45, true, (428487/1000000)⟩⟩, ⟨.polynomial 85, [45, 50, 26], ⟨58, true, (734717/1000000)⟩⟩, ⟨.polynomial 100, [112, 25, 50], ⟨18, true, (386407/1000000)⟩⟩, ⟨.polynomial 58, [110, 37, 54], ⟨79, true, (339249/1000000)⟩⟩, ⟨.polynomial 59, [11, 108, 30], ⟨235, true, (206119/500000)⟩⟩, ⟨.polynomial 60, [21, 108, 104], ⟨123, true, (71823/200000)⟩⟩, ⟨.polynomial 101, [111, 43, 60], ⟨249, true, (400723/1000000)⟩⟩]
def state42 : List Endpoint := [⟨249, true, (400723/1000000)⟩, ⟨123, true, (71823/200000)⟩, ⟨235, true, (206119/500000)⟩, ⟨79, true, (339249/1000000)⟩, ⟨18, true, (386407/1000000)⟩, ⟨58, true, (734717/1000000)⟩, ⟨45, true, (428487/1000000)⟩, ⟨79, false, (981/2000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨249, true, (400723/1000000)⟩, ⟨123, true, (71823/200000)⟩, ⟨235, true, (206119/500000)⟩, ⟨79, true, (339249/1000000)⟩, ⟨18, true, (386407/1000000)⟩, ⟨58, true, (734717/1000000)⟩, ⟨45, true, (428487/1000000)⟩, ⟨79, false, (981/2000)⟩, ⟨25, true, (79503/250000)⟩, ⟨24, true, (331211/1000000)⟩, ⟨39, true, (367593/500000)⟩, ⟨35, true, (367593/500000)⟩, ⟨37, true, (63231/250000)⟩, ⟨367, true, (16917/125000)⟩, ⟨237, true, (47303/250000)⟩, ⟨789, false, (144299/500000)⟩, ⟨378, false, (108791/500000)⟩, ⟨478, true, (15691/100000)⟩, ⟨579, true, (21583/200000)⟩, ⟨378, true, (24401/250000)⟩, ⟨368, true, (107579/1000000)⟩, ⟨569, true, (111577/1000000)⟩, ⟨78, false, (43629/125000)⟩, ⟨689, false, (70687/125000)⟩, ⟨369, false, (130639/250000)⟩, ⟨367, false, (55029/250000)⟩, ⟨578, true, (46001/250000)⟩, ⟨57, false, (477787/1000000)⟩, ⟨678, true, (1103/10000)⟩, ⟨179, true, (122063/500000)⟩, ⟨169, true, (33509/250000)⟩, ⟨489, true, (79501/500000)⟩, ⟨57, true, (171247/500000)⟩, ⟨347, true, (72653/500000)⟩, ⟨137, true, (18457/125000)⟩, ⟨78, true, (208219/1000000)⟩, ⟨789, true, (139511/1000000)⟩, ⟨358, true, (53179/500000)⟩, ⟨59, true, (60979/500000)⟩, ⟨468, false, (56671/100000)⟩, ⟨15, true, (29719/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 28, 29, 32, 34, 36, 37, 40, 42, 51, 53, 54, 56, 60, 66, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 61, [70, 69, 30], ⟨129, true, (80009/250000)⟩⟩, ⟨.polynomial 62, [35, 66, 30], ⟨139, true, (242391/500000)⟩⟩, ⟨.polynomial 63, [64, 19, 30], ⟨468, true, (36021/100000)⟩⟩, ⟨.polynomial 106, [62, 32, 39], ⟨189, true, (476637/1000000)⟩⟩, ⟨.polynomial 86, [13, 82, 12, 84, 58], ⟨26, true, (3009/31250)⟩⟩, ⟨.polynomial 65, [16, 79, 17, 83, 32], ⟨36, true, (192333/1000000)⟩⟩, ⟨.polynomial 66, [0, 44, 16, 84, 63], ⟨69, true, (52563/500000)⟩⟩, ⟨.polynomial 103, [19, 0, 17, 81, 14], ⟨36, true, (121/625)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (121/625)⟩, ⟨69, true, (52563/500000)⟩, ⟨36, true, (192333/1000000)⟩, ⟨26, true, (3009/31250)⟩, ⟨189, true, (476637/1000000)⟩, ⟨468, true, (36021/100000)⟩, ⟨139, true, (242391/500000)⟩, ⟨129, true, (80009/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [86, 43, 13, 82, 35], ⟨68, true, (9177/50000)⟩⟩, ⟨.polynomial 5, [90, 76, 19, 77, 67], ⟨389, true, (15451/125000)⟩⟩, ⟨.polynomial 88, [21, 74, 16, 47, 62], ⟨345, true, (4067/31250)⟩⟩, ⟨.polynomial 89, [17, 72, 51, 74, 57], ⟨59, true, (123257/1000000)⟩⟩, ⟨.polynomial 107, [44, 40, 86, 38, 34], ⟨567, true, (157261/1000000)⟩⟩, ⟨.polynomial 108, [87, 49, 16, 41, 35], ⟨679, true, (144381/1000000)⟩⟩, ⟨.polynomial 11, [95, 78, 19, 82, 67], ⟨358, true, (107087/1000000)⟩⟩, ⟨.polynomial 104, [96, 74, 19, 34, 37], ⟨138, true, (68929/500000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (68929/500000)⟩, ⟨358, true, (107087/1000000)⟩, ⟨679, true, (144381/1000000)⟩, ⟨567, true, (157261/1000000)⟩, ⟨59, true, (123257/1000000)⟩, ⟨345, true, (4067/31250)⟩, ⟨389, true, (15451/125000)⟩, ⟨68, true, (9177/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [16, 77, 15, 79, 60], ⟨259, true, (19243/125000)⟩⟩, ⟨.polynomial 90, [84, 78, 15, 80, 61], ⟨359, true, (6531/40000)⟩⟩, ⟨.polynomial 109, [81, 14, 49, 79, 62], ⟨589, true, (33941/250000)⟩⟩, ⟨.polynomial 71, [40, 102, 88, 30, 2, 11, 74], ⟨256, true, (129781/1000000)⟩⟩, ⟨.polynomial 72, [91, 30, 38, 103, 3, 32, 77], ⟨279, true, (134337/1000000)⟩⟩, ⟨.polynomial 91, [54, 9, 86, 27, 88, 53, 78], ⟨479, true, (5493/31250)⟩⟩, ⟨.polynomial 110, [88, 27, 42, 62, 6, 100, 79], ⟨168, true, (111201/1000000)⟩⟩, ⟨.polynomial 18, [42, 11, 13, 55, 88, 28, 80], ⟨789, true, (140461/1000000)⟩⟩]
def state45 : List Endpoint := [⟨789, true, (140461/1000000)⟩, ⟨168, true, (111201/1000000)⟩, ⟨479, true, (5493/31250)⟩, ⟨279, true, (134337/1000000)⟩, ⟨256, true, (129781/1000000)⟩, ⟨589, true, (33941/250000)⟩, ⟨359, true, (6531/40000)⟩, ⟨259, true, (19243/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 105, [29, 89, 5, 36, 12, 43, 75], ⟨357, true, (131003/1000000)⟩⟩, ⟨.polynomial 26, [66, 90, 101, 92, 104, 23, 80], ⟨147, true, (188133/1000000)⟩⟩, ⟨.polynomial 73, [100, 16, 54, 36, 17, 91, 50], ⟨78, true, (41969/200000)⟩⟩, ⟨.polynomial 94, [108, 56, 17, 103, 37, 86, 78], ⟨137, true, (14867/100000)⟩⟩, ⟨.polynomial 76, [111, 15, 30, 102, 36, 41, 85], ⟨267, true, (109903/1000000)⟩⟩, ⟨.polynomial 95, [7, 49, 94, 26, 96, 57, 52], ⟨347, true, (73613/500000)⟩⟩, ⟨.polynomial 35, [25, 108, 10], ⟨25, true, (319069/1000000)⟩⟩, ⟨.polynomial 39, [109, 105, 18], ⟨57, true, (343261/1000000)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (343261/1000000)⟩, ⟨25, true, (319069/1000000)⟩, ⟨347, true, (73613/500000)⟩, ⟨267, true, (109903/1000000)⟩, ⟨137, true, (14867/100000)⟩, ⟨78, true, (41969/200000)⟩, ⟨147, true, (188133/1000000)⟩, ⟨357, true, (131003/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 77, [0, 5, 58], ⟨58, true, (73711/100000)⟩⟩, ⟨.polynomial 77, [1, 85, 6], ⟨578, false, (40303/125000)⟩⟩, ⟨.polynomial 78, [108, 27, 20], ⟨79, true, (342507/1000000)⟩⟩, ⟨.polynomial 79, [49, 14, 100], ⟨239, true, (416549/1000000)⟩⟩, ⟨.polynomial 96, [108, 7, 98], ⟨246, true, (295903/1000000)⟩⟩, ⟨.polynomial 111, [109, 16, 15], ⟨249, true, (403113/1000000)⟩⟩, ⟨.polynomial 80, [108, 9, 98], ⟨127, true, (295903/1000000)⟩⟩, ⟨.polynomial 42, [14, 52, 26], ⟨356, true, (1059/2500)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (1059/2500)⟩, ⟨127, true, (295903/1000000)⟩, ⟨249, true, (403113/1000000)⟩, ⟨246, true, (295903/1000000)⟩, ⟨239, true, (416549/1000000)⟩, ⟨79, true, (342507/1000000)⟩, ⟨578, false, (40303/125000)⟩, ⟨58, true, (73711/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨356, true, (1059/2500)⟩, ⟨127, true, (295903/1000000)⟩, ⟨249, true, (403113/1000000)⟩, ⟨246, true, (295903/1000000)⟩, ⟨239, true, (416549/1000000)⟩, ⟨79, true, (342507/1000000)⟩, ⟨578, false, (40303/125000)⟩, ⟨58, true, (73711/100000)⟩, ⟨57, true, (343261/1000000)⟩, ⟨25, true, (319069/1000000)⟩, ⟨347, true, (73613/500000)⟩, ⟨137, true, (14867/100000)⟩, ⟨78, true, (41969/200000)⟩, ⟨147, true, (188133/1000000)⟩, ⟨357, true, (131003/1000000)⟩, ⟨789, true, (140461/1000000)⟩, ⟨168, true, (111201/1000000)⟩, ⟨256, true, (129781/1000000)⟩, ⟨589, true, (33941/250000)⟩, ⟨359, true, (6531/40000)⟩, ⟨259, true, (19243/125000)⟩, ⟨138, true, (68929/500000)⟩, ⟨358, true, (107087/1000000)⟩, ⟨679, true, (144381/1000000)⟩, ⟨567, true, (157261/1000000)⟩, ⟨59, true, (123257/1000000)⟩, ⟨345, true, (4067/31250)⟩, ⟨36, true, (121/625)⟩, ⟨468, true, (36021/100000)⟩, ⟨123, true, (71823/200000)⟩, ⟨45, true, (428487/1000000)⟩, ⟨79, false, (981/2000)⟩, ⟨24, true, (331211/1000000)⟩, ⟨39, true, (367593/500000)⟩, ⟨35, true, (367593/500000)⟩, ⟨37, true, (63231/250000)⟩, ⟨367, true, (16917/125000)⟩, ⟨237, true, (47303/250000)⟩, ⟨789, false, (144299/500000)⟩, ⟨378, false, (108791/500000)⟩, ⟨378, true, (24401/250000)⟩, ⟨689, false, (70687/125000)⟩, ⟨367, false, (55029/250000)⟩, ⟨578, true, (46001/250000)⟩, ⟨57, false, (477787/1000000)⟩, ⟨678, true, (1103/10000)⟩, ⟨179, true, (122063/500000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 37, 41, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 59, 63, 65, 66, 67, 68, 69, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [11, 72, 46], ⟨139, true, (121449/250000)⟩⟩, ⟨.polynomial 81, [37, 73, 24], ⟨369, true, (372717/1000000)⟩⟩, ⟨.polynomial 112, [26, 45, 47], ⟨568, true, (90313/200000)⟩⟩, ⟨.polynomial 48, [86, 47], ⟨15, true, (74347/500000)⟩⟩, ⟨.polynomial 98, [46, 43], ⟨368, false, (13979/50000)⟩⟩, ⟨.polynomial 82, [33, 46], ⟨489, true, (40273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [70, 6, 91, 33, 39, 31], ⟨69, true, (105591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 7, 92, 34, 89, 6, 75], ⟨169, true, (134819/1000000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (134819/1000000)⟩, ⟨69, true, (105591/1000000)⟩, ⟨489, true, (40273/250000)⟩, ⟨368, false, (13979/50000)⟩, ⟨15, true, (74347/500000)⟩, ⟨568, true, (90313/200000)⟩, ⟨369, true, (372717/1000000)⟩, ⟨139, true, (121449/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [72, 22, 16, 43, 72], ⟨37, false, (99811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [73, 23, 17, 44, 71, 28], ⟨379, false, (218273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 24, 18, 45, 92, 9, 78], ⟨179, true, (61839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 84, 95, 38, 23, 51, 77], ⟨678, true, (110587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [74, 10, 5, 39, 42, 38, 82], ⟨456, true, (15449/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [75, 85, 18, 48, 77, 38], ⟨57, false, (14843/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [76, 86, 19, 49, 48, 33], ⟨357, true, (32779/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [77, 87, 20, 50, 22, 37, 33], ⟨578, true, (185809/1000000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (185809/1000000)⟩, ⟨357, true, (32779/250000)⟩, ⟨57, false, (14843/31250)⟩, ⟨456, true, (15449/62500)⟩, ⟨678, true, (110587/1000000)⟩, ⟨179, true, (61839/250000)⟩, ⟨379, false, (218273/1000000)⟩, ⟨37, false, (99811/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [77, 3, 101, 103, 48, 25], ⟨26, true, (19289/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 41, 98, 102, 24, 29], ⟨68, true, (185413/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [4, 42, 99, 103, 9, 3], ⟨367, false, (217229/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 43, 100, 104, 81, 38, 9], ⟨369, false, (10393/20000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [6, 44, 101, 105, 79, 26], ⟨568, false, (148951/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [7, 45, 102, 106, 79, 39, 59], ⟨689, false, (562597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [81, 19, 4, 107, 86, 44], ⟨356, false, (146091/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [82, 7, 35, 31, 82], ⟨78, false, (17323/50000)⟩⟩]
def state50 : List Endpoint := [⟨78, false, (17323/50000)⟩, ⟨356, false, (146091/250000)⟩, ⟨689, false, (562597/1000000)⟩, ⟨568, false, (148951/250000)⟩, ⟨369, false, (10393/20000)⟩, ⟨367, false, (217229/1000000)⟩, ⟨68, true, (185413/1000000)⟩, ⟨26, true, (19289/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [55, 47, 17, 105, 59, 57], ⟨36, true, (2423/12500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [56, 48, 18, 106, 115, 62, 29], ⟨236, true, (175057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [83, 99, 103, 0, 46, 45, 94], ⟨569, true, (56001/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 76, 104, 30, 107, 102, 48], ⟨368, true, (2711/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [84, 41, 29, 107, 108, 103, 49], ⟨378, true, (24463/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [84, 42, 40, 39, 48, 99, 97], ⟨579, true, (108379/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [7, 54, 66, 15, 120, 39, 13], ⟨27, true, (146129/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 54, 103, 67, 106, 59, 25], ⟨478, true, (31711/200000)⟩⟩]
def state51 : List Endpoint := [⟨478, true, (31711/200000)⟩, ⟨27, true, (146129/1000000)⟩, ⟨579, true, (108379/1000000)⟩, ⟨378, true, (24463/250000)⟩, ⟨368, true, (2711/25000)⟩, ⟨569, true, (56001/500000)⟩, ⟨236, true, (175057/1000000)⟩, ⟨36, true, (2423/12500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨478, true, (31711/200000)⟩, ⟨27, true, (146129/1000000)⟩, ⟨579, true, (108379/1000000)⟩, ⟨378, true, (24463/250000)⟩, ⟨368, true, (2711/25000)⟩, ⟨569, true, (56001/500000)⟩, ⟨236, true, (175057/1000000)⟩, ⟨36, true, (2423/12500)⟩, ⟨78, false, (17323/50000)⟩, ⟨689, false, (562597/1000000)⟩, ⟨568, false, (148951/250000)⟩, ⟨369, false, (10393/20000)⟩, ⟨367, false, (217229/1000000)⟩, ⟨68, true, (185413/1000000)⟩, ⟨26, true, (19289/200000)⟩, ⟨578, true, (185809/1000000)⟩, ⟨357, true, (32779/250000)⟩, ⟨57, false, (14843/31250)⟩, ⟨456, true, (15449/62500)⟩, ⟨678, true, (110587/1000000)⟩, ⟨179, true, (61839/250000)⟩, ⟨169, true, (134819/1000000)⟩, ⟨69, true, (105591/1000000)⟩, ⟨489, true, (40273/250000)⟩, ⟨368, false, (13979/50000)⟩, ⟨15, true, (74347/500000)⟩, ⟨369, true, (372717/1000000)⟩, ⟨249, true, (403113/1000000)⟩, ⟨239, true, (416549/1000000)⟩, ⟨57, true, (343261/1000000)⟩, ⟨347, true, (73613/500000)⟩, ⟨137, true, (14867/100000)⟩, ⟨78, true, (41969/200000)⟩, ⟨789, true, (140461/1000000)⟩, ⟨168, true, (111201/1000000)⟩, ⟨256, true, (129781/1000000)⟩, ⟨589, true, (33941/250000)⟩, ⟨358, true, (107087/1000000)⟩, ⟨679, true, (144381/1000000)⟩, ⟨567, true, (157261/1000000)⟩, ⟨59, true, (123257/1000000)⟩, ⟨123, true, (71823/200000)⟩, ⟨39, true, (367593/500000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 34, 36, 40, 42, 43, 44, 47, 48, 49, 50, 54, 55, 56, 57, 61, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [43, 19, 0, 65, 50, 24], ⟨378, false, (13393/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [11, 20, 16, 40, 37, 10], ⟨789, false, (284479/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [48, 35, 22, 64, 43, 78, 30], ⟨237, true, (190959/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [49, 36, 23, 65, 72, 7, 29], ⟨367, true, (27263/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [13, 37, 42, 23, 11, 88, 46], ⟨37, true, (254847/1000000)⟩⟩, ⟨.polynomial 52, [82, 1], ⟨35, true, (147233/200000)⟩⟩, ⟨.polynomial 53, [83, 2], ⟨39, true, (147233/200000)⟩⟩, ⟨.polynomial 56, [8, 89, 82], ⟨24, true, (332129/1000000)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (332129/1000000)⟩, ⟨39, true, (147233/200000)⟩, ⟨35, true, (147233/200000)⟩, ⟨37, true, (254847/1000000)⟩, ⟨367, true, (27263/200000)⟩, ⟨237, true, (190959/1000000)⟩, ⟨789, false, (284479/1000000)⟩, ⟨378, false, (13393/62500)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [22, 89, 43], ⟨25, true, (159613/500000)⟩⟩, ⟨.polynomial 99, [67, 4, 77], ⟨79, false, (488577/1000000)⟩⟩, ⟨.polynomial 0, [93, 91, 28], ⟨45, true, (13537/31250)⟩⟩, ⟨.polynomial 85, [40, 43, 26], ⟨58, true, (147783/200000)⟩⟩, ⟨.polynomial 100, [92, 25, 46], ⟨18, true, (194807/500000)⟩⟩, ⟨.polynomial 58, [90, 35, 51], ⟨79, true, (85743/250000)⟩⟩, ⟨.polynomial 59, [11, 88, 30], ⟨235, true, (16603/40000)⟩⟩, ⟨.polynomial 60, [21, 88, 84], ⟨123, true, (361057/1000000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (361057/1000000)⟩, ⟨235, true, (16603/40000)⟩, ⟨79, true, (85743/250000)⟩, ⟨18, true, (194807/500000)⟩, ⟨58, true, (147783/200000)⟩, ⟨45, true, (13537/31250)⟩, ⟨79, false, (488577/1000000)⟩, ⟨25, true, (159613/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [89, 88, 37], ⟨129, true, (320819/1000000)⟩⟩, ⟨.polynomial 62, [48, 85, 37], ⟨139, true, (244513/500000)⟩⟩, ⟨.polynomial 63, [83, 18, 37], ⟨468, true, (181071/500000)⟩⟩, ⟨.polynomial 106, [81, 39, 52], ⟨189, true, (480817/1000000)⟩⟩, ⟨.polynomial 86, [12, 101, 11, 103, 77], ⟨26, true, (24151/250000)⟩⟩, ⟨.polynomial 65, [15, 98, 16, 102, 38], ⟨36, true, (194039/1000000)⟩⟩, ⟨.polynomial 66, [0, 62, 15, 103, 82], ⟨69, true, (105757/1000000)⟩⟩, ⟨.polynomial 103, [18, 0, 16, 100, 13], ⟨36, true, (48823/250000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (48823/250000)⟩, ⟨69, true, (105757/1000000)⟩, ⟨36, true, (194039/1000000)⟩, ⟨26, true, (24151/250000)⟩, ⟨189, true, (480817/1000000)⟩, ⟨468, true, (181071/500000)⟩, ⟨139, true, (244513/500000)⟩, ⟨129, true, (320819/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [105, 56, 12, 101, 41], ⟨68, true, (92883/500000)⟩⟩, ⟨.polynomial 5, [109, 95, 18, 96, 86], ⟨389, true, (123721/1000000)⟩⟩, ⟨.polynomial 88, [20, 93, 15, 63, 81], ⟨345, true, (131179/1000000)⟩⟩, ⟨.polynomial 89, [16, 91, 52, 93, 76], ⟨59, true, (124281/1000000)⟩⟩, ⟨.polynomial 107, [57, 47, 105, 43, 36], ⟨567, true, (79721/500000)⟩⟩, ⟨.polynomial 108, [106, 62, 15, 48, 37], ⟨679, true, (147177/1000000)⟩⟩, ⟨.polynomial 11, [114, 97, 18, 101, 86], ⟨358, true, (53809/500000)⟩⟩, ⟨.polynomial 104, [115, 93, 18, 34, 39], ⟨138, true, (4377/31250)⟩⟩]
def state55 : List Endpoint := [⟨138, true, (4377/31250)⟩, ⟨358, true, (53809/500000)⟩, ⟨679, true, (147177/1000000)⟩, ⟨567, true, (79721/500000)⟩, ⟨59, true, (124281/1000000)⟩, ⟨345, true, (131179/1000000)⟩, ⟨389, true, (123721/1000000)⟩, ⟨68, true, (92883/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [59, 96, 15, 98, 79], ⟨259, true, (77311/500000)⟩⟩, ⟨.polynomial 90, [103, 97, 15, 99, 80], ⟨359, true, (164181/1000000)⟩⟩, ⟨.polynomial 109, [100, 14, 57, 98, 81], ⟨589, true, (137103/1000000)⟩⟩, ⟨.polynomial 71, [40, 121, 107, 29, 2, 11, 93], ⟨256, true, (130407/1000000)⟩⟩, ⟨.polynomial 72, [110, 29, 38, 122, 3, 31, 96], ⟨279, true, (135027/1000000)⟩⟩, ⟨.polynomial 91, [67, 9, 105, 26, 107, 66, 97], ⟨479, true, (35393/200000)⟩⟩, ⟨.polynomial 110, [107, 26, 42, 63, 6, 119, 98], ⟨168, true, (112041/1000000)⟩⟩, ⟨.polynomial 16, [101, 33, 42, 64, 7, 68, 94], ⟨137, true, (4679/31250)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (4679/31250)⟩, ⟨168, true, (112041/1000000)⟩, ⟨479, true, (35393/200000)⟩, ⟨279, true, (135027/1000000)⟩, ⟨256, true, (130407/1000000)⟩, ⟨589, true, (137103/1000000)⟩, ⟨359, true, (164181/1000000)⟩, ⟨259, true, (77311/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨137, true, (4679/31250)⟩, ⟨168, true, (112041/1000000)⟩, ⟨479, true, (35393/200000)⟩, ⟨279, true, (135027/1000000)⟩, ⟨256, true, (130407/1000000)⟩, ⟨589, true, (137103/1000000)⟩, ⟨359, true, (164181/1000000)⟩, ⟨259, true, (77311/500000)⟩, ⟨138, true, (4377/31250)⟩, ⟨358, true, (53809/500000)⟩, ⟨679, true, (147177/1000000)⟩, ⟨567, true, (79721/500000)⟩, ⟨59, true, (124281/1000000)⟩, ⟨345, true, (131179/1000000)⟩, ⟨389, true, (123721/1000000)⟩, ⟨68, true, (92883/500000)⟩, ⟨36, true, (48823/250000)⟩, ⟨69, true, (105757/1000000)⟩, ⟨26, true, (24151/250000)⟩, ⟨468, true, (181071/500000)⟩, ⟨139, true, (244513/500000)⟩, ⟨123, true, (361057/1000000)⟩, ⟨235, true, (16603/40000)⟩, ⟨58, true, (147783/200000)⟩, ⟨45, true, (13537/31250)⟩, ⟨79, false, (488577/1000000)⟩, ⟨25, true, (159613/500000)⟩, ⟨24, true, (332129/1000000)⟩, ⟨39, true, (147233/200000)⟩, ⟨37, true, (254847/1000000)⟩, ⟨367, true, (27263/200000)⟩, ⟨237, true, (190959/1000000)⟩, ⟨789, false, (284479/1000000)⟩, ⟨378, false, (13393/62500)⟩, ⟨378, true, (24463/250000)⟩, ⟨368, true, (2711/25000)⟩, ⟨689, false, (562597/1000000)⟩, ⟨369, false, (10393/20000)⟩, ⟨367, false, (217229/1000000)⟩, ⟨578, true, (185809/1000000)⟩, ⟨57, false, (14843/31250)⟩, ⟨678, true, (110587/1000000)⟩, ⟨179, true, (61839/250000)⟩, ⟨57, true, (343261/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 43, 44, 49, 51, 52, 55, 57, 59, 60, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 18, [34, 12, 14, 43, 69, 23, 61], ⟨789, true, (14121/100000)⟩⟩, ⟨.polynomial 105, [24, 70, 6, 30, 13, 35, 56], ⟨357, true, (66143/500000)⟩⟩, ⟨.polynomial 26, [47, 71, 82, 73, 85, 22, 61], ⟨147, true, (37721/200000)⟩⟩, ⟨.polynomial 73, [81, 17, 44, 31, 18, 72, 40], ⟨78, true, (212051/1000000)⟩⟩, ⟨.polynomial 76, [91, 15, 26, 82, 30, 34, 65], ⟨267, true, (110983/1000000)⟩⟩, ⟨.polynomial 95, [7, 40, 74, 24, 76, 46, 41], ⟨347, true, (29789/200000)⟩⟩, ⟨.polynomial 35, [24, 88, 10], ⟨25, true, (320011/1000000)⟩⟩, ⟨.polynomial 39, [89, 85, 18], ⟨57, true, (172721/500000)⟩⟩]
def state57 : List Endpoint := [⟨57, true, (172721/500000)⟩, ⟨25, true, (320011/1000000)⟩, ⟨347, true, (29789/200000)⟩, ⟨267, true, (110983/1000000)⟩, ⟨78, true, (212051/1000000)⟩, ⟨147, true, (37721/200000)⟩, ⟨357, true, (66143/500000)⟩, ⟨789, true, (14121/100000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 77, [0, 4, 47], ⟨58, true, (371651/500000)⟩⟩, ⟨.polynomial 77, [1, 65, 5], ⟨578, false, (318037/1000000)⟩⟩, ⟨.polynomial 78, [88, 27, 20], ⟨79, true, (172967/500000)⟩⟩, ⟨.polynomial 79, [42, 14, 80], ⟨239, true, (209493/500000)⟩⟩, ⟨.polynomial 96, [88, 7, 78], ⟨246, true, (296983/1000000)⟩⟩, ⟨.polynomial 111, [89, 16, 15], ⟨249, true, (6328/15625)⟩⟩, ⟨.polynomial 80, [88, 9, 78], ⟨127, true, (296983/1000000)⟩⟩, ⟨.polynomial 42, [13, 45, 26], ⟨356, true, (428043/1000000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (428043/1000000)⟩, ⟨127, true, (296983/1000000)⟩, ⟨249, true, (6328/15625)⟩, ⟨246, true, (296983/1000000)⟩, ⟨239, true, (209493/500000)⟩, ⟨79, true, (172967/500000)⟩, ⟨578, false, (318037/1000000)⟩, ⟨58, true, (371651/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [16, 85, 58], ⟨139, true, (122521/250000)⟩⟩, ⟨.polynomial 81, [47, 86, 27], ⟨369, true, (94123/250000)⟩⟩, ⟨.polynomial 112, [29, 57, 59], ⟨568, true, (227919/500000)⟩⟩, ⟨.polynomial 48, [99, 59], ⟨15, true, (149461/1000000)⟩⟩, ⟨.polynomial 98, [58, 53], ⟨368, false, (27479/100000)⟩⟩, ⟨.polynomial 82, [40, 57], ⟨489, true, (81491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [83, 6, 104, 38, 50, 34], ⟨69, true, (106163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 7, 105, 39, 102, 6, 88], ⟨169, true, (33819/250000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (33819/250000)⟩, ⟨69, true, (106163/1000000)⟩, ⟨489, true, (81491/500000)⟩, ⟨368, false, (27479/100000)⟩, ⟨15, true, (149461/1000000)⟩, ⟨568, true, (227919/500000)⟩, ⟨369, true, (94123/250000)⟩, ⟨139, true, (122521/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [85, 22, 16, 53, 85], ⟨37, false, (19789/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [86, 23, 17, 54, 84, 31], ⟨379, false, (5343/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 24, 18, 55, 105, 9, 91], ⟨179, true, (15627/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 97, 108, 43, 23, 61, 90], ⟨678, true, (110943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [87, 10, 5, 44, 52, 41, 95], ⟨456, true, (25097/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [88, 98, 18, 58, 90, 41], ⟨57, false, (118093/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [89, 99, 19, 59, 21, 39, 35], ⟨578, true, (187281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [89, 2, 113, 115, 58, 24], ⟨26, true, (96721/1000000)⟩⟩]
def state60 : List Endpoint := [⟨26, true, (96721/1000000)⟩, ⟨578, true, (187281/1000000)⟩, ⟨57, false, (118093/250000)⟩, ⟨456, true, (25097/100000)⟩, ⟨678, true, (110943/1000000)⟩, ⟨179, true, (15627/62500)⟩, ⟨379, false, (5343/25000)⟩, ⟨37, false, (19789/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [2, 43, 110, 114, 23, 28], ⟨68, true, (23511/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [3, 44, 111, 115, 8, 31], ⟨367, false, (42779/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [4, 45, 112, 116, 93, 40, 8], ⟨369, false, (516829/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [5, 46, 113, 117, 91, 25], ⟨568, false, (593399/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [6, 47, 114, 118, 91, 41, 68], ⟨689, false, (279899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [93, 18, 4, 119, 98, 46], ⟨356, false, (290819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [94, 7, 34, 30, 94], ⟨78, false, (342807/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [64, 49, 16, 117, 68, 67], ⟨36, true, (195503/1000000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (195503/1000000)⟩, ⟨78, false, (342807/1000000)⟩, ⟨356, false, (290819/500000)⟩, ⟨689, false, (279899/500000)⟩, ⟨568, false, (593399/1000000)⟩, ⟨369, false, (516829/1000000)⟩, ⟨367, false, (42779/200000)⟩, ⟨68, true, (23511/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨36, true, (195503/1000000)⟩, ⟨78, false, (342807/1000000)⟩, ⟨356, false, (290819/500000)⟩, ⟨689, false, (279899/500000)⟩, ⟨568, false, (593399/1000000)⟩, ⟨369, false, (516829/1000000)⟩, ⟨367, false, (42779/200000)⟩, ⟨68, true, (23511/125000)⟩, ⟨26, true, (96721/1000000)⟩, ⟨578, true, (187281/1000000)⟩, ⟨57, false, (118093/250000)⟩, ⟨456, true, (25097/100000)⟩, ⟨678, true, (110943/1000000)⟩, ⟨179, true, (15627/62500)⟩, ⟨169, true, (33819/250000)⟩, ⟨69, true, (106163/1000000)⟩, ⟨489, true, (81491/500000)⟩, ⟨368, false, (27479/100000)⟩, ⟨15, true, (149461/1000000)⟩, ⟨369, true, (94123/250000)⟩, ⟨127, true, (296983/1000000)⟩, ⟨249, true, (6328/15625)⟩, ⟨246, true, (296983/1000000)⟩, ⟨239, true, (209493/500000)⟩, ⟨57, true, (172721/500000)⟩, ⟨25, true, (320011/1000000)⟩, ⟨347, true, (29789/200000)⟩, ⟨78, true, (212051/1000000)⟩, ⟨147, true, (37721/200000)⟩, ⟨357, true, (66143/500000)⟩, ⟨789, true, (14121/100000)⟩, ⟨137, true, (4679/31250)⟩, ⟨168, true, (112041/1000000)⟩, ⟨256, true, (130407/1000000)⟩, ⟨589, true, (137103/1000000)⟩, ⟨359, true, (164181/1000000)⟩, ⟨259, true, (77311/500000)⟩, ⟨138, true, (4377/31250)⟩, ⟨358, true, (53809/500000)⟩, ⟨679, true, (147177/1000000)⟩, ⟨567, true, (79721/500000)⟩, ⟨59, true, (124281/1000000)⟩, ⟨468, true, (181071/500000)⟩, ⟨123, true, (361057/1000000)⟩, ⟨79, false, (488577/1000000)⟩, ⟨39, true, (147233/200000)⟩, ⟨367, true, (27263/200000)⟩, ⟨237, true, (190959/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 59, 61, 65, 68, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [44, 39, 15, 82, 91, 47, 23], ⟨236, true, (11021/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 75, 79, 0, 37, 36, 70], ⟨569, true, (14029/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 52, 80, 24, 83, 78, 39], ⟨368, true, (54629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 31, 23, 83, 84, 79, 40], ⟨378, true, (98091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 32, 35, 30, 39, 75, 73], ⟨579, true, (13577/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [7, 45, 51, 34, 96, 30, 13], ⟨27, true, (147049/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 45, 79, 52, 82, 48, 22], ⟨478, true, (9993/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [55, 19, 0, 77, 62, 24], ⟨378, false, (211159/1000000)⟩⟩]
def state62 : List Endpoint := [⟨378, false, (211159/1000000)⟩, ⟨478, true, (9993/62500)⟩, ⟨27, true, (147049/1000000)⟩, ⟨579, true, (13577/125000)⟩, ⟨378, true, (98091/1000000)⟩, ⟨368, true, (54629/500000)⟩, ⟨569, true, (14029/125000)⟩, ⟨236, true, (11021/62500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [12, 20, 17, 48, 42, 11], ⟨789, false, (279091/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [60, 39, 22, 76, 52, 90, 32], ⟨237, true, (23997/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [61, 40, 23, 77, 84, 7, 29], ⟨367, true, (137181/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [14, 41, 50, 23, 11, 100, 56], ⟨37, true, (256681/1000000)⟩⟩, ⟨.polynomial 52, [94, 1], ⟨35, true, (737031/1000000)⟩⟩, ⟨.polynomial 53, [95, 2], ⟨39, true, (737031/1000000)⟩⟩, ⟨.polynomial 56, [8, 101, 94], ⟨24, true, (333049/1000000)⟩⟩, ⟨.polynomial 83, [23, 101, 48], ⟨25, true, (5002/15625)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (5002/15625)⟩, ⟨24, true, (333049/1000000)⟩, ⟨39, true, (737031/1000000)⟩, ⟨35, true, (737031/1000000)⟩, ⟨37, true, (256681/1000000)⟩, ⟨367, true, (137181/1000000)⟩, ⟨237, true, (23997/125000)⟩, ⟨789, false, (279091/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 99, [79, 4, 89], ⟨79, false, (486743/1000000)⟩⟩, ⟨.polynomial 0, [105, 103, 28], ⟨45, true, (43697/100000)⟩⟩, ⟨.polynomial 85, [42, 45, 27], ⟨58, true, (372387/500000)⟩⟩, ⟨.polynomial 100, [104, 26, 51], ⟨18, true, (393129/1000000)⟩⟩, ⟨.polynomial 58, [102, 35, 59], ⟨79, true, (17317/50000)⟩⟩, ⟨.polynomial 59, [11, 100, 50], ⟨235, true, (208631/500000)⟩⟩, ⟨.polynomial 60, [21, 100, 96], ⟨123, true, (11323/31250)⟩⟩, ⟨.polynomial 61, [101, 100, 37], ⟨129, true, (80319/250000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (80319/250000)⟩, ⟨123, true, (11323/31250)⟩, ⟨235, true, (208631/500000)⟩, ⟨79, true, (17317/50000)⟩, ⟨18, true, (393129/1000000)⟩, ⟨58, true, (372387/500000)⟩, ⟨45, true, (43697/100000)⟩, ⟨79, false, (486743/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨129, true, (80319/250000)⟩, ⟨123, true, (11323/31250)⟩, ⟨235, true, (208631/500000)⟩, ⟨79, true, (17317/50000)⟩, ⟨18, true, (393129/1000000)⟩, ⟨58, true, (372387/500000)⟩, ⟨45, true, (43697/100000)⟩, ⟨79, false, (486743/1000000)⟩, ⟨25, true, (5002/15625)⟩, ⟨24, true, (333049/1000000)⟩, ⟨39, true, (737031/1000000)⟩, ⟨35, true, (737031/1000000)⟩, ⟨37, true, (256681/1000000)⟩, ⟨367, true, (137181/1000000)⟩, ⟨237, true, (23997/125000)⟩, ⟨789, false, (279091/1000000)⟩, ⟨378, false, (211159/1000000)⟩, ⟨478, true, (9993/62500)⟩, ⟨579, true, (13577/125000)⟩, ⟨378, true, (98091/1000000)⟩, ⟨368, true, (54629/500000)⟩, ⟨569, true, (14029/125000)⟩, ⟨78, false, (342807/1000000)⟩, ⟨689, false, (279899/500000)⟩, ⟨369, false, (516829/1000000)⟩, ⟨367, false, (42779/200000)⟩, ⟨578, true, (187281/1000000)⟩, ⟨57, false, (118093/250000)⟩, ⟨678, true, (110943/1000000)⟩, ⟨179, true, (15627/62500)⟩, ⟨489, true, (81491/500000)⟩, ⟨15, true, (149461/1000000)⟩, ⟨249, true, (6328/15625)⟩, ⟨57, true, (172721/500000)⟩, ⟨347, true, (29789/200000)⟩, ⟨78, true, (212051/1000000)⟩, ⟨789, true, (14121/100000)⟩, ⟨137, true, (4679/31250)⟩, ⟨358, true, (53809/500000)⟩, ⟨59, true, (124281/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27, 29, 30, 33, 34, 36, 37, 40, 42, 45, 48, 50, 51, 54, 55, 62, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [37, 65, 29], ⟨139, true, (12319/25000)⟩⟩, ⟨.polynomial 63, [63, 18, 29], ⟨468, true, (363831/1000000)⟩⟩, ⟨.polynomial 106, [61, 31, 38], ⟨189, true, (242121/500000)⟩⟩, ⟨.polynomial 86, [12, 81, 11, 83, 57], ⟨26, true, (31/320)⟩⟩, ⟨.polynomial 65, [15, 78, 16, 82, 31], ⟨36, true, (4891/25000)⟩⟩, ⟨.polynomial 66, [0, 44, 15, 83, 62], ⟨69, true, (1661/15625)⟩⟩, ⟨.polynomial 103, [18, 0, 16, 80, 13], ⟨36, true, (2461/12500)⟩⟩, ⟨.polynomial 67, [85, 42, 12, 81, 34], ⟨68, true, (94189/500000)⟩⟩]
def state65 : List Endpoint := [⟨68, true, (94189/500000)⟩, ⟨36, true, (2461/12500)⟩, ⟨69, true, (1661/15625)⟩, ⟨36, true, (4891/25000)⟩, ⟨26, true, (31/320)⟩, ⟨189, true, (242121/500000)⟩, ⟨468, true, (363831/1000000)⟩, ⟨139, true, (12319/25000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 5, [89, 75, 18, 76, 66], ⟨389, true, (123821/1000000)⟩⟩, ⟨.polynomial 88, [20, 73, 15, 47, 61], ⟨345, true, (131999/1000000)⟩⟩, ⟨.polynomial 89, [16, 71, 41, 73, 56], ⟨59, true, (125253/1000000)⟩⟩, ⟨.polynomial 107, [44, 39, 85, 37, 33], ⟨567, true, (162603/1000000)⟩⟩, ⟨.polynomial 108, [86, 48, 15, 40, 34], ⟨679, true, (30079/200000)⟩⟩, ⟨.polynomial 11, [94, 77, 18, 81, 66], ⟨358, true, (108359/1000000)⟩⟩, ⟨.polynomial 104, [95, 73, 18, 33, 36], ⟨138, true, (71417/500000)⟩⟩, ⟨.polynomial 14, [47, 76, 15, 78, 59], ⟨259, true, (155121/1000000)⟩⟩]
def state66 : List Endpoint := [⟨259, true, (155121/1000000)⟩, ⟨138, true, (71417/500000)⟩, ⟨358, true, (108359/1000000)⟩, ⟨679, true, (30079/200000)⟩, ⟨567, true, (162603/1000000)⟩, ⟨59, true, (125253/1000000)⟩, ⟨345, true, (131999/1000000)⟩, ⟨389, true, (123821/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 90, [83, 77, 15, 79, 60], ⟨359, true, (164979/1000000)⟩⟩, ⟨.polynomial 109, [80, 14, 47, 78, 61], ⟨589, true, (69119/500000)⟩⟩, ⟨.polynomial 71, [39, 101, 87, 29, 2, 11, 73], ⟨256, true, (6547/50000)⟩⟩, ⟨.polynomial 72, [90, 29, 37, 102, 3, 31, 76], ⟨279, true, (2119/15625)⟩⟩, ⟨.polynomial 91, [54, 9, 85, 26, 87, 53, 77], ⟨479, true, (178477/1000000)⟩⟩, ⟨.polynomial 110, [87, 26, 41, 52, 6, 99, 78], ⟨168, true, (22639/200000)⟩⟩, ⟨.polynomial 16, [81, 33, 41, 53, 7, 55, 74], ⟨137, true, (37847/250000)⟩⟩, ⟨.polynomial 18, [42, 12, 14, 56, 88, 28, 80], ⟨789, true, (71163/500000)⟩⟩]
def state67 : List Endpoint := [⟨789, true, (71163/500000)⟩, ⟨137, true, (37847/250000)⟩, ⟨168, true, (22639/200000)⟩, ⟨479, true, (178477/1000000)⟩, ⟨279, true, (2119/15625)⟩, ⟨256, true, (6547/50000)⟩, ⟨589, true, (69119/500000)⟩, ⟨359, true, (164979/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 105, [29, 89, 6, 36, 13, 43, 75], ⟨357, true, (133671/1000000)⟩⟩, ⟨.polynomial 26, [66, 90, 101, 92, 104, 24, 80], ⟨147, true, (9451/50000)⟩⟩, ⟨.polynomial 73, [100, 17, 54, 36, 18, 91, 50], ⟨78, true, (214389/1000000)⟩⟩, ⟨.polynomial 76, [110, 15, 29, 101, 35, 40, 84], ⟨267, true, (112011/1000000)⟩⟩, ⟨.polynomial 95, [7, 48, 93, 26, 95, 56, 51], ⟨347, true, (75351/500000)⟩⟩, ⟨.polynomial 35, [25, 107, 10], ⟨25, true, (64163/200000)⟩⟩, ⟨.polynomial 113, [26, 24, 99], ⟨29, true, (296179/1000000)⟩⟩, ⟨.polynomial 39, [109, 105, 19], ⟨57, true, (348603/1000000)⟩⟩]
def state68 : List Endpoint := [⟨57, true, (348603/1000000)⟩, ⟨29, true, (296179/1000000)⟩, ⟨25, true, (64163/200000)⟩, ⟨347, true, (75351/500000)⟩, ⟨267, true, (112011/1000000)⟩, ⟨78, true, (214389/1000000)⟩, ⟨147, true, (9451/50000)⟩, ⟨357, true, (133671/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 77, [0, 5, 58], ⟨58, true, (750273/1000000)⟩⟩, ⟨.polynomial 77, [1, 85, 6], ⟨578, false, (156269/500000)⟩⟩, ⟨.polynomial 78, [108, 28, 21], ⟨79, true, (349699/1000000)⟩⟩, ⟨.polynomial 79, [49, 15, 100], ⟨239, true, (26287/62500)⟩⟩, ⟨.polynomial 96, [108, 8, 98], ⟨246, true, (298011/1000000)⟩⟩, ⟨.polynomial 111, [109, 17, 16], ⟨249, true, (407093/1000000)⟩⟩, ⟨.polynomial 80, [108, 10, 98], ⟨127, true, (298011/1000000)⟩⟩, ⟨.polynomial 42, [14, 52, 27], ⟨356, true, (86691/200000)⟩⟩]
def state69 : List Endpoint := [⟨356, true, (86691/200000)⟩, ⟨127, true, (298011/1000000)⟩, ⟨249, true, (407093/1000000)⟩, ⟨246, true, (298011/1000000)⟩, ⟨239, true, (26287/62500)⟩, ⟨79, true, (349699/1000000)⟩, ⟨578, false, (156269/500000)⟩, ⟨58, true, (750273/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨356, true, (86691/200000)⟩, ⟨127, true, (298011/1000000)⟩, ⟨249, true, (407093/1000000)⟩, ⟨246, true, (298011/1000000)⟩, ⟨239, true, (26287/62500)⟩, ⟨79, true, (349699/1000000)⟩, ⟨578, false, (156269/500000)⟩, ⟨58, true, (750273/1000000)⟩, ⟨57, true, (348603/1000000)⟩, ⟨29, true, (296179/1000000)⟩, ⟨25, true, (64163/200000)⟩, ⟨347, true, (75351/500000)⟩, ⟨78, true, (214389/1000000)⟩, ⟨147, true, (9451/50000)⟩, ⟨357, true, (133671/1000000)⟩, ⟨789, true, (71163/500000)⟩, ⟨137, true, (37847/250000)⟩, ⟨168, true, (22639/200000)⟩, ⟨256, true, (6547/50000)⟩, ⟨589, true, (69119/500000)⟩, ⟨359, true, (164979/1000000)⟩, ⟨259, true, (155121/1000000)⟩, ⟨138, true, (71417/500000)⟩, ⟨358, true, (108359/1000000)⟩, ⟨679, true, (30079/200000)⟩, ⟨567, true, (162603/1000000)⟩, ⟨59, true, (125253/1000000)⟩, ⟨345, true, (131999/1000000)⟩, ⟨36, true, (2461/12500)⟩, ⟨468, true, (363831/1000000)⟩, ⟨123, true, (11323/31250)⟩, ⟨45, true, (43697/100000)⟩, ⟨79, false, (486743/1000000)⟩, ⟨24, true, (333049/1000000)⟩, ⟨39, true, (737031/1000000)⟩, ⟨37, true, (256681/1000000)⟩, ⟨367, true, (137181/1000000)⟩, ⟨237, true, (23997/125000)⟩, ⟨789, false, (279091/1000000)⟩, ⟨378, false, (211159/1000000)⟩, ⟨378, true, (98091/1000000)⟩, ⟨689, false, (279899/500000)⟩, ⟨367, false, (42779/200000)⟩, ⟨57, false, (118093/250000)⟩, ⟨179, true, (15627/62500)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨123, false, (642183693381/1000000000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 38, 41, 46, 47, 49, 50, 52, 53, 54, 55, 56, 59, 63, 65, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [16, 70, 44], ⟨139, true, (24721/50000)⟩⟩, ⟨.polynomial 81, [37, 71, 25], ⟨369, true, (11893/31250)⟩⟩, ⟨.polynomial 48, [83, 45], ⟨15, true, (150171/1000000)⟩⟩, ⟨.polynomial 98, [45, 42], ⟨368, false, (269529/1000000)⟩⟩, ⟨.polynomial 82, [33, 45], ⟨489, true, (82369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [67, 5, 88, 33, 39, 31], ⟨69, true, (1067/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 6, 89, 34, 86, 5, 72], ⟨169, true, (67869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [69, 21, 15, 42, 69], ⟨37, false, (195617/500000)⟩⟩]
def state70 : List Endpoint := [⟨37, false, (195617/500000)⟩, ⟨169, true, (67869/500000)⟩, ⟨69, true, (1067/10000)⟩, ⟨489, true, (82369/500000)⟩, ⟨368, false, (269529/1000000)⟩, ⟨15, true, (150171/1000000)⟩, ⟨369, true, (11893/31250)⟩, ⟨139, true, (24721/50000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [70, 22, 16, 43, 68, 28], ⟨379, false, (104179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 23, 17, 44, 89, 8, 75], ⟨179, true, (633/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 81, 92, 38, 22, 50, 74], ⟨678, true, (27829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 9, 5, 39, 42, 38, 79], ⟨456, true, (127241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [72, 82, 17, 47, 74, 38], ⟨57, false, (234943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 83, 18, 48, 20, 36, 32], ⟨578, true, (188901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [73, 2, 97, 99, 47, 24], ⟨26, true, (6061/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [2, 40, 94, 98, 22, 27], ⟨68, true, (95463/500000)⟩⟩]
def state71 : List Endpoint := [⟨68, true, (95463/500000)⟩, ⟨26, true, (6061/62500)⟩, ⟨578, true, (188901/1000000)⟩, ⟨57, false, (234943/500000)⟩, ⟨456, true, (127241/500000)⟩, ⟨678, true, (27829/250000)⟩, ⟨179, true, (633/2500)⟩, ⟨379, false, (104179/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [3, 41, 95, 99, 8, 30], ⟨367, false, (26239/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [4, 42, 96, 100, 77, 37, 8], ⟨369, false, (513919/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [5, 43, 97, 101, 75, 24], ⟨568, false, (295409/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [6, 44, 98, 102, 75, 38, 57], ⟨689, false, (139209/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [77, 6, 32, 28, 77], ⟨78, false, (169013/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [53, 45, 15, 100, 56, 55], ⟨36, true, (197089/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [54, 46, 16, 101, 110, 59, 26], ⟨236, true, (22161/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 94, 98, 0, 44, 43, 89], ⟨569, true, (5621/50000)⟩⟩]
def state72 : List Endpoint := [⟨569, true, (5621/50000)⟩, ⟨236, true, (22161/125000)⟩, ⟨36, true, (197089/1000000)⟩, ⟨78, false, (169013/500000)⟩, ⟨689, false, (139209/250000)⟩, ⟨568, false, (295409/500000)⟩, ⟨369, false, (513919/1000000)⟩, ⟨367, false, (26239/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 71, 99, 27, 102, 97, 46], ⟨368, true, (4411/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 38, 26, 102, 103, 98, 47], ⟨378, true, (98391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [79, 39, 42, 37, 46, 94, 92], ⟨579, true, (54413/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [9, 51, 97, 63, 115, 12, 36], ⟨27, true, (73977/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [10, 52, 98, 64, 101, 57, 23], ⟨478, true, (161159/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [74, 18, 0, 96, 81, 25], ⟨378, false, (207733/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [11, 19, 16, 55, 49, 10], ⟨789, false, (272627/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [79, 46, 21, 95, 61, 109, 35], ⟨237, true, (192891/1000000)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (192891/1000000)⟩, ⟨789, false, (272627/1000000)⟩, ⟨378, false, (207733/1000000)⟩, ⟨478, true, (161159/1000000)⟩, ⟨27, true, (73977/500000)⟩, ⟨579, true, (54413/500000)⟩, ⟨378, true, (98391/1000000)⟩, ⟨368, true, (4411/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨237, true, (192891/1000000)⟩, ⟨789, false, (272627/1000000)⟩, ⟨378, false, (207733/1000000)⟩, ⟨478, true, (161159/1000000)⟩, ⟨27, true, (73977/500000)⟩, ⟨579, true, (54413/500000)⟩, ⟨378, true, (98391/1000000)⟩, ⟨368, true, (4411/40000)⟩, ⟨569, true, (5621/50000)⟩, ⟨236, true, (22161/125000)⟩, ⟨36, true, (197089/1000000)⟩, ⟨78, false, (169013/500000)⟩, ⟨689, false, (139209/250000)⟩, ⟨369, false, (513919/1000000)⟩, ⟨367, false, (26239/125000)⟩, ⟨68, true, (95463/500000)⟩, ⟨26, true, (6061/62500)⟩, ⟨578, true, (188901/1000000)⟩, ⟨57, false, (234943/500000)⟩, ⟨456, true, (127241/500000)⟩, ⟨678, true, (27829/250000)⟩, ⟨179, true, (633/2500)⟩, ⟨169, true, (67869/500000)⟩, ⟨69, true, (1067/10000)⟩, ⟨489, true, (82369/500000)⟩, ⟨15, true, (150171/1000000)⟩, ⟨369, true, (11893/31250)⟩, ⟨249, true, (407093/1000000)⟩, ⟨57, true, (348603/1000000)⟩, ⟨347, true, (75351/500000)⟩, ⟨78, true, (214389/1000000)⟩, ⟨357, true, (133671/1000000)⟩, ⟨789, true, (71163/500000)⟩, ⟨137, true, (37847/250000)⟩, ⟨168, true, (22639/200000)⟩, ⟨256, true, (6547/50000)⟩, ⟨358, true, (108359/1000000)⟩, ⟨679, true, (30079/200000)⟩, ⟨59, true, (125253/1000000)⟩, ⟨39, true, (737031/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 34, 40, 43, 44, 46, 47, 48, 49, 50, 55, 56, 58, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [43, 32, 21, 58, 65, 7, 26], ⟨367, true, (138181/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [13, 33, 38, 21, 11, 81, 40], ⟨37, true, (32327/125000)⟩⟩, ⟨.polynomial 53, [75, 1], ⟨39, true, (738031/1000000)⟩⟩, ⟨.polynomial 56, [7, 81, 74], ⟨24, true, (166977/500000)⟩⟩, ⟨.polynomial 83, [20, 81, 39], ⟨25, true, (80229/250000)⟩⟩, ⟨.polynomial 114, [3, 33, 36], ⟨35, true, (74089/100000)⟩⟩, ⟨.polynomial 99, [60, 4, 70], ⟨79, false, (60601/125000)⟩⟩, ⟨.polynomial 0, [86, 84, 26], ⟨45, true, (220241/500000)⟩⟩]
def state74 : List Endpoint := [⟨45, true, (220241/500000)⟩, ⟨79, false, (60601/125000)⟩, ⟨35, true, (74089/100000)⟩, ⟨25, true, (80229/250000)⟩, ⟨24, true, (166977/500000)⟩, ⟨39, true, (738031/1000000)⟩, ⟨37, true, (32327/125000)⟩, ⟨367, true, (138181/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 85, [36, 38, 25], ⟨58, true, (751893/1000000)⟩⟩, ⟨.polynomial 100, [85, 24, 43], ⟨18, true, (397121/1000000)⟩⟩, ⟨.polynomial 58, [83, 33, 47], ⟨79, true, (70019/200000)⟩⟩, ⟨.polynomial 59, [11, 81, 42], ⟨235, true, (209781/500000)⟩⟩, ⟨.polynomial 60, [21, 81, 77], ⟨123, true, (45411/125000)⟩⟩, ⟨.polynomial 61, [82, 81, 35], ⟨129, true, (160869/500000)⟩⟩, ⟨.polynomial 62, [47, 78, 35], ⟨139, true, (124397/250000)⟩⟩, ⟨.polynomial 63, [76, 18, 35], ⟨468, true, (14619/40000)⟩⟩]
def state75 : List Endpoint := [⟨468, true, (14619/40000)⟩, ⟨139, true, (124397/250000)⟩, ⟨129, true, (160869/500000)⟩, ⟨123, true, (45411/125000)⟩, ⟨235, true, (209781/500000)⟩, ⟨79, true, (70019/200000)⟩, ⟨18, true, (397121/1000000)⟩, ⟨58, true, (751893/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 106, [74, 37, 48], ⟨189, true, (244263/500000)⟩⟩, ⟨.polynomial 86, [13, 94, 12, 96, 70], ⟨26, true, (48563/500000)⟩⟩, ⟨.polynomial 65, [12, 91, 16, 95, 36], ⟨36, true, (98911/500000)⟩⟩, ⟨.polynomial 66, [0, 57, 16, 96, 75], ⟨69, true, (106941/1000000)⟩⟩, ⟨.polynomial 103, [18, 0, 17, 93, 13], ⟨36, true, (99311/500000)⟩⟩, ⟨.polynomial 67, [98, 51, 12, 94, 39], ⟨68, true, (95623/500000)⟩⟩, ⟨.polynomial 5, [102, 88, 19, 89, 79], ⟨389, true, (3873/31250)⟩⟩, ⟨.polynomial 88, [17, 86, 15, 59, 74], ⟨345, true, (66607/500000)⟩⟩]
def state76 : List Endpoint := [⟨345, true, (66607/500000)⟩, ⟨389, true, (3873/31250)⟩, ⟨68, true, (95623/500000)⟩, ⟨36, true, (99311/500000)⟩, ⟨69, true, (106941/1000000)⟩, ⟨36, true, (98911/500000)⟩, ⟨26, true, (48563/500000)⟩, ⟨189, true, (244263/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 89, [16, 84, 49, 86, 70], ⟨59, true, (25231/200000)⟩⟩, ⟨.polynomial 107, [53, 45, 98, 42, 36], ⟨567, true, (16677/100000)⟩⟩, ⟨.polynomial 108, [99, 58, 15, 46, 37], ⟨679, true, (9653/62500)⟩⟩, ⟨.polynomial 11, [107, 90, 18, 94, 79], ⟨358, true, (5463/50000)⟩⟩, ⟨.polynomial 104, [108, 86, 18, 34, 39], ⟨138, true, (29273/200000)⟩⟩, ⟨.polynomial 14, [56, 89, 15, 91, 73], ⟨259, true, (38917/250000)⟩⟩, ⟨.polynomial 90, [96, 90, 15, 92, 74], ⟨359, true, (16601/100000)⟩⟩, ⟨.polynomial 109, [93, 14, 55, 91, 75], ⟨589, true, (17441/125000)⟩⟩]
def state77 : List Endpoint := [⟨589, true, (17441/125000)⟩, ⟨359, true, (16601/100000)⟩, ⟨259, true, (38917/250000)⟩, ⟨138, true, (29273/200000)⟩, ⟨358, true, (5463/50000)⟩, ⟨679, true, (9653/62500)⟩, ⟨567, true, (16677/100000)⟩, ⟨59, true, (25231/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 71, [40, 114, 100, 26, 2, 11, 86], ⟨256, true, (131843/1000000)⟩⟩, ⟨.polynomial 72, [103, 30, 38, 115, 3, 31, 89], ⟨279, true, (109/800)⟩⟩, ⟨.polynomial 91, [63, 9, 98, 26, 100, 62, 90], ⟨479, true, (18027/100000)⟩⟩, ⟨.polynomial 110, [100, 26, 42, 60, 6, 112, 91], ⟨168, true, (114593/1000000)⟩⟩, ⟨.polynomial 16, [94, 30, 42, 61, 7, 64, 87], ⟨137, true, (153851/1000000)⟩⟩, ⟨.polynomial 18, [43, 12, 14, 65, 101, 28, 93], ⟨789, true, (71861/500000)⟩⟩, ⟨.polynomial 105, [29, 102, 6, 36, 13, 44, 88], ⟨357, true, (67629/500000)⟩⟩, ⟨.polynomial 26, [80, 103, 114, 105, 117, 24, 93], ⟨147, true, (189557/1000000)⟩⟩]
def state78 : List Endpoint := [⟨147, true, (189557/1000000)⟩, ⟨357, true, (67629/500000)⟩, ⟨789, true, (71861/500000)⟩, ⟨137, true, (153851/1000000)⟩, ⟨168, true, (114593/1000000)⟩, ⟨479, true, (18027/100000)⟩, ⟨279, true, (109/800)⟩, ⟨256, true, (131843/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨147, true, (189557/1000000)⟩, ⟨357, true, (67629/500000)⟩, ⟨789, true, (71861/500000)⟩, ⟨137, true, (153851/1000000)⟩, ⟨168, true, (114593/1000000)⟩, ⟨479, true, (18027/100000)⟩, ⟨279, true, (109/800)⟩, ⟨256, true, (131843/1000000)⟩, ⟨589, true, (17441/125000)⟩, ⟨359, true, (16601/100000)⟩, ⟨138, true, (29273/200000)⟩, ⟨358, true, (5463/50000)⟩, ⟨679, true, (9653/62500)⟩, ⟨567, true, (16677/100000)⟩, ⟨59, true, (25231/200000)⟩, ⟨345, true, (66607/500000)⟩, ⟨389, true, (3873/31250)⟩, ⟨68, true, (95623/500000)⟩, ⟨36, true, (99311/500000)⟩, ⟨69, true, (106941/1000000)⟩, ⟨26, true, (48563/500000)⟩, ⟨468, true, (14619/40000)⟩, ⟨123, true, (45411/125000)⟩, ⟨235, true, (209781/500000)⟩, ⟨45, true, (220241/500000)⟩, ⟨79, false, (60601/125000)⟩, ⟨25, true, (80229/250000)⟩, ⟨24, true, (166977/500000)⟩, ⟨39, true, (738031/1000000)⟩, ⟨37, true, (32327/125000)⟩, ⟨367, true, (138181/1000000)⟩, ⟨237, true, (192891/1000000)⟩, ⟨789, false, (272627/1000000)⟩, ⟨378, false, (207733/1000000)⟩, ⟨378, true, (98391/1000000)⟩, ⟨368, true, (4411/40000)⟩, ⟨689, false, (139209/250000)⟩, ⟨369, false, (513919/1000000)⟩, ⟨367, false, (26239/125000)⟩, ⟨578, true, (188901/1000000)⟩, ⟨678, true, (27829/250000)⟩, ⟨179, true, (633/2500)⟩, ⟨57, true, (348603/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨45, false, (31352482413/50000000000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 52, 53, 54, 57, 60, 61, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 73, [76, 16, 40, 28, 17, 67, 37], ⟨78, true, (43379/200000)⟩⟩, ⟨.polynomial 76, [86, 14, 24, 77, 27, 31, 60], ⟨267, true, (113191/1000000)⟩⟩, ⟨.polynomial 95, [7, 37, 69, 23, 71, 42, 38], ⟨347, true, (152647/1000000)⟩⟩, ⟨.polynomial 35, [23, 83, 10], ⟨25, true, (321969/1000000)⟩⟩, ⟨.polynomial 115, [33, 46, 5], ⟨35, true, (742477/1000000)⟩⟩, ⟨.polynomial 39, [85, 81, 18], ⟨57, true, (35277/100000)⟩⟩, ⟨.polynomial 77, [60, 5, 45], ⟨57, false, (234867/500000)⟩⟩, ⟨.polynomial 77, [1, 6, 46], ⟨58, true, (379283/500000)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (379283/500000)⟩, ⟨57, false, (234867/500000)⟩, ⟨57, true, (35277/100000)⟩, ⟨35, true, (742477/1000000)⟩, ⟨25, true, (321969/1000000)⟩, ⟨347, true, (152647/1000000)⟩, ⟨267, true, (113191/1000000)⟩, ⟨78, true, (43379/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 78, [84, 27, 20], ⟨79, true, (354389/1000000)⟩⟩, ⟨.polynomial 79, [40, 15, 76], ⟨239, true, (422141/1000000)⟩⟩, ⟨.polynomial 96, [84, 8, 74], ⟨246, true, (299191/1000000)⟩⟩, ⟨.polynomial 111, [85, 17, 16], ⟨249, true, (5119/12500)⟩⟩, ⟨.polynomial 80, [84, 10, 74], ⟨127, true, (299191/1000000)⟩⟩, ⟨.polynomial 42, [14, 43, 26], ⟨356, true, (440209/1000000)⟩⟩, ⟨.polynomial 43, [17, 81, 55], ⟨139, true, (500051/1000000)⟩⟩, ⟨.polynomial 81, [45, 82, 27], ⟨369, true, (385629/1000000)⟩⟩]
def state80 : List Endpoint := [⟨369, true, (385629/1000000)⟩, ⟨139, true, (500051/1000000)⟩, ⟨356, true, (440209/1000000)⟩, ⟨127, true, (299191/1000000)⟩, ⟨249, true, (5119/12500)⟩, ⟨246, true, (299191/1000000)⟩, ⟨239, true, (422141/1000000)⟩, ⟨79, true, (354389/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 48, [94, 9], ⟨15, true, (15089/100000)⟩⟩, ⟨.polynomial 98, [55, 50], ⟨368, false, (263399/1000000)⟩⟩, ⟨.polynomial 82, [39, 54], ⟨489, true, (8327/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [78, 5, 99, 37, 47, 33], ⟨69, true, (107261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 6, 100, 38, 97, 5, 83], ⟨169, true, (136337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [80, 22, 15, 50, 80], ⟨37, false, (9637/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [81, 23, 16, 51, 79, 31], ⟨379, false, (50461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 24, 17, 52, 100, 8, 86], ⟨179, true, (257389/1000000)⟩⟩]
def state81 : List Endpoint := [⟨179, true, (257389/1000000)⟩, ⟨379, false, (50461/250000)⟩, ⟨37, false, (9637/25000)⟩, ⟨169, true, (136337/1000000)⟩, ⟨69, true, (107261/1000000)⟩, ⟨489, true, (8327/50000)⟩, ⟨368, false, (263399/1000000)⟩, ⟨15, true, (15089/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 92, 103, 42, 23, 58, 85], ⟨678, true, (55861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [82, 9, 5, 43, 49, 40, 90], ⟨456, true, (258361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [83, 93, 17, 55, 85, 40], ⟨57, false, (14603/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 94, 18, 56, 19, 38, 35], ⟨578, true, (190813/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [84, 2, 108, 110, 55, 24], ⟨26, true, (48641/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [2, 42, 105, 109, 24, 58], ⟨36, true, (99617/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 43, 106, 110, 22, 29], ⟨68, true, (194133/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [4, 44, 107, 111, 9, 32], ⟨367, false, (205127/1000000)⟩⟩]
def state82 : List Endpoint := [⟨367, false, (205127/1000000)⟩, ⟨68, true, (194133/1000000)⟩, ⟨36, true, (99617/500000)⟩, ⟨26, true, (48641/500000)⟩, ⟨578, true, (190813/1000000)⟩, ⟨57, false, (14603/31250)⟩, ⟨456, true, (258361/1000000)⟩, ⟨678, true, (55861/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨367, false, (205127/1000000)⟩, ⟨68, true, (194133/1000000)⟩, ⟨36, true, (99617/500000)⟩, ⟨26, true, (48641/500000)⟩, ⟨578, true, (190813/1000000)⟩, ⟨57, false, (14603/31250)⟩, ⟨456, true, (258361/1000000)⟩, ⟨678, true, (55861/500000)⟩, ⟨179, true, (257389/1000000)⟩, ⟨379, false, (50461/250000)⟩, ⟨169, true, (136337/1000000)⟩, ⟨69, true, (107261/1000000)⟩, ⟨489, true, (8327/50000)⟩, ⟨368, false, (263399/1000000)⟩, ⟨15, true, (15089/100000)⟩, ⟨369, true, (385629/1000000)⟩, ⟨127, true, (299191/1000000)⟩, ⟨249, true, (5119/12500)⟩, ⟨246, true, (299191/1000000)⟩, ⟨239, true, (422141/1000000)⟩, ⟨57, true, (35277/100000)⟩, ⟨347, true, (152647/1000000)⟩, ⟨78, true, (43379/200000)⟩, ⟨147, true, (189557/1000000)⟩, ⟨357, true, (67629/500000)⟩, ⟨789, true, (71861/500000)⟩, ⟨137, true, (153851/1000000)⟩, ⟨168, true, (114593/1000000)⟩, ⟨256, true, (131843/1000000)⟩, ⟨589, true, (17441/125000)⟩, ⟨359, true, (16601/100000)⟩, ⟨138, true, (29273/200000)⟩, ⟨358, true, (5463/50000)⟩, ⟨679, true, (9653/62500)⟩, ⟨567, true, (16677/100000)⟩, ⟨59, true, (25231/200000)⟩, ⟨468, true, (14619/40000)⟩, ⟨123, true, (45411/125000)⟩, ⟨79, false, (60601/125000)⟩, ⟨39, true, (738031/1000000)⟩, ⟨367, true, (138181/1000000)⟩, ⟨237, true, (192891/1000000)⟩, ⟨789, false, (272627/1000000)⟩, ⟨468, false, (56671/100000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨134, false, (859671/1000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 29, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 53, 54, 57, 60, 62, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 34, 75, 79, 56, 30, 9], ⟨369, false, (51063/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [6, 35, 76, 80, 54, 30, 43], ⟨689, false, (553527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [56, 6, 24, 22, 56], ⟨78, false, (331947/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [41, 36, 14, 78, 87, 44, 22], ⟨236, true, (89119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 49, 75, 22, 78, 73, 35], ⟨368, true, (27893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 28, 21, 78, 79, 74, 36], ⟨378, true, (98773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 29, 32, 27, 36, 70, 68], ⟨579, true, (54549/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 40, 73, 47, 76, 43, 19], ⟨478, true, (6501/40000)⟩⟩]
def state83 : List Endpoint := [⟨478, true, (6501/40000)⟩, ⟨579, true, (54549/500000)⟩, ⟨378, true, (98773/1000000)⟩, ⟨368, true, (27893/250000)⟩, ⟨236, true, (89119/500000)⟩, ⟨78, false, (331947/1000000)⟩, ⟨689, false, (553527/1000000)⟩, ⟨369, false, (51063/100000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [51, 15, 0, 71, 58, 21], ⟨378, false, (203753/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [55, 34, 17, 69, 46, 83, 28], ⟨237, true, (38769/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [56, 35, 18, 70, 77, 5, 25], ⟨367, true, (69727/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 36, 44, 18, 13, 93, 50], ⟨37, true, (130463/500000)⟩⟩, ⟨.polynomial 53, [87, 1], ⟨39, true, (92413/125000)⟩⟩, ⟨.polynomial 83, [16, 92, 41], ⟨25, true, (2577/8000)⟩⟩, ⟨.polynomial 114, [2, 34, 38], ⟨35, true, (374477/500000)⟩⟩, ⟨.polynomial 0, [96, 94, 21], ⟨45, true, (444361/1000000)⟩⟩]
def state84 : List Endpoint := [⟨45, true, (444361/1000000)⟩, ⟨35, true, (374477/500000)⟩, ⟨25, true, (2577/8000)⟩, ⟨39, true, (92413/125000)⟩, ⟨37, true, (130463/500000)⟩, ⟨367, true, (69727/500000)⟩, ⟨237, true, (38769/200000)⟩, ⟨378, false, (203753/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 85, [36, 38, 20], ⟨58, true, (380239/500000)⟩⟩, ⟨.polynomial 100, [95, 18, 44], ⟨18, true, (200863/500000)⟩⟩, ⟨.polynomial 58, [93, 29, 51], ⟨79, true, (354709/1000000)⟩⟩, ⟨.polynomial 59, [9, 91, 43], ⟨235, true, (422103/1000000)⟩⟩, ⟨.polynomial 60, [16, 91, 87], ⟨123, true, (182119/500000)⟩⟩, ⟨.polynomial 61, [92, 91, 31], ⟨129, true, (322337/1000000)⟩⟩, ⟨.polynomial 62, [48, 88, 30], ⟨139, true, (6303/12500)⟩⟩, ⟨.polynomial 63, [86, 15, 30], ⟨468, true, (367247/1000000)⟩⟩]
def state85 : List Endpoint := [⟨468, true, (367247/1000000)⟩, ⟨139, true, (6303/12500)⟩, ⟨129, true, (322337/1000000)⟩, ⟨123, true, (182119/500000)⟩, ⟨235, true, (422103/1000000)⟩, ⟨79, true, (354709/1000000)⟩, ⟨18, true, (200863/500000)⟩, ⟨58, true, (380239/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨468, true, (367247/1000000)⟩, ⟨139, true, (6303/12500)⟩, ⟨129, true, (322337/1000000)⟩, ⟨123, true, (182119/500000)⟩, ⟨235, true, (422103/1000000)⟩, ⟨79, true, (354709/1000000)⟩, ⟨18, true, (200863/500000)⟩, ⟨58, true, (380239/500000)⟩, ⟨45, true, (444361/1000000)⟩, ⟨35, true, (374477/500000)⟩, ⟨25, true, (2577/8000)⟩, ⟨39, true, (92413/125000)⟩, ⟨37, true, (130463/500000)⟩, ⟨367, true, (69727/500000)⟩, ⟨237, true, (38769/200000)⟩, ⟨378, false, (203753/1000000)⟩, ⟨579, true, (54549/500000)⟩, ⟨378, true, (98773/1000000)⟩, ⟨368, true, (27893/250000)⟩, ⟨78, false, (331947/1000000)⟩, ⟨689, false, (553527/1000000)⟩, ⟨369, false, (51063/100000)⟩, ⟨367, false, (205127/1000000)⟩, ⟨578, true, (190813/1000000)⟩, ⟨57, false, (14603/31250)⟩, ⟨678, true, (55861/500000)⟩, ⟨179, true, (257389/1000000)⟩, ⟨489, true, (8327/50000)⟩, ⟨15, true, (15089/100000)⟩, ⟨249, true, (5119/12500)⟩, ⟨57, true, (35277/100000)⟩, ⟨78, true, (43379/200000)⟩, ⟨789, true, (71861/500000)⟩, ⟨358, true, (5463/50000)⟩, ⟨59, true, (25231/200000)⟩, ⟨14, true, (73653/200000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 28, 29, 31, 32, 36, 38, 41, 44, 46, 49, 56, 59, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 106, [50, 26, 32], ⟨189, true, (494111/1000000)⟩⟩, ⟨.polynomial 65, [10, 66, 13, 70, 25], ⟨36, true, (200983/1000000)⟩⟩, ⟨.polynomial 66, [0, 36, 13, 71, 50], ⟨69, true, (53869/500000)⟩⟩, ⟨.polynomial 67, [72, 34, 10, 68, 27], ⟨68, true, (97257/500000)⟩⟩, ⟨.polynomial 5, [76, 62, 15, 63, 53], ⟨389, true, (124083/1000000)⟩⟩, ⟨.polynomial 88, [14, 60, 13, 38, 49], ⟨345, true, (4219/31250)⟩⟩, ⟨.polynomial 89, [14, 58, 34, 60, 46], ⟨59, true, (127137/1000000)⟩⟩, ⟨.polynomial 107, [37, 32, 72, 30, 26], ⟨567, true, (172189/1000000)⟩⟩]
def state86 : List Endpoint := [⟨567, true, (172189/1000000)⟩, ⟨59, true, (127137/1000000)⟩, ⟨345, true, (4219/31250)⟩, ⟨389, true, (124083/1000000)⟩, ⟨68, true, (97257/500000)⟩, ⟨69, true, (53869/500000)⟩, ⟨36, true, (200983/1000000)⟩, ⟨189, true, (494111/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 108, [73, 40, 13, 33, 27], ⟨679, true, (4989/31250)⟩⟩, ⟨.polynomial 11, [81, 64, 16, 68, 54], ⟨358, true, (55173/500000)⟩⟩, ⟨.polynomial 104, [82, 60, 16, 27, 29], ⟨138, true, (150873/1000000)⟩⟩, ⟨.polynomial 14, [40, 63, 13, 65, 49], ⟨259, true, (31263/200000)⟩⟩, ⟨.polynomial 90, [70, 64, 13, 66, 50], ⟨359, true, (167431/1000000)⟩⟩, ⟨.polynomial 109, [67, 12, 40, 65, 51], ⟨589, true, (70553/500000)⟩⟩, ⟨.polynomial 72, [76, 25, 30, 88, 2, 26, 62], ⟨279, true, (137019/1000000)⟩⟩, ⟨.polynomial 110, [72, 22, 33, 43, 4, 84, 63], ⟨168, true, (58151/500000)⟩⟩]
def state87 : List Endpoint := [⟨168, true, (58151/500000)⟩, ⟨279, true, (137019/1000000)⟩, ⟨589, true, (70553/500000)⟩, ⟨359, true, (167431/1000000)⟩, ⟨259, true, (31263/200000)⟩, ⟨138, true, (150873/1000000)⟩, ⟨358, true, (55173/500000)⟩, ⟨679, true, (4989/31250)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 16, [66, 25, 33, 44, 5, 46, 60], ⟨137, true, (157367/1000000)⟩⟩, ⟨.polynomial 18, [34, 10, 12, 47, 73, 24, 65], ⟨789, true, (145453/1000000)⟩⟩, ⟨.polynomial 105, [25, 74, 4, 30, 11, 35, 61], ⟨357, true, (68587/500000)⟩⟩, ⟨.polynomial 26, [54, 75, 86, 77, 89, 20, 65], ⟨147, true, (190297/1000000)⟩⟩, ⟨.polynomial 73, [85, 15, 45, 31, 16, 76, 41], ⟨78, true, (219779/1000000)⟩⟩, ⟨.polynomial 76, [95, 13, 25, 86, 31, 34, 69], ⟨267, true, (114699/1000000)⟩⟩, ⟨.polynomial 115, [34, 52, 3], ⟨35, true, (75087/100000)⟩⟩, ⟨.polynomial 39, [92, 88, 15], ⟨57, true, (358189/1000000)⟩⟩]
def state88 : List Endpoint := [⟨57, true, (358189/1000000)⟩, ⟨35, true, (75087/100000)⟩, ⟨267, true, (114699/1000000)⟩, ⟨78, true, (219779/1000000)⟩, ⟨147, true, (190297/1000000)⟩, ⟨357, true, (68587/500000)⟩, ⟨789, true, (145453/1000000)⟩, ⟨137, true, (157367/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 77, [68, 3, 47], ⟨57, false, (232469/500000)⟩⟩, ⟨.polynomial 77, [1, 4, 48], ⟨58, true, (768781/1000000)⟩⟩, ⟨.polynomial 77, [2, 70, 5], ⟨578, false, (148781/500000)⟩⟩, ⟨.polynomial 78, [92, 24, 18], ⟨79, true, (180193/500000)⟩⟩, ⟨.polynomial 40, [42, 90, 9], ⟨235, true, (424019/1000000)⟩⟩, ⟨.polynomial 79, [43, 14, 85], ⟨239, true, (52983/125000)⟩⟩, ⟨.polynomial 96, [93, 8, 83], ⟨246, true, (300699/1000000)⟩⟩, ⟨.polynomial 80, [92, 9, 82], ⟨127, true, (300699/1000000)⟩⟩]
def state89 : List Endpoint := [⟨127, true, (300699/1000000)⟩, ⟨246, true, (300699/1000000)⟩, ⟨239, true, (52983/125000)⟩, ⟨235, true, (424019/1000000)⟩, ⟨79, true, (180193/500000)⟩, ⟨578, false, (148781/500000)⟩, ⟨58, true, (768781/1000000)⟩, ⟨57, false, (232469/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 42, [13, 45, 24], ⟨356, true, (448817/1000000)⟩⟩, ⟨.polynomial 43, [16, 89, 59], ⟨139, true, (126939/250000)⟩⟩, ⟨.polynomial 81, [47, 90, 25], ⟨369, true, (196051/500000)⟩⟩, ⟨.polynomial 112, [27, 58, 60], ⟨568, true, (118681/250000)⟩⟩, ⟨.polynomial 48, [103, 11], ⟨15, true, (76099/500000)⟩⟩, ⟨.polynomial 98, [59, 52], ⟨368, false, (16009/62500)⟩⟩, ⟨.polynomial 82, [38, 58], ⟨489, true, (21067/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [87, 6, 108, 37, 50, 32], ⟨69, true, (26991/250000)⟩⟩]
def state90 : List Endpoint := [⟨69, true, (26991/250000)⟩, ⟨489, true, (21067/125000)⟩, ⟨368, false, (16009/62500)⟩, ⟨15, true, (76099/500000)⟩, ⟨568, true, (118681/250000)⟩, ⟨369, true, (196051/500000)⟩, ⟨139, true, (126939/250000)⟩, ⟨356, true, (448817/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨69, true, (26991/250000)⟩, ⟨489, true, (21067/125000)⟩, ⟨368, false, (16009/62500)⟩, ⟨15, true, (76099/500000)⟩, ⟨568, true, (118681/250000)⟩, ⟨369, true, (196051/500000)⟩, ⟨139, true, (126939/250000)⟩, ⟨356, true, (448817/1000000)⟩, ⟨127, true, (300699/1000000)⟩, ⟨246, true, (300699/1000000)⟩, ⟨239, true, (52983/125000)⟩, ⟨235, true, (424019/1000000)⟩, ⟨79, true, (180193/500000)⟩, ⟨578, false, (148781/500000)⟩, ⟨58, true, (768781/1000000)⟩, ⟨57, true, (358189/1000000)⟩, ⟨35, true, (75087/100000)⟩, ⟨78, true, (219779/1000000)⟩, ⟨147, true, (190297/1000000)⟩, ⟨357, true, (68587/500000)⟩, ⟨789, true, (145453/1000000)⟩, ⟨168, true, (58151/500000)⟩, ⟨589, true, (70553/500000)⟩, ⟨359, true, (167431/1000000)⟩, ⟨138, true, (150873/1000000)⟩, ⟨358, true, (55173/500000)⟩, ⟨679, true, (4989/31250)⟩, ⟨567, true, (172189/1000000)⟩, ⟨59, true, (127137/1000000)⟩, ⟨345, true, (4219/31250)⟩, ⟨36, true, (200983/1000000)⟩, ⟨468, true, (367247/1000000)⟩, ⟨123, true, (182119/500000)⟩, ⟨45, true, (444361/1000000)⟩, ⟨37, true, (130463/500000)⟩, ⟨367, true, (69727/500000)⟩, ⟨237, true, (38769/200000)⟩, ⟨378, true, (98773/1000000)⟩, ⟨146, true, (36453/200000)⟩, ⟨189, false, (37880693927/55000000000)⟩, ⟨149, false, (21771/50000)⟩, ⟨458, false, (334347226557/1000000000000)⟩, ⟨145, false, (21771/50000)⟩, ⟨348, false, (11256310221/62500000000)⟩, ⟨124, false, (859671/1000000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨48, false, (367601/500000)⟩, ⟨39, false, (2300163367331/2750000000000)⟩, ⟨13, false, (80274730069/125000000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 38, 40, 43, 48, 52, 53, 54, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 7, 68, 30, 66, 6, 53], ⟨169, true, (137157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [51, 20, 16, 35, 51], ⟨37, false, (75629/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [52, 21, 17, 36, 50, 25], ⟨379, false, (9679/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 22, 18, 37, 69, 9, 56], ⟨179, true, (131537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 61, 71, 34, 21, 41, 56], ⟨678, true, (22439/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [53, 10, 5, 35, 38, 34, 60], ⟨456, true, (131567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [54, 62, 18, 40, 56, 34], ⟨57, false, (464229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 63, 19, 41, 21, 32, 29], ⟨578, true, (193151/1000000)⟩⟩]
def state91 : List Endpoint := [⟨578, true, (193151/1000000)⟩, ⟨57, false, (464229/1000000)⟩, ⟨456, true, (131567/500000)⟩, ⟨678, true, (22439/200000)⟩, ⟨179, true, (131537/500000)⟩, ⟨379, false, (9679/50000)⟩, ⟨37, false, (75629/200000)⟩, ⟨169, true, (137157/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [1, 35, 73, 76, 24, 42], ⟨36, true, (40539/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [2, 36, 74, 77, 23, 26], ⟨68, true, (4951/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [3, 37, 75, 78, 83, 21, 46], ⟨236, true, (44879/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [4, 38, 76, 79, 9, 30], ⟨367, false, (49789/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 39, 77, 80, 60, 35, 9], ⟨369, false, (506537/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [6, 40, 78, 81, 59, 26], ⟨568, false, (146087/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, false⟩, [60, 18, 4, 82, 61, 55], ⟨468, false, (566437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [61, 7, 32, 30, 61], ⟨57, false, (2313/5000)⟩⟩]
def state92 : List Endpoint := [⟨57, false, (2313/5000)⟩, ⟨468, false, (566437/1000000)⟩, ⟨568, false, (146087/250000)⟩, ⟨369, false, (506537/1000000)⟩, ⟨367, false, (49789/250000)⟩, ⟨236, true, (44879/250000)⟩, ⟨68, true, (4951/25000)⟩, ⟨36, true, (40539/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [62, 8, 33, 31, 62], ⟨78, false, (32419/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 55, 78, 26, 81, 76, 41], ⟨368, true, (113243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 36, 26, 81, 82, 77, 42], ⟨378, true, (4963/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 45, 75, 54, 78, 50, 20], ⟨478, true, (164147/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,8, true⟩, [5, 15, 0, 74, 63, 22], ⟨378, false, (49757/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [7, 16, 13, 48, 37, 12, 92], ⟨37, true, (26457/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [61, 42, 18, 74, 54, 86, 32], ⟨237, true, (97479/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [62, 43, 19, 75, 80, 5, 28], ⟨367, true, (141119/1000000)⟩⟩]
def state93 : List Endpoint := [⟨367, true, (141119/1000000)⟩, ⟨237, true, (97479/500000)⟩, ⟨37, true, (26457/100000)⟩, ⟨378, false, (49757/250000)⟩, ⟨478, true, (164147/1000000)⟩, ⟨378, true, (4963/50000)⟩, ⟨368, true, (113243/1000000)⟩, ⟨78, false, (32419/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨367, true, (141119/1000000)⟩, ⟨237, true, (97479/500000)⟩, ⟨37, true, (26457/100000)⟩, ⟨378, false, (49757/250000)⟩, ⟨478, true, (164147/1000000)⟩, ⟨378, true, (4963/50000)⟩, ⟨78, false, (32419/100000)⟩, ⟨57, false, (2313/5000)⟩, ⟨369, false, (506537/1000000)⟩, ⟨367, false, (49789/250000)⟩, ⟨236, true, (44879/250000)⟩, ⟨68, true, (4951/25000)⟩, ⟨578, true, (193151/1000000)⟩, ⟨456, true, (131567/500000)⟩, ⟨678, true, (22439/200000)⟩, ⟨179, true, (131537/500000)⟩, ⟨37, false, (75629/200000)⟩, ⟨169, true, (137157/1000000)⟩, ⟨69, true, (26991/250000)⟩, ⟨489, true, (21067/125000)⟩, ⟨15, true, (76099/500000)⟩, ⟨57, true, (358189/1000000)⟩, ⟨78, true, (219779/1000000)⟩, ⟨357, true, (68587/500000)⟩, ⟨789, true, (145453/1000000)⟩, ⟨168, true, (58151/500000)⟩, ⟨679, true, (4989/31250)⟩, ⟨149, false, (21771/50000)⟩, ⟨145, false, (21771/50000)⟩, ⟨89, false, (3009626141/3437500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨34, false, (201550043817/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (769073893299/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22370281003/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 27, 39, 41, 43, 44, 45, 50, 64, 66, 69, 70, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 53, [44, 0], ⟨39, true, (740969/1000000)⟩⟩, ⟨.polynomial 114, [3, 22, 24], ⟨35, true, (759933/1000000)⟩⟩, ⟨.polynomial 0, [50, 48, 15], ⟨45, true, (224567/500000)⟩⟩, ⟨.polynomial 85, [24, 25, 15], ⟨58, true, (771119/1000000)⟩⟩, ⟨.polynomial 100, [49, 15, 29], ⟨18, true, (203671/500000)⟩⟩, ⟨.polynomial 58, [49, 23, 31], ⟨79, true, (90153/250000)⟩⟩, ⟨.polynomial 60, [16, 47, 43], ⟨123, true, (91379/250000)⟩⟩, ⟨.polynomial 61, [48, 47, 24], ⟨129, true, (323157/1000000)⟩⟩]
def state94 : List Endpoint := [⟨129, true, (323157/1000000)⟩, ⟨123, true, (91379/250000)⟩, ⟨79, true, (90153/250000)⟩, ⟨18, true, (203671/500000)⟩, ⟨58, true, (771119/1000000)⟩, ⟨45, true, (224567/500000)⟩, ⟨35, true, (759933/1000000)⟩, ⟨39, true, (740969/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 106, [41, 23, 32], ⟨189, true, (501527/1000000)⟩⟩, ⟨.polynomial 65, [7, 53, 11, 55, 16], ⟨36, true, (205963/1000000)⟩⟩, ⟨.polynomial 67, [56, 32, 6, 54, 17], ⟨68, true, (199207/1000000)⟩⟩, ⟨.polynomial 5, [60, 49, 10, 50, 43], ⟨389, true, (4971/40000)⟩⟩, ⟨.polynomial 89, [9, 46, 32, 47, 40], ⟨59, true, (32109/250000)⟩⟩, ⟨.polynomial 116, [35, 49, 7, 18, 29], ⟨789, true, (148709/1000000)⟩⟩, ⟨.polynomial 107, [35, 28, 58, 26, 20], ⟨567, true, (17937/100000)⟩⟩, ⟨.polynomial 108, [59, 1, 9, 29, 21], ⟨679, true, (167459/1000000)⟩⟩]
def state95 : List Endpoint := [⟨679, true, (167459/1000000)⟩, ⟨567, true, (17937/100000)⟩, ⟨789, true, (148709/1000000)⟩, ⟨59, true, (32109/250000)⟩, ⟨389, true, (4971/40000)⟩, ⟨68, true, (199207/1000000)⟩, ⟨36, true, (205963/1000000)⟩, ⟨189, true, (501527/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 104, [65, 49, 11, 21, 22], ⟨138, true, (78403/500000)⟩⟩, ⟨.polynomial 109, [52, 8, 36, 51, 44], ⟨589, true, (35779/250000)⟩⟩, ⟨.polynomial 16, [51, 16, 23, 38, 1, 39, 48], ⟨137, true, (162127/1000000)⟩⟩, ⟨.polynomial 105, [15, 55, 1, 21, 6, 24, 48], ⟨357, true, (139717/1000000)⟩⟩, ⟨.polynomial 73, [64, 8, 34, 19, 9, 56, 28], ⟨78, true, (223511/1000000)⟩⟩, ⟨.polynomial 36, [11, 66, 58], ⟨13, true, (391963/1000000)⟩⟩, ⟨.polynomial 117, [69, 1, 26], ⟨48, true, (240329/500000)⟩⟩, ⟨.polynomial 39, [69, 67, 8], ⟨57, true, (36537/100000)⟩⟩]
def state96 : List Endpoint := [⟨57, true, (36537/100000)⟩, ⟨48, true, (240329/500000)⟩, ⟨13, true, (391963/1000000)⟩, ⟨78, true, (223511/1000000)⟩, ⟨357, true, (139717/1000000)⟩, ⟨137, true, (162127/1000000)⟩, ⟨589, true, (35779/250000)⟩, ⟨138, true, (78403/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨57, true, (36537/100000)⟩, ⟨48, true, (240329/500000)⟩, ⟨13, true, (391963/1000000)⟩, ⟨78, true, (223511/1000000)⟩, ⟨357, true, (139717/1000000)⟩, ⟨137, true, (162127/1000000)⟩, ⟨679, true, (167459/1000000)⟩, ⟨567, true, (17937/100000)⟩, ⟨36, true, (205963/1000000)⟩, ⟨129, true, (323157/1000000)⟩, ⟨123, true, (91379/250000)⟩, ⟨45, true, (224567/500000)⟩, ⟨39, true, (740969/1000000)⟩, ⟨367, true, (141119/1000000)⟩, ⟨237, true, (97479/500000)⟩, ⟨378, false, (49757/250000)⟩, ⟨367, false, (49789/250000)⟩, ⟨578, true, (193151/1000000)⟩, ⟨179, true, (131537/500000)⟩, ⟨58, false, (27360312127/31250000000)⟩, ⟨35, false, (218377/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 8, 9, 14, 16, 17, 21, 23, 24, 25, 27, 33, 36, 39, 54, 55, 57, 58, 60, 61, 63, 65, 66, 67, 68, 69, 70, 74, 75] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 77, [19, 3, 17], ⟨57, false, (114717/250000)⟩⟩, ⟨.polynomial 77, [1, 4, 18], ⟨58, true, (48877/62500)⟩⟩, ⟨.polynomial 40, [16, 29, 6], ⟨235, true, (17107/40000)⟩⟩, ⟨.polynomial 42, [7, 16, 10], ⟨356, true, (230103/500000)⟩⟩, ⟨.polynomial 43, [9, 27, 22], ⟨139, true, (518201/1000000)⟩⟩, ⟨.polynomial 81, [18, 28, 11], ⟨369, true, (200789/500000)⟩⟩, ⟨.polynomial 98, [22, 21], ⟨368, false, (123631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [27, 3, 38, 15, 27], ⟨36, false, (160151/500000)⟩⟩]
def state97 : List Endpoint := [⟨36, false, (160151/500000)⟩, ⟨368, false, (123631/500000)⟩, ⟨369, true, (200789/500000)⟩, ⟨139, true, (518201/1000000)⟩, ⟨356, true, (230103/500000)⟩, ⟨235, true, (17107/40000)⟩, ⟨58, true, (48877/62500)⟩, ⟨57, false, (114717/250000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [7, 15, 37, 39, 6, 11], ⟨68, true, (50949/250000)⟩⟩, ⟨.polynomial 118, [2, 1], ⟨38, false, (164447/500000)⟩⟩]
def state98 : List Endpoint := [⟨38, false, (164447/500000)⟩, ⟨68, true, (50949/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((164447/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-740969/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-391963/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-240329/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-48877/62500),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-17107/40000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-323157/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-518201/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-50949/250000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-223511/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-36537/100000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-230103/500000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-200789/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [((275433/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-91379/250000),[])]
def factor30 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, false, (164447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((164447/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (740969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((740969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (391963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((391963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (240329/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((240329/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (48877/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((48877/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (17107/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((17107/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (323157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((323157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (518201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((518201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (50949/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((50949/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (223511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((223511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (36537/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((36537/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (230103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((230103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (200789/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((200789/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (224567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((224567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (91379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((91379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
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

def terminalBox : Box := [((126181/1000000),(96819/250000)), ((13049/100000),(86409/200000)), ((764841/1000000),(867493/1000000)), ((24257/40000),(103499/125000)), ((24257/40000),(867493/1000000)), ((24257/40000),(838877/1000000)), ((18691/125000),(73921/200000)), ((329931/1000000),(590239/1000000)), ((550219/1000000),(671451/1000000)), ((354733/1000000),(122993/250000)), ((912987/1000000),1), ((126181/1000000),(4342/15625)), ((290297/1000000),(31657/55000)), ((89641/100000),1)]

def box0 : Box := [((7781/62500),(410949/1000000)), ((126497/1000000),(45947/100000)), ((382243/500000),(218377/250000)), ((605127/1000000),(859671/1000000)), ((28229/50000),(218377/250000)), ((286609/500000),(859671/1000000)), ((126491/1000000),(8443/20000)), ((299041/1000000),(628749/1000000)), ((5371/12500),(85173/125000)), ((20889/62500),(149209/250000)), ((898627/1000000),1), ((124469/1000000),(379013/1000000)), ((10539/50000),(31657/55000)), ((890729/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(7781/62500)⟩, ⟨1,11,false,(205963/500000)⟩, ⟨2,2,true,(382243/500000)⟩, ⟨2,13,true,(890729/1000000)⟩, ⟨3,0,false,(410949/1000000)⟩, ⟨3,5,true,(286609/500000)⟩, ⟨4,3,true,(605127/1000000)⟩, ⟨4,11,false,(379013/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((7781/62500),(410949/1000000)), ((126497/1000000),(445833/1000000)), ((382243/500000),(218377/250000)), ((605127/1000000),(859671/1000000)), ((28229/50000),(218377/250000)), ((286609/500000),(849963/1000000)), ((128193/1000000),(8443/20000)), ((299041/1000000),(628749/1000000)), ((5371/12500),(85173/125000)), ((20889/62500),(149209/250000)), ((906773/1000000),1), ((7781/62500),(290057/1000000)), ((253661/1000000),(31657/55000)), ((890729/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(290057/1000000)⟩, ⟨6,11,true,(7781/62500)⟩, ⟨7,1,false,(445833/1000000)⟩, ⟨8,12,true,(11591/50000)⟩, ⟨9,10,true,(906773/1000000)⟩, ⟨10,12,true,(253661/1000000)⟩, ⟨11,5,false,(849963/1000000)⟩, ⟨12,6,true,(128193/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7781/62500),(410949/1000000)), ((126497/1000000),(445833/1000000)), ((382243/500000),(218377/250000)), ((605127/1000000),(859671/1000000)), ((28229/50000),(218377/250000)), ((286609/500000),(849963/1000000)), ((128193/1000000),(93531/250000)), ((82073/250000),(618759/1000000)), ((526931/1000000),(169207/250000)), ((348007/1000000),(8233/15625)), ((906773/1000000),1), ((7781/62500),(290057/1000000)), ((253661/1000000),(31657/55000)), ((890729/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(618759/1000000)⟩, ⟨14,7,true,(82073/250000)⟩, ⟨15,9,true,(348007/1000000)⟩, ⟨16,8,false,(169207/250000)⟩, ⟨17,8,true,(526931/1000000)⟩, ⟨17,9,false,(8233/15625)⟩, ⟨18,6,false,(206651/500000)⟩, ⟨19,6,false,(93531/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7781/62500),(410949/1000000)), ((64133/500000),(445833/1000000)), ((382243/500000),(871807/1000000)), ((605127/1000000),(849551/1000000)), ((605127/1000000),(871807/1000000)), ((605127/1000000),(849551/1000000)), ((128193/1000000),(93531/250000)), ((82073/250000),(618759/1000000)), ((526931/1000000),(169207/250000)), ((348007/1000000),(8233/15625)), ((906773/1000000),1), ((7781/62500),(290057/1000000)), ((253661/1000000),(31657/55000)), ((890729/1000000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(849963/1000000)⟩, ⟨20,5,true,(605127/1000000)⟩, ⟨21,2,false,(871807/1000000)⟩, ⟨22,4,false,(871807/1000000)⟩, ⟨23,3,false,(849551/1000000)⟩, ⟨24,5,false,(849551/1000000)⟩, ⟨25,1,true,(64133/500000)⟩, ⟨26,4,true,(605127/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125077/1000000),(399953/1000000)), ((8023/62500),(445833/1000000)), ((191153/250000),(871807/1000000)), ((302577/500000),(828713/1000000)), ((605127/1000000),(871807/1000000)), ((605127/1000000),(849551/1000000)), ((128193/1000000),(93531/250000)), ((82073/250000),(618759/1000000)), ((526931/1000000),(169207/250000)), ((348007/1000000),(8233/15625)), ((906773/1000000),1), ((7781/62500),(34823/125000)), ((253661/1000000),(31657/55000)), ((446211/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(125077/1000000)⟩, ⟨27,1,true,(8023/62500)⟩, ⟨2,2,true,(191153/250000)⟩, ⟨2,13,true,(446211/500000)⟩, ⟨3,0,false,(399953/1000000)⟩, ⟨4,3,true,(302577/500000)⟩, ⟨5,11,false,(34823/125000)⟩, ⟨28,3,false,(828713/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125077/1000000),(399953/1000000)), ((8023/62500),(441561/1000000)), ((191153/250000),(867827/1000000)), ((302577/500000),(828713/1000000)), ((605127/1000000),(871807/1000000)), ((605127/1000000),(840139/1000000)), ((65029/500000),(93531/250000)), ((82073/250000),(618759/1000000)), ((526931/1000000),(169207/250000)), ((348007/1000000),(8233/15625)), ((182473/200000),1), ((62547/500000),(34823/125000)), ((145027/500000),(31657/55000)), ((446211/500000),1)]
def cutGroup5 : List Cut := [⟨6,11,true,(62547/500000)⟩, ⟨7,1,false,(111033/250000)⟩, ⟨29,1,false,(441561/1000000)⟩, ⟨9,2,false,(867827/1000000)⟩, ⟨9,10,true,(182473/200000)⟩, ⟨10,12,true,(145027/500000)⟩, ⟨11,5,false,(840139/1000000)⟩, ⟨12,6,true,(65029/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125077/1000000),(399953/1000000)), ((8023/62500),(441561/1000000)), ((191153/250000),(867827/1000000)), ((302577/500000),(828713/1000000)), ((605127/1000000),(871807/1000000)), ((605127/1000000),(840139/1000000)), ((146307/1000000),(93531/250000)), ((2631/8000),(607067/1000000)), ((540671/1000000),(84119/125000)), ((352991/1000000),(19771/40000)), ((182473/200000),1), ((62547/500000),(34823/125000)), ((145027/500000),(31657/55000)), ((446211/500000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(607067/1000000)⟩, ⟨14,7,true,(2631/8000)⟩, ⟨15,9,true,(87149/250000)⟩, ⟨30,6,true,(146307/1000000)⟩, ⟨16,8,false,(84119/125000)⟩, ⟨31,9,true,(352991/1000000)⟩, ⟨17,8,true,(540671/1000000)⟩, ⟨17,9,false,(19771/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125767/1000000),(399953/1000000)), ((8023/62500),(441561/1000000)), ((191153/250000),(8677/10000)), ((302577/500000),(828713/1000000)), ((605127/1000000),(8677/10000)), ((302577/500000),(419501/500000)), ((146307/1000000),(370137/1000000)), ((2631/8000),(607067/1000000)), ((540671/1000000),(84119/125000)), ((352991/1000000),(19771/40000)), ((182473/200000),1), ((125767/1000000),(34823/125000)), ((145027/500000),(31657/55000)), ((446211/500000),1)]
def cutGroup7 : List Cut := [⟨19,6,false,(370137/1000000)⟩, ⟨20,5,true,(302577/500000)⟩, ⟨32,4,false,(867827/1000000)⟩, ⟨33,0,true,(125767/1000000)⟩, ⟨34,11,true,(125767/1000000)⟩, ⟨21,2,false,(8677/10000)⟩, ⟨22,4,false,(8677/10000)⟩, ⟨24,5,false,(419501/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63067/500000),(96819/250000)), ((65229/500000),(441561/1000000)), ((764841/1000000),(8677/10000)), ((24257/40000),(828713/1000000)), ((302577/500000),(8677/10000)), ((302577/500000),(419501/500000)), ((146307/1000000),(370137/1000000)), ((2631/8000),(607067/1000000)), ((540671/1000000),(84119/125000)), ((352991/1000000),(19771/40000)), ((182473/200000),1), ((125767/1000000),(34823/125000)), ((145027/500000),(31657/55000)), ((89641/100000),1)]
def cutGroup8 : List Cut := [⟨25,1,true,(130391/1000000)⟩, ⟨26,4,true,(302577/500000)⟩, ⟨0,0,true,(63067/500000)⟩, ⟨27,1,true,(65229/500000)⟩, ⟨2,2,true,(764841/1000000)⟩, ⟨2,13,true,(89641/100000)⟩, ⟨3,0,false,(96819/250000)⟩, ⟨4,3,true,(24257/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63067/500000),(96819/250000)), ((65229/500000),(86409/200000)), ((764841/1000000),(867493/1000000)), ((24257/40000),(103499/125000)), ((302577/500000),(8677/10000)), ((302577/500000),(419501/500000)), ((146307/1000000),(370137/1000000)), ((2631/8000),(607067/1000000)), ((540671/1000000),(84119/125000)), ((352991/1000000),(19771/40000)), ((912987/1000000),1), ((25229/200000),(4342/15625)), ((290297/1000000),(31657/55000)), ((89641/100000),1)]
def cutGroup9 : List Cut := [⟨5,11,false,(4342/15625)⟩, ⟨28,3,false,(103499/125000)⟩, ⟨6,11,true,(25229/200000)⟩, ⟨7,1,false,(17601/40000)⟩, ⟨29,1,false,(86409/200000)⟩, ⟨9,2,false,(867493/1000000)⟩, ⟨9,10,true,(912987/1000000)⟩, ⟨10,12,true,(290297/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63067/500000),(96819/250000)), ((65229/500000),(86409/200000)), ((764841/1000000),(867493/1000000)), ((24257/40000),(103499/125000)), ((302577/500000),(8677/10000)), ((302577/500000),(419467/500000)), ((18691/125000),(370137/1000000)), ((329931/1000000),(590239/1000000)), ((550219/1000000),(671451/1000000)), ((354733/1000000),(122993/250000)), ((912987/1000000),1), ((25229/200000),(4342/15625)), ((290297/1000000),(31657/55000)), ((89641/100000),1)]
def cutGroup10 : List Cut := [⟨11,5,false,(419467/500000)⟩, ⟨13,7,false,(590239/1000000)⟩, ⟨14,7,true,(329931/1000000)⟩, ⟨30,6,true,(18691/125000)⟩, ⟨16,8,false,(671451/1000000)⟩, ⟨31,9,true,(354733/1000000)⟩, ⟨17,8,true,(550219/1000000)⟩, ⟨17,9,false,(122993/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,6,false,(73921/200000)⟩, ⟨20,5,true,(24257/40000)⟩, ⟨32,4,false,(867493/1000000)⟩, ⟨33,0,true,(126181/1000000)⟩, ⟨34,11,true,(126181/1000000)⟩, ⟨24,5,false,(838877/1000000)⟩, ⟨25,1,true,(13049/100000)⟩, ⟨26,4,true,(24257/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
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
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact coordinate_bounds p hbox hs hstate98


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-36971157749/200000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-81735342199/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2345771794261/11000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8889299673/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44984857387/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-83278208321/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-52038971979/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2427992863/68750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-18858293661/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-9274890843/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-158440767201/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-316470475043/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-148313857761/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-49460562721/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-64782149229/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((20868183023/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((18771361239/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((5825870323/10000000000))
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

def seeds : List Endpoint := [⟨789, false, (3256281152829/11000000000000)⟩, ⟨189, false, (9212427327/13750000000)⟩, ⟨158, false, (202545827073/250000000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨148, false, (140551627301/200000000000)⟩, ⟨458, false, (291182196429/1000000000000)⟩, ⟨457, false, (11043289439/40000000000)⟩, ⟨145, false, (15743/40000)⟩, ⟨378, false, (43833130471/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (409809612251/1000000000000)⟩, ⟨137, false, (159823162851/500000000000)⟩, ⟨347, false, (81972516903/250000000000)⟩, ⟨134, false, (166110341143/200000000000)⟩, ⟨345, false, (5723846573/15625000000)⟩, ⟨127, false, (517997167077/1000000000000)⟩, ⟨258, false, (161891209153/200000000000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨237, false, (90646209979/250000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨234, false, (76279073497/125000000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨17, false, (59817555237/125000000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨57, false, (448126994769/1000000000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨14, false, (89087/125000)⟩, ⟨45, false, (5825870323/10000000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨37, false, (201022745297/500000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨34, false, (192398511247/250000000000)⟩, ⟨27, false, (76317560199/250000000000)⟩, ⟨24, false, (28884257211/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (8272576907/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (243650479363/500000000000)⟩, ⟨157, true, (5719192069/20000000000)⟩, ⟨489, true, (697185381/5000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (328537/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (25259514633/250000000000)⟩, ⟨456, true, (139936919931/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (140052688297/1000000000000)⟩, ⟨134, true, (24257/40000)⟩, ⟨345, true, (132507/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (83278208321/500000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (27449929269/250000000000)⟩, ⟨235, true, (83199/250000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (5315897293/40000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨37, true, (36971157749/200000000000)⟩, ⟨35, true, (5496017853/7812500000)⟩, ⟨34, true, (123372825301/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (99250934119/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (7,8,9) true (3256281152829/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
              [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((3256281152829/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,8,9) true (9212427327/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((9212427327/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (202545827073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((202545827073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (15743/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((15743/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (140551627301/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((140551627301/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (291182196429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((291182196429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (11043289439/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((11043289439/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (15743/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((15743/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (43833130471/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((43833130471/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (409809612251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((409809612251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (159823162851/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((159823162851/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (81972516903/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((81972516903/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (166110341143/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((166110341143/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (5723846573/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5723846573/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (517997167077/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((517997167077/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (161891209153/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((161891209153/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (16749132327/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((16749132327/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (90646209979/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((90646209979/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (618254865631/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((618254865631/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (76279073497/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((76279073497/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873819/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873819/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (59817555237/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((59817555237/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (873819/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((873819/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (448126994769/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((448126994769/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (701811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((701811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (89087/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((89087/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (5825870323/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((5825870323/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (830659355167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((830659355167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (201022745297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((201022745297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (77282348891/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((77282348891/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (192398511247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((192398511247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (76317560199/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((76317560199/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (28884257211/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((28884257211/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,7,9) true (8272576907/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 false
              [(-1,[8, 13]), (1,[5, 8]), (1,[9, 12]), (-1,[5, 12])] ((-8272576907/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (243650479363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-243650479363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (5719192069/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-5719192069/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,8,9) false (697185381/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-697185381/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,8) true (328537/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-328537/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (25259514633/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-25259514633/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (139936919931/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-139936919931/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (39496841323/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-39496841323/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (650766244269/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-650766244269/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (140052688297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-140052688297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (24257/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-24257/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132507/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (83278208321/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-83278208321/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3352871059/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3352871059/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (27449929269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-27449929269/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (83199/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-83199/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (5315897293/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-5315897293/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (115201612647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-115201612647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (36971157749/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-36971157749/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (5496017853/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5496017853/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (123372825301/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-123372825301/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (99250934119/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-99250934119/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (1,[137, 158]), (-1,[138, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(-1,[17, 389]), (-1,[178, 39]), (1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(-1,[234]), (-1,[247]), (1,[237]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [[(-1,[23, 567]), (-1,[235, 67]), (1,[35, 267]), (-1,[25, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(-1,[38, 178]), (-1,[18, 378]), (1,[78, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 9 0 3 5 7
def clause : Clause := [[(1,[35, 179]), (-1,[357, 19]), (-1,[57, 139]), (-1,[37, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [[(-1,[25, 678]), (-1,[258, 67]), (1,[58, 267]), (-1,[28, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 0 4 5 6
def clause : Clause := [[(-1,[45, 678]), (1,[456, 78]), (-1,[56, 478]), (-1,[46, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (-1,[68, 378]), (1,[78, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(-1,[458, 689]), (-1,[468, 589]), (1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 3 5 6 7 8
def clause : Clause := [[(-1,[567, 38]), (-1,[678, 35]), (-1,[578, 36]), (1,[568, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [93, 85, 67], ⟨24, true, (1141/4000)⟩⟩, ⟨.polynomial 1, [87, 84, 51], ⟨45, true, (20371/62500)⟩⟩, ⟨.polynomial 2, [27, 85, 77], ⟨567, false, (262127/1000000)⟩⟩, ⟨.polynomial 3, [74, 67, 57], ⟨123, true, (295799/1000000)⟩⟩, ⟨.polynomial 4, [71, 69, 53], ⟨245, true, (143519/500000)⟩⟩, ⟨.polynomial 5, [69, 67, 44], ⟨128, true, (88139/250000)⟩⟩, ⟨.polynomial 6, [59, 57, 43], ⟨139, true, (318361/1000000)⟩⟩, ⟨.polynomial 7, [102, 80, 99, 95, 36], ⟨28, true, (116393/1000000)⟩⟩]
def state0 : List Endpoint := [⟨28, true, (116393/1000000)⟩, ⟨139, true, (318361/1000000)⟩, ⟨128, true, (88139/250000)⟩, ⟨245, true, (143519/500000)⟩, ⟨123, true, (295799/1000000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨45, true, (20371/62500)⟩, ⟨24, true, (1141/4000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [99, 91, 98, 94, 36], ⟨36, true, (191077/1000000)⟩⟩, ⟨.polynomial 9, [0, 89, 96, 92, 41], ⟨69, true, (18977/200000)⟩⟩, ⟨.polynomial 10, [98, 66, 97, 67, 43], ⟨389, true, (8009/62500)⟩⟩, ⟨.polynomial 11, [7, 68, 81, 70, 21], ⟨234, true, (40949/200000)⟩⟩, ⟨.polynomial 11, [8, 69, 82, 71, 33], ⟨138, true, (137499/1000000)⟩⟩, ⟨.polynomial 12, [8, 54, 79, 60, 20], ⟨259, true, (166859/1000000)⟩⟩, ⟨.polynomial 13, [74, 55, 69, 61, 21], ⟨359, true, (180637/1000000)⟩⟩, ⟨.polynomial 14, [63, 56, 62, 57, 22], ⟨589, true, (68561/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (68561/500000)⟩, ⟨359, true, (180637/1000000)⟩, ⟨259, true, (166859/1000000)⟩, ⟨138, true, (137499/1000000)⟩, ⟨234, true, (40949/200000)⟩, ⟨389, true, (8009/62500)⟩, ⟨69, true, (18977/200000)⟩, ⟨36, true, (191077/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [85, 70, 80, 75, 35], ⟨146, true, (97807/500000)⟩⟩, ⟨.polynomial 16, [83, 71, 81, 72, 36], ⟨156, true, (158103/1000000)⟩⟩, ⟨.polynomial 17, [73, 56, 5, 61, 20], ⟨137, true, (121071/1000000)⟩⟩, ⟨.polynomial 18, [104, 84, 101, 86, 25], ⟨27, true, (12531/100000)⟩⟩, ⟨.polynomial 19, [105, 83, 98, 87, 54], ⟨147, true, (169993/1000000)⟩⟩, ⟨.polynomial 20, [99, 72, 95, 2, 51], ⟨179, true, (74277/500000)⟩⟩, ⟨.polynomial 21, [110, 70, 103, 79, 48], ⟨358, true, (10723/100000)⟩⟩, ⟨.polynomial 22, [110, 64, 99, 8, 32], ⟨59, true, (23577/200000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (23577/200000)⟩, ⟨358, true, (10723/100000)⟩, ⟨179, true, (74277/500000)⟩, ⟨147, true, (169993/1000000)⟩, ⟨27, true, (12531/100000)⟩, ⟨137, true, (121071/1000000)⟩, ⟨156, true, (158103/1000000)⟩, ⟨146, true, (97807/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [20, 110, 78, 23, 88, 115, 51], ⟨236, true, (140217/1000000)⟩⟩, ⟨.polynomial 24, [63, 115, 77, 109, 12, 107, 49], ⟨137, true, (66459/500000)⟩⟩, ⟨.polynomial 25, [78, 2, 15, 108, 77, 107, 58], ⟨789, true, (128251/1000000)⟩⟩, ⟨.polynomial 26, [82, 88, 68, 2, 12, 91, 36], ⟨256, true, (128421/1000000)⟩⟩, ⟨.polynomial 27, [26, 82, 111, 87, 114, 83, 59], ⟨456, true, (235307/1000000)⟩⟩, ⟨.polynomial 28, [112, 3, 104, 84, 111, 83, 60], ⟨567, true, (157021/1000000)⟩⟩, ⟨.polynomial 29, [105, 23, 104, 84, 20, 4, 61], ⟨679, true, (22051/200000)⟩⟩, ⟨.polynomial 30, [112, 82, 15, 120, 7, 83, 53], ⟨357, true, (14427/125000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (14427/125000)⟩, ⟨679, true, (22051/200000)⟩, ⟨567, true, (157021/1000000)⟩, ⟨456, true, (235307/1000000)⟩, ⟨256, true, (128421/1000000)⟩, ⟨789, true, (128251/1000000)⟩, ⟨137, true, (66459/500000)⟩, ⟨236, true, (140217/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [110, 21, 70, 119, 109, 83, 41], ⟨78, true, (91479/500000)⟩⟩, ⟨.polynomial 32, [12, 22, 71, 89, 79, 84, 42], ⟨478, true, (2893/25000)⟩⟩, ⟨.polynomial 33, [11, 113, 115, 88, 122, 16, 66], ⟨168, true, (26723/250000)⟩⟩, ⟨.polynomial 34, [125, 73, 12, 113, 123, 78, 59], ⟨137, true, (146809/1000000)⟩⟩, ⟨.polynomial 35, [104, 74, 81, 30, 103, 1, 40], ⟨267, true, (97723/1000000)⟩⟩, ⟨.polynomial 36, [127, 73, 14, 112, 125, 7, 61], ⟨367, true, (21397/200000)⟩⟩, ⟨.polynomial 37, [26, 76, 107, 90, 34, 4, 51], ⟨278, true, (141849/1000000)⟩⟩, ⟨.polynomial 38, [19, 124, 106], ⟨24, true, (31131/100000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (31131/100000)⟩, ⟨278, true, (141849/1000000)⟩, ⟨367, true, (21397/200000)⟩, ⟨267, true, (97723/1000000)⟩, ⟨137, true, (146809/1000000)⟩, ⟨168, true, (26723/250000)⟩, ⟨478, true, (2893/25000)⟩, ⟨78, true, (91479/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (31131/100000)⟩, ⟨278, true, (141849/1000000)⟩, ⟨367, true, (21397/200000)⟩, ⟨267, true, (97723/1000000)⟩, ⟨137, true, (146809/1000000)⟩, ⟨478, true, (2893/25000)⟩, ⟨78, true, (91479/500000)⟩, ⟨357, true, (14427/125000)⟩, ⟨679, true, (22051/200000)⟩, ⟨567, true, (157021/1000000)⟩, ⟨456, true, (235307/1000000)⟩, ⟨256, true, (128421/1000000)⟩, ⟨789, true, (128251/1000000)⟩, ⟨236, true, (140217/1000000)⟩, ⟨59, true, (23577/200000)⟩, ⟨358, true, (10723/100000)⟩, ⟨179, true, (74277/500000)⟩, ⟨27, true, (12531/100000)⟩, ⟨146, true, (97807/500000)⟩, ⟨589, true, (68561/500000)⟩, ⟨359, true, (180637/1000000)⟩, ⟨259, true, (166859/1000000)⟩, ⟨138, true, (137499/1000000)⟩, ⟨36, true, (191077/1000000)⟩, ⟨28, true, (116393/1000000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨789, false, (3256281152829/11000000000000)⟩, ⟨189, false, (9212427327/13750000000)⟩, ⟨158, false, (202545827073/250000000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨458, false, (291182196429/1000000000000)⟩, ⟨457, false, (11043289439/40000000000)⟩, ⟨145, false, (15743/40000)⟩, ⟨378, false, (43833130471/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨137, false, (159823162851/500000000000)⟩, ⟨347, false, (81972516903/250000000000)⟩, ⟨134, false, (166110341143/200000000000)⟩, ⟨345, false, (5723846573/15625000000)⟩, ⟨127, false, (517997167077/1000000000000)⟩, ⟨258, false, (161891209153/200000000000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨237, false, (90646209979/250000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨17, false, (59817555237/125000000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨57, false, (448126994769/1000000000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨45, false, (5825870323/10000000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨34, false, (192398511247/250000000000)⟩, ⟨24, false, (28884257211/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5719192069/20000000000)⟩, ⟨489, true, (697185381/5000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (140052688297/1000000000000)⟩, ⟨134, true, (24257/40000)⟩, ⟨345, true, (132507/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (83199/250000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨35, true, (5496017853/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 31, 32, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 75, 76, 78, 80, 81, 83, 84, 85, 87, 88, 91, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 109, 110, 112, 115, 116, 118, 119, 121, 123, 125, 126, 127, 128, 130, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 86, 11], ⟨25, true, (314421/1000000)⟩⟩, ⟨.polynomial 40, [24, 85, 67], ⟨13, true, (377077/1000000)⟩⟩, ⟨.polynomial 41, [90, 88, 12], ⟨45, true, (421307/1000000)⟩⟩, ⟨.polynomial 42, [91, 87, 21], ⟨14, true, (190807/500000)⟩⟩, ⟨.polynomial 43, [90, 85, 13], ⟨57, true, (343021/1000000)⟩⟩, ⟨.polynomial 44, [47, 82, 41], ⟨234, false, (23899/40000)⟩⟩, ⟨.polynomial 45, [19, 80, 72], ⟨123, true, (326217/1000000)⟩⟩, ⟨.polynomial 46, [81, 10, 65], ⟨127, true, (283723/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (283723/1000000)⟩, ⟨123, true, (326217/1000000)⟩, ⟨234, false, (23899/40000)⟩, ⟨57, true, (343021/1000000)⟩, ⟨14, true, (190807/500000)⟩, ⟨45, true, (421307/1000000)⟩, ⟨13, true, (377077/1000000)⟩, ⟨25, true, (314421/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [15, 10, 17], ⟨356, true, (189711/500000)⟩⟩, ⟨.polynomial 48, [44, 42, 66], ⟨138, false, (401979/1000000)⟩⟩, ⟨.polynomial 49, [14, 75, 26], ⟨139, true, (388363/1000000)⟩⟩, ⟨.polynomial 50, [73, 16, 67], ⟨468, true, (7543/25000)⟩⟩, ⟨.polynomial 51, [68, 20, 24], ⟨689, true, (165753/500000)⟩⟩, ⟨.polynomial 52, [11, 59], ⟨37, true, (200687/1000000)⟩⟩, ⟨.polynomial 53, [10, 64], ⟨15, true, (164289/1000000)⟩⟩, ⟨.polynomial 54, [8, 54], ⟨237, true, (40259/250000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (40259/250000)⟩, ⟨15, true, (164289/1000000)⟩, ⟨37, true, (200687/1000000)⟩, ⟨689, true, (165753/500000)⟩, ⟨468, true, (7543/25000)⟩, ⟨139, true, (388363/1000000)⟩, ⟨138, false, (401979/1000000)⟩, ⟨356, true, (189711/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [71, 93, 103, 33, 106, 95, 85], ⟨378, true, (48287/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [72, 94, 104, 34, 13, 95], ⟨147, true, (4329/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [71, 25, 13, 4, 107, 32], ⟨79, true, (30169/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 26, 14, 5, 101, 8, 78], ⟨179, true, (209791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 86, 104, 43, 26, 3, 77], ⟨678, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [72, 86, 2, 7, 18, 93, 84], ⟨457, true, (28821/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 87, 3, 8, 107, 37, 41], ⟨578, true, (90073/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [73, 33, 109, 111, 23, 22], ⟨26, true, (99887/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (99887/1000000)⟩, ⟨578, true, (90073/500000)⟩, ⟨457, true, (28821/200000)⟩, ⟨678, true, (107069/1000000)⟩, ⟨179, true, (209791/1000000)⟩, ⟨79, true, (30169/100000)⟩, ⟨147, true, (4329/25000)⟩, ⟨378, true, (48287/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [74, 34, 110, 112, 78, 62], ⟨346, false, (582367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [75, 35, 111, 113, 76, 93, 45], ⟨369, false, (489403/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [76, 36, 112, 114, 75, 56], ⟨468, false, (52423/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [77, 37, 113, 115, 74, 91], ⟨568, false, (579993/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [76, 37, 109, 114, 113, 34], ⟨68, true, (36399/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [77, 38, 110, 115, 122, 109, 13], ⟨236, true, (39221/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [78, 39, 111, 116, 75, 49, 56], ⟨689, false, (544109/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [77, 89, 112, 115, 121, 53, 14], ⟨368, true, (108147/1000000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (108147/1000000)⟩, ⟨689, false, (544109/1000000)⟩, ⟨236, true, (39221/250000)⟩, ⟨68, true, (36399/200000)⟩, ⟨568, false, (579993/1000000)⟩, ⟨468, false, (52423/100000)⟩, ⟨369, false, (489403/1000000)⟩, ⟨346, false, (582367/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [75, 98, 106, 2, 53, 52, 91], ⟨569, true, (29323/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 15, 25, 110, 112, 102, 55], ⟨378, true, (97941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [74, 11, 35, 109, 107, 1, 21], ⟨679, true, (124659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [10, 97, 37, 105, 55, 98, 2], ⟨579, true, (28209/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 3,5, false⟩, [70, 16, 101, 40, 103, 56], ⟨357, true, (123609/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 2, 102, 39, 106, 25, 98], ⟨478, true, (142813/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [11, 17, 0, 100, 38, 14, 62], ⟨27, true, (36499/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [67, 96, 16, 99, 119, 32, 118], ⟨237, true, (86191/500000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (86191/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨478, true, (142813/1000000)⟩, ⟨357, true, (123609/1000000)⟩, ⟨579, true, (28209/250000)⟩, ⟨679, true, (124659/1000000)⟩, ⟨378, true, (97941/1000000)⟩, ⟨569, true, (29323/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (86191/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨478, true, (142813/1000000)⟩, ⟨357, true, (123609/1000000)⟩, ⟨579, true, (28209/250000)⟩, ⟨378, true, (97941/1000000)⟩, ⟨569, true, (29323/250000)⟩, ⟨368, true, (108147/1000000)⟩, ⟨689, false, (544109/1000000)⟩, ⟨236, true, (39221/250000)⟩, ⟨68, true, (36399/200000)⟩, ⟨568, false, (579993/1000000)⟩, ⟨369, false, (489403/1000000)⟩, ⟨26, true, (99887/1000000)⟩, ⟨578, true, (90073/500000)⟩, ⟨457, true, (28821/200000)⟩, ⟨678, true, (107069/1000000)⟩, ⟨179, true, (209791/1000000)⟩, ⟨15, true, (164289/1000000)⟩, ⟨138, false, (401979/1000000)⟩, ⟨356, true, (189711/500000)⟩, ⟨234, false, (23899/40000)⟩, ⟨57, true, (343021/1000000)⟩, ⟨14, true, (190807/500000)⟩, ⟨45, true, (421307/1000000)⟩, ⟨137, true, (146809/1000000)⟩, ⟨567, true, (157021/1000000)⟩, ⟨256, true, (128421/1000000)⟩, ⟨59, true, (23577/200000)⟩, ⟨146, true, (97807/500000)⟩, ⟨589, true, (68561/500000)⟩, ⟨359, true, (180637/1000000)⟩, ⟨36, true, (191077/1000000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨189, false, (9212427327/13750000000)⟩, ⟨158, false, (202545827073/250000000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨457, false, (11043289439/40000000000)⟩, ⟨145, false, (15743/40000)⟩, ⟨134, false, (166110341143/200000000000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨57, false, (448126994769/1000000000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨45, false, (5825870323/10000000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨34, false, (192398511247/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5719192069/20000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24257/40000)⟩, ⟨345, true, (132507/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨35, true, (5496017853/7812500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 25, 30, 31, 34, 35, 36, 37, 44, 49, 51, 54, 58, 59, 60, 63, 65, 67, 68, 69, 71, 72, 77, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 52, 14, 55, 20, 60, 7], ⟨367, true, (16403/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [12, 17, 15, 27, 83, 33, 82], ⟨37, true, (30921/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [13, 18, 16, 28, 79, 12], ⟨78, true, (92321/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [14, 19, 17, 29, 33, 11], ⟨789, false, (54209/200000)⟩⟩, ⟨.polynomial 55, [77, 3], ⟨35, true, (365537/500000)⟩⟩, ⟨.polynomial 56, [78, 4], ⟨39, true, (365537/500000)⟩⟩, ⟨.polynomial 0, [7, 85, 76], ⟨24, true, (82999/250000)⟩⟩, ⟨.polynomial 57, [20, 85, 34], ⟨25, true, (80327/250000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (80327/250000)⟩, ⟨24, true, (82999/250000)⟩, ⟨39, true, (365537/500000)⟩, ⟨35, true, (365537/500000)⟩, ⟨789, false, (54209/200000)⟩, ⟨78, true, (92321/500000)⟩, ⟨37, true, (30921/125000)⟩, ⟨367, true, (16403/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [30, 5, 22], ⟨58, true, (707809/1000000)⟩⟩, ⟨.polynomial 59, [9, 77, 12], ⟨235, true, (388991/1000000)⟩⟩, ⟨.polynomial 3, [19, 77, 70], ⟨123, true, (85721/250000)⟩⟩, ⟨.polynomial 4, [81, 79, 26], ⟨245, true, (66021/200000)⟩⟩, ⟨.polynomial 6, [37, 71, 29], ⟨139, true, (281/625)⟩⟩, ⟨.polynomial 60, [69, 15, 29], ⟨468, true, (171441/500000)⟩⟩, ⟨.polynomial 61, [69, 28, 66], ⟨158, true, (111821/200000)⟩⟩, ⟨.polynomial 62, [41, 29, 31], ⟨568, true, (111059/250000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (111059/250000)⟩, ⟨158, true, (111821/200000)⟩, ⟨468, true, (171441/500000)⟩, ⟨139, true, (281/625)⟩, ⟨245, true, (66021/200000)⟩, ⟨123, true, (85721/250000)⟩, ⟨235, true, (388991/1000000)⟩, ⟨58, true, (707809/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [9, 94, 8, 96, 63], ⟨26, true, (3259/31250)⟩⟩, ⟨.polynomial 64, [12, 90, 15, 95, 62], ⟨36, true, (12691/62500)⟩⟩, ⟨.polynomial 9, [0, 46, 12, 96, 68], ⟨69, true, (6623/62500)⟩⟩, ⟨.polynomial 65, [17, 47, 13, 41, 69], ⟨79, true, (322693/1000000)⟩⟩, ⟨.polynomial 10, [101, 82, 14, 83, 71], ⟨389, true, (8289/62500)⟩⟩, ⟨.polynomial 66, [16, 80, 19, 52, 69], ⟨357, true, (135643/1000000)⟩⟩, ⟨.polynomial 11, [11, 85, 94, 86, 41], ⟨234, true, (219627/1000000)⟩⟩, ⟨.polynomial 11, [12, 86, 95, 87, 44], ⟨138, true, (36941/250000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (36941/250000)⟩, ⟨234, true, (219627/1000000)⟩, ⟨357, true, (135643/1000000)⟩, ⟨389, true, (8289/62500)⟩, ⟨79, true, (322693/1000000)⟩, ⟨69, true, (6623/62500)⟩, ⟨36, true, (12691/62500)⟩, ⟨26, true, (3259/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [48, 78, 42, 81, 62], ⟨59, true, (138373/1000000)⟩⟩, ⟨.polynomial 12, [13, 79, 94, 82, 63], ⟨259, true, (35407/200000)⟩⟩, ⟨.polynomial 14, [84, 80, 83, 11, 64], ⟨589, true, (154089/1000000)⟩⟩, ⟨.polynomial 68, [105, 43, 100, 11, 60], ⟨68, true, (195597/1000000)⟩⟩, ⟨.polynomial 18, [107, 96, 50, 98, 65], ⟨27, true, (36719/250000)⟩⟩, ⟨.polynomial 21, [110, 87, 20, 92, 75], ⟨358, true, (5453/50000)⟩⟩, ⟨.polynomial 69, [36, 113, 96, 25, 4, 12, 78], ⟨256, true, (69129/500000)⟩⟩, ⟨.polynomial 70, [99, 25, 35, 114, 5, 29, 81], ⟨279, true, (140953/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (140953/1000000)⟩, ⟨256, true, (69129/500000)⟩, ⟨358, true, (5453/50000)⟩, ⟨27, true, (36719/250000)⟩, ⟨68, true, (195597/1000000)⟩, ⟨589, true, (154089/1000000)⟩, ⟨259, true, (35407/200000)⟩, ⟨59, true, (138373/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [92, 23, 39, 50, 8, 110, 82], ⟨168, true, (112203/1000000)⟩⟩, ⟨.polynomial 24, [85, 28, 38, 51, 9, 55, 77], ⟨137, true, (154227/1000000)⟩⟩, ⟨.polynomial 72, [0, 9, 93, 52, 21, 56, 84], ⟨179, true, (27499/125000)⟩⟩, ⟨.polynomial 25, [40, 10, 14, 57, 94, 26, 85], ⟨789, true, (28789/200000)⟩⟩, ⟨.polynomial 27, [60, 96, 114, 100, 116, 97, 85], ⟨456, true, (249653/1000000)⟩⟩, ⟨.polynomial 28, [115, 3, 110, 98, 59, 97, 86], ⟨567, true, (2654/15625)⟩⟩, ⟨.polynomial 28, [116, 4, 111, 99, 60, 98, 71], ⟨13, true, (400627/1000000)⟩⟩, ⟨.polynomial 29, [112, 26, 19, 99, 20, 5, 88], ⟨679, true, (35651/250000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (35651/250000)⟩, ⟨13, true, (400627/1000000)⟩, ⟨567, true, (2654/15625)⟩, ⟨456, true, (249653/1000000)⟩, ⟨789, true, (28789/200000)⟩, ⟨179, true, (27499/125000)⟩, ⟨137, true, (154227/1000000)⟩, ⟨168, true, (112203/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨679, true, (35651/250000)⟩, ⟨13, true, (400627/1000000)⟩, ⟨567, true, (2654/15625)⟩, ⟨456, true, (249653/1000000)⟩, ⟨789, true, (28789/200000)⟩, ⟨179, true, (27499/125000)⟩, ⟨137, true, (154227/1000000)⟩, ⟨168, true, (112203/1000000)⟩, ⟨279, true, (140953/1000000)⟩, ⟨256, true, (69129/500000)⟩, ⟨358, true, (5453/50000)⟩, ⟨27, true, (36719/250000)⟩, ⟨68, true, (195597/1000000)⟩, ⟨589, true, (154089/1000000)⟩, ⟨59, true, (138373/1000000)⟩, ⟨138, true, (36941/250000)⟩, ⟨234, true, (219627/1000000)⟩, ⟨357, true, (135643/1000000)⟩, ⟨389, true, (8289/62500)⟩, ⟨69, true, (6623/62500)⟩, ⟨36, true, (12691/62500)⟩, ⟨26, true, (3259/31250)⟩, ⟨468, true, (171441/500000)⟩, ⟨139, true, (281/625)⟩, ⟨123, true, (85721/250000)⟩, ⟨235, true, (388991/1000000)⟩, ⟨25, true, (80327/250000)⟩, ⟨39, true, (365537/500000)⟩, ⟨789, false, (54209/200000)⟩, ⟨37, true, (30921/125000)⟩, ⟨367, true, (16403/125000)⟩, ⟨237, true, (86191/500000)⟩, ⟨378, true, (97941/1000000)⟩, ⟨689, false, (544109/1000000)⟩, ⟨369, false, (489403/1000000)⟩, ⟨578, true, (90073/500000)⟩, ⟨678, true, (107069/1000000)⟩, ⟨14, true, (190807/500000)⟩, ⟨146, true, (97807/500000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨189, false, (9212427327/13750000000)⟩, ⟨158, false, (202545827073/250000000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨145, false, (15743/40000)⟩, ⟨134, false, (166110341143/200000000000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨57, false, (448126994769/1000000000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨45, false, (5825870323/10000000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨34, false, (192398511247/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5719192069/20000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132507/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 30, 32, 34, 36, 38, 39, 40, 45, 48, 52, 54, 56, 63, 69, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [37, 64, 78, 67, 81, 23, 53], ⟨147, true, (38483/200000)⟩⟩, ⟨.polynomial 74, [77, 19, 37, 28, 13, 65, 35], ⟨78, true, (222311/1000000)⟩⟩, ⟨.polynomial 75, [63, 20, 38, 69, 24, 66, 36], ⟨478, true, (155073/1000000)⟩⟩, ⟨.polynomial 76, [87, 5, 28, 79, 29, 33, 58], ⟨267, true, (21703/200000)⟩⟩, ⟨.polynomial 37, [20, 61, 78, 36, 28, 1, 48], ⟨278, true, (170451/1000000)⟩⟩, ⟨.polynomial 38, [16, 86, 78], ⟨24, true, (83219/250000)⟩⟩, ⟨.polynomial 39, [27, 86, 15], ⟨25, true, (167773/500000)⟩⟩, ⟨.polynomial 77, [62, 8, 73], ⟨15, true, (165083/1000000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (165083/1000000)⟩, ⟨25, true, (167773/500000)⟩, ⟨24, true, (83219/250000)⟩, ⟨278, true, (170451/1000000)⟩, ⟨267, true, (21703/200000)⟩, ⟨478, true, (155073/1000000)⟩, ⟨78, true, (222311/1000000)⟩, ⟨147, true, (38483/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [90, 88, 11], ⟨45, true, (435653/1000000)⟩⟩, ⟨.polynomial 43, [89, 85, 11], ⟨57, true, (22241/62500)⟩⟩, ⟨.polynomial 78, [0, 8, 45], ⟨58, true, (758313/1000000)⟩⟩, ⟨.polynomial 78, [1, 60, 9], ⟨578, false, (73913/250000)⟩⟩, ⟨.polynomial 79, [88, 31, 12], ⟨79, true, (85393/250000)⟩⟩, ⟨.polynomial 80, [44, 21, 77], ⟨239, true, (81267/200000)⟩⟩, ⟨.polynomial 81, [87, 10, 75], ⟨246, true, (58903/200000)⟩⟩, ⟨.polynomial 46, [85, 11, 73], ⟨127, true, (58903/200000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (58903/200000)⟩, ⟨246, true, (58903/200000)⟩, ⟨239, true, (81267/200000)⟩, ⟨79, true, (85393/250000)⟩, ⟨578, false, (73913/250000)⟩, ⟨58, true, (758313/1000000)⟩, ⟨57, true, (22241/62500)⟩, ⟨45, true, (435653/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [33, 46, 18], ⟨356, true, (436723/1000000)⟩⟩, ⟨.polynomial 49, [23, 81, 22], ⟨139, true, (467219/1000000)⟩⟩, ⟨.polynomial 50, [79, 15, 54], ⟨468, true, (177571/500000)⟩⟩, ⟨.polynomial 82, [0, 52], ⟨489, true, (133/800)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [75, 3, 100, 40, 47, 34], ⟨69, true, (27691/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [76, 38, 11, 50, 76], ⟨37, false, (187997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 39, 12, 51, 99, 4, 81], ⟨179, true, (246509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 88, 102, 43, 21, 55, 80], ⟨678, true, (56597/500000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (56597/500000)⟩, ⟨179, true, (246509/1000000)⟩, ⟨37, false, (187997/500000)⟩, ⟨69, true, (27691/250000)⟩, ⟨489, true, (133/800)⟩, ⟨468, true, (177571/500000)⟩, ⟨139, true, (467219/1000000)⟩, ⟨356, true, (436723/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [77, 88, 11, 53, 13, 34, 37], ⟨578, true, (195159/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [77, 28, 105, 107, 19, 18], ⟨26, true, (53351/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [76, 28, 102, 106, 15, 24], ⟨68, true, (203509/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [77, 29, 103, 107, 76, 15], ⟨568, false, (71561/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [78, 30, 104, 108, 76, 41, 56], ⟨689, false, (535403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 4, 27, 19, 78], ⟨78, false, (80701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [78, 34, 17, 28, 21, 93, 92], ⟨457, true, (29889/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 69, 101, 16, 106, 99, 46], ⟨368, true, (112259/1000000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (112259/1000000)⟩, ⟨457, true, (29889/200000)⟩, ⟨78, false, (80701/250000)⟩, ⟨689, false, (535403/1000000)⟩, ⟨568, false, (71561/125000)⟩, ⟨68, true, (203509/1000000)⟩, ⟨26, true, (53351/500000)⟩, ⟨578, true, (195159/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨368, true, (112259/1000000)⟩, ⟨457, true, (29889/200000)⟩, ⟨78, false, (80701/250000)⟩, ⟨689, false, (535403/1000000)⟩, ⟨568, false, (71561/125000)⟩, ⟨68, true, (203509/1000000)⟩, ⟨26, true, (53351/500000)⟩, ⟨578, true, (195159/1000000)⟩, ⟨678, true, (56597/500000)⟩, ⟨179, true, (246509/1000000)⟩, ⟨37, false, (187997/500000)⟩, ⟨69, true, (27691/250000)⟩, ⟨489, true, (133/800)⟩, ⟨468, true, (177571/500000)⟩, ⟨356, true, (436723/1000000)⟩, ⟨127, true, (58903/200000)⟩, ⟨239, true, (81267/200000)⟩, ⟨57, true, (22241/62500)⟩, ⟨45, true, (435653/1000000)⟩, ⟨15, true, (165083/1000000)⟩, ⟨278, true, (170451/1000000)⟩, ⟨78, true, (222311/1000000)⟩, ⟨147, true, (38483/200000)⟩, ⟨679, true, (35651/250000)⟩, ⟨567, true, (2654/15625)⟩, ⟨789, true, (28789/200000)⟩, ⟨137, true, (154227/1000000)⟩, ⟨168, true, (112203/1000000)⟩, ⟨256, true, (69129/500000)⟩, ⟨59, true, (138373/1000000)⟩, ⟨138, true, (36941/250000)⟩, ⟨357, true, (135643/1000000)⟩, ⟨36, true, (12691/62500)⟩, ⟨123, true, (85721/250000)⟩, ⟨39, true, (365537/500000)⟩, ⟨367, true, (16403/125000)⟩, ⟨369, false, (489403/1000000)⟩, ⟨14, true, (190807/500000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨189, false, (9212427327/13750000000)⟩, ⟨158, false, (202545827073/250000000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨145, false, (15743/40000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨57, false, (448126994769/1000000000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨34, false, (192398511247/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5719192069/20000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132507/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 22, 23, 24, 27, 30, 31, 32, 34, 36, 38, 39, 41, 46, 47, 49, 52, 56, 59, 62, 66, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 22, 15, 70, 71, 65, 30], ⟨378, true, (99081/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [37, 24, 62, 36, 66, 14, 13], ⟨478, true, (81227/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 56, 9, 59, 16, 64, 2], ⟨367, true, (139253/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [42, 28, 12, 57, 36, 74, 19], ⟨237, true, (190179/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 29, 27, 12, 36, 83, 38], ⟨37, true, (67257/250000)⟩⟩, ⟨.polynomial 56, [77, 2], ⟨39, true, (739103/1000000)⟩⟩, ⟨.polynomial 57, [12, 82, 34], ⟨25, true, (8449/25000)⟩⟩, ⟨.polynomial 83, [2, 24, 38], ⟨35, true, (760527/1000000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (760527/1000000)⟩, ⟨25, true, (8449/25000)⟩, ⟨39, true, (739103/1000000)⟩, ⟨37, true, (67257/250000)⟩, ⟨237, true, (190179/1000000)⟩, ⟨367, true, (139253/1000000)⟩, ⟨478, true, (81227/500000)⟩, ⟨378, true, (99081/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [25, 29, 15], ⟨58, true, (386663/500000)⟩⟩, ⟨.polynomial 84, [84, 14, 36], ⟨18, true, (51089/125000)⟩⟩, ⟨.polynomial 85, [82, 21, 33], ⟨79, true, (5412/15625)⟩⟩, ⟨.polynomial 4, [81, 79, 12], ⟨245, true, (67089/200000)⟩⟩, ⟨.polynomial 86, [80, 32, 19], ⟨258, true, (45861/100000)⟩⟩, ⟨.polynomial 6, [39, 74, 22], ⟨139, true, (61717/125000)⟩⟩, ⟨.polynomial 60, [72, 12, 22], ⟨468, true, (46081/125000)⟩⟩, ⟨.polynomial 61, [72, 22, 69], ⟨158, true, (287059/500000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (287059/500000)⟩, ⟨468, true, (46081/125000)⟩, ⟨139, true, (61717/125000)⟩, ⟨258, true, (45861/100000)⟩, ⟨245, true, (67089/200000)⟩, ⟨79, true, (5412/15625)⟩, ⟨18, true, (51089/125000)⟩, ⟨58, true, (386663/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [40, 23, 24], ⟨568, true, (478209/1000000)⟩⟩, ⟨.polynomial 87, [97, 8, 10, 96, 69], ⟨28, true, (25557/200000)⟩⟩, ⟨.polynomial 64, [10, 90, 13, 94, 66], ⟨36, true, (6677/31250)⟩⟩, ⟨.polynomial 9, [0, 48, 13, 95, 71], ⟨69, true, (113317/1000000)⟩⟩, ⟨.polynomial 88, [12, 85, 99, 86, 73], ⟨358, true, (111739/1000000)⟩⟩, ⟨.polynomial 10, [100, 85, 15, 86, 74], ⟨389, true, (66797/500000)⟩⟩, ⟨.polynomial 89, [14, 82, 40, 1, 69], ⟨345, true, (136651/1000000)⟩⟩, ⟨.polynomial 67, [41, 79, 42, 82, 65], ⟨59, true, (141951/1000000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (141951/1000000)⟩, ⟨345, true, (136651/1000000)⟩, ⟨389, true, (66797/500000)⟩, ⟨358, true, (111739/1000000)⟩, ⟨69, true, (113317/1000000)⟩, ⟨36, true, (6677/31250)⟩, ⟨28, true, (25557/200000)⟩, ⟨568, true, (478209/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨59, true, (141951/1000000)⟩, ⟨345, true, (136651/1000000)⟩, ⟨389, true, (66797/500000)⟩, ⟨69, true, (113317/1000000)⟩, ⟨36, true, (6677/31250)⟩, ⟨28, true, (25557/200000)⟩, ⟨568, true, (478209/1000000)⟩, ⟨158, true, (287059/500000)⟩, ⟨468, true, (46081/125000)⟩, ⟨139, true, (61717/125000)⟩, ⟨258, true, (45861/100000)⟩, ⟨245, true, (67089/200000)⟩, ⟨79, true, (5412/15625)⟩, ⟨18, true, (51089/125000)⟩, ⟨58, true, (386663/500000)⟩, ⟨35, true, (760527/1000000)⟩, ⟨25, true, (8449/25000)⟩, ⟨39, true, (739103/1000000)⟩, ⟨37, true, (67257/250000)⟩, ⟨237, true, (190179/1000000)⟩, ⟨367, true, (139253/1000000)⟩, ⟨378, true, (99081/1000000)⟩, ⟨368, true, (112259/1000000)⟩, ⟨78, false, (80701/250000)⟩, ⟨689, false, (535403/1000000)⟩, ⟨568, false, (71561/125000)⟩, ⟨578, true, (195159/1000000)⟩, ⟨678, true, (56597/500000)⟩, ⟨37, false, (187997/500000)⟩, ⟨57, true, (22241/62500)⟩, ⟨45, true, (435653/1000000)⟩, ⟨15, true, (165083/1000000)⟩, ⟨78, true, (222311/1000000)⟩, ⟨369, false, (489403/1000000)⟩, ⟨14, true, (190807/500000)⟩, ⟨567, false, (262127/1000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨145, false, (15743/40000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨48, false, (701811/1000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨349, true, (650766244269/2200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3352871059/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 31, 32, 34, 41, 42, 43, 45, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [11, 49, 60, 51, 37], ⟨259, true, (178297/1000000)⟩⟩, ⟨.polynomial 14, [53, 50, 52, 8, 38], ⟨589, true, (39409/250000)⟩⟩, ⟨.polynomial 68, [69, 29, 65, 8, 37], ⟨68, true, (209823/1000000)⟩⟩, ⟨.polynomial 90, [35, 56, 15, 24, 31], ⟨789, true, (146261/1000000)⟩⟩, ⟨.polynomial 91, [33, 31, 67, 30, 27], ⟨567, true, (181009/1000000)⟩⟩, ⟨.polynomial 92, [68, 1, 17, 32, 28], ⟨679, true, (81797/500000)⟩⟩, ⟨.polynomial 21, [76, 58, 20, 63, 49], ⟨358, true, (58871/500000)⟩⟩, ⟨.polynomial 93, [77, 54, 20, 28, 30], ⟨138, true, (158639/1000000)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (158639/1000000)⟩, ⟨358, true, (58871/500000)⟩, ⟨679, true, (81797/500000)⟩, ⟨567, true, (181009/1000000)⟩, ⟨789, true, (146261/1000000)⟩, ⟨68, true, (209823/1000000)⟩, ⟨589, true, (39409/250000)⟩, ⟨259, true, (178297/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 94, [64, 57, 17, 59, 44], ⟨359, true, (46641/250000)⟩⟩, ⟨.polynomial 24, [56, 24, 30, 40, 1, 38, 51], ⟨137, true, (32853/200000)⟩⟩, ⟨.polynomial 25, [31, 10, 12, 39, 63, 24, 56], ⟨789, true, (153919/1000000)⟩⟩, ⟨.polynomial 28, [78, 1, 74, 66, 40, 65, 46], ⟨13, true, (204371/500000)⟩⟩, ⟨.polynomial 30, [26, 65, 10, 30, 12, 33, 53], ⟨357, true, (36733/250000)⟩⟩, ⟨.polynomial 73, [47, 66, 78, 69, 81, 22, 57], ⟨147, true, (197357/1000000)⟩⟩, ⟨.polynomial 74, [77, 16, 41, 31, 11, 67, 47], ⟨78, true, (47241/200000)⟩⟩, ⟨.polynomial 75, [65, 17, 42, 71, 23, 68, 48], ⟨478, true, (32771/200000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (32771/200000)⟩, ⟨78, true, (47241/200000)⟩, ⟨147, true, (197357/1000000)⟩, ⟨357, true, (36733/250000)⟩, ⟨13, true, (204371/500000)⟩, ⟨789, true, (153919/1000000)⟩, ⟨137, true, (32853/200000)⟩, ⟨359, true, (46641/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 95, [3, 80, 45, 25, 34, 65, 62], ⟨179, true, (247129/1000000)⟩⟩, ⟨.polynomial 96, [33, 44, 27, 80, 22, 12, 59], ⟨267, true, (59529/500000)⟩⟩, ⟨.polynomial 97, [33, 45, 5, 15, 47, 40, 43], ⟨37, true, (54801/200000)⟩⟩, ⟨.polynomial 98, [49, 46, 86, 3, 88, 45, 42], ⟨456, true, (256197/1000000)⟩⟩, ⟨.polynomial 77, [66, 8, 75], ⟨15, true, (86599/500000)⟩⟩, ⟨.polynomial 99, [2, 50, 8], ⟨35, true, (776793/1000000)⟩⟩, ⟨.polynomial 41, [91, 89, 2], ⟨45, true, (442197/1000000)⟩⟩, ⟨.polynomial 43, [90, 86, 18], ⟨57, true, (367009/1000000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (367009/1000000)⟩, ⟨45, true, (442197/1000000)⟩, ⟨35, true, (776793/1000000)⟩, ⟨15, true, (86599/500000)⟩, ⟨456, true, (256197/1000000)⟩, ⟨37, true, (54801/200000)⟩, ⟨267, true, (59529/500000)⟩, ⟨179, true, (247129/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨57, true, (367009/1000000)⟩, ⟨45, true, (442197/1000000)⟩, ⟨35, true, (776793/1000000)⟩, ⟨15, true, (86599/500000)⟩, ⟨37, true, (54801/200000)⟩, ⟨267, true, (59529/500000)⟩, ⟨179, true, (247129/1000000)⟩, ⟨478, true, (32771/200000)⟩, ⟨78, true, (47241/200000)⟩, ⟨147, true, (197357/1000000)⟩, ⟨357, true, (36733/250000)⟩, ⟨789, true, (153919/1000000)⟩, ⟨137, true, (32853/200000)⟩, ⟨359, true, (46641/250000)⟩, ⟨138, true, (158639/1000000)⟩, ⟨358, true, (58871/500000)⟩, ⟨679, true, (81797/500000)⟩, ⟨567, true, (181009/1000000)⟩, ⟨589, true, (39409/250000)⟩, ⟨259, true, (178297/1000000)⟩, ⟨59, true, (141951/1000000)⟩, ⟨345, true, (136651/1000000)⟩, ⟨69, true, (113317/1000000)⟩, ⟨36, true, (6677/31250)⟩, ⟨39, true, (739103/1000000)⟩, ⟨237, true, (190179/1000000)⟩, ⟨367, true, (139253/1000000)⟩, ⟨378, true, (99081/1000000)⟩, ⟨689, false, (535403/1000000)⟩, ⟨578, true, (195159/1000000)⟩, ⟨678, true, (56597/500000)⟩, ⟨149, false, (15743/40000)⟩, ⟨145, false, (15743/40000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨123, false, (618254865631/1000000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨13, false, (77282348891/125000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (39496841323/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 41, 43, 44, 45, 48, 50, 51, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 90, 91, 93, 94, 95] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [0, 8, 29], ⟨58, true, (798373/1000000)⟩⟩, ⟨.polynomial 78, [1, 38, 9], ⟨578, false, (54121/200000)⟩⟩, ⟨.polynomial 79, [57, 24, 18], ⟨79, true, (369911/1000000)⟩⟩, ⟨.polynomial 100, [11, 0, 14], ⟨89, true, (152007/200000)⟩⟩, ⟨.polynomial 101, [29, 56, 14], ⟨235, true, (430111/1000000)⟩⟩, ⟨.polynomial 46, [56, 10, 47], ⟨127, true, (152529/500000)⟩⟩, ⟨.polynomial 47, [16, 32, 23], ⟨356, true, (233597/500000)⟩⟩, ⟨.polynomial 49, [19, 54, 13], ⟨139, true, (252197/500000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (252197/500000)⟩, ⟨356, true, (233597/500000)⟩, ⟨127, true, (152529/500000)⟩, ⟨235, true, (430111/1000000)⟩, ⟨89, true, (152007/200000)⟩, ⟨79, true, (369911/1000000)⟩, ⟨578, false, (54121/200000)⟩, ⟨58, true, (798373/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 102, [34, 55, 24], ⟨369, true, (395847/1000000)⟩⟩, ⟨.polynomial 50, [53, 16, 39], ⟨468, true, (370049/1000000)⟩⟩, ⟨.polynomial 103, [27, 39, 40], ⟨568, true, (244681/500000)⟩⟩, ⟨.polynomial 51, [41, 27, 22], ⟨689, true, (430707/1000000)⟩⟩, ⟨.polynomial 82, [2, 40], ⟨489, true, (88189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [53, 6, 71, 36, 37, 33], ⟨69, true, (57099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [54, 24, 14, 18, 54], ⟨37, false, (22097/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [55, 25, 15, 19, 53, 28], ⟨379, false, (31587/200000)⟩⟩]
def state26 : List Endpoint := [⟨379, false, (31587/200000)⟩, ⟨37, false, (22097/62500)⟩, ⟨69, true, (57099/500000)⟩, ⟨489, true, (88189/500000)⟩, ⟨689, true, (430707/1000000)⟩, ⟨568, true, (244681/500000)⟩, ⟨468, true, (370049/1000000)⟩, ⟨369, true, (395847/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [56, 26, 16, 20, 19, 65], ⟨157, true, (296693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 27, 17, 21, 73, 9, 60], ⟨179, true, (267047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 66, 75, 41, 26, 45, 59], ⟨678, true, (23091/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [57, 10, 5, 42, 20, 40, 64], ⟨456, true, (265409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [58, 67, 17, 24, 60, 40], ⟨57, false, (43739/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [59, 68, 18, 25, 23, 34], ⟨357, true, (148509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [60, 69, 19, 26, 21, 37, 40], ⟨578, true, (3236/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [2, 40, 78, 81, 25, 27], ⟨36, true, (8937/40000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (8937/40000)⟩, ⟨578, true, (3236/15625)⟩, ⟨357, true, (148509/1000000)⟩, ⟨57, false, (43739/100000)⟩, ⟨456, true, (265409/1000000)⟩, ⟨678, true, (23091/200000)⟩, ⟨179, true, (267047/1000000)⟩, ⟨157, true, (296693/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 41, 79, 82, 23, 32], ⟨68, true, (219977/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [4, 42, 80, 83, 86, 20, 50], ⟨236, true, (9267/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [5, 43, 81, 84, 11, 4], ⟨367, false, (42907/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [6, 44, 82, 85, 65, 40, 11], ⟨369, false, (94267/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [7, 45, 83, 86, 65, 26], ⟨568, false, (279883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 18, 4, 87, 49, 25], ⟨69, true, (933/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [67, 7, 38, 30, 67], ⟨78, false, (149853/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 79, 82, 5, 50, 44, 74], ⟨569, true, (3747/31250)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (3747/31250)⟩, ⟨78, false, (149853/500000)⟩, ⟨69, true, (933/8000)⟩, ⟨568, false, (279883/500000)⟩, ⟨369, false, (94267/200000)⟩, ⟨367, false, (42907/250000)⟩, ⟨236, true, (9267/50000)⟩, ⟨68, true, (219977/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨569, true, (3747/31250)⟩, ⟨78, false, (149853/500000)⟩, ⟨69, true, (933/8000)⟩, ⟨568, false, (279883/500000)⟩, ⟨369, false, (94267/200000)⟩, ⟨367, false, (42907/250000)⟩, ⟨68, true, (219977/1000000)⟩, ⟨36, true, (8937/40000)⟩, ⟨578, true, (3236/15625)⟩, ⟨357, true, (148509/1000000)⟩, ⟨456, true, (265409/1000000)⟩, ⟨678, true, (23091/200000)⟩, ⟨179, true, (267047/1000000)⟩, ⟨157, true, (296693/1000000)⟩, ⟨489, true, (88189/500000)⟩, ⟨689, true, (430707/1000000)⟩, ⟨468, true, (370049/1000000)⟩, ⟨127, true, (152529/500000)⟩, ⟨58, true, (798373/1000000)⟩, ⟨57, true, (367009/1000000)⟩, ⟨35, true, (776793/1000000)⟩, ⟨15, true, (86599/500000)⟩, ⟨147, true, (197357/1000000)⟩, ⟨789, true, (153919/1000000)⟩, ⟨359, true, (46641/250000)⟩, ⟨138, true, (158639/1000000)⟩, ⟨358, true, (58871/500000)⟩, ⟨679, true, (81797/500000)⟩, ⟨567, true, (181009/1000000)⟩, ⟨367, true, (139253/1000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨145, false, (15743/40000)⟩, ⟨124, false, (16749132327/20000000000)⟩, ⟨235, false, (737003/1000000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨58, false, (873819/1000000)⟩, ⟨39, false, (830659355167/1000000000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (115201612647/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 19, 20, 22, 26, 31, 32, 34, 35, 41, 43, 45, 46, 47, 48, 49, 58, 63, 64, 65, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 82, 85, 86, 87, 90, 91, 92, 93] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [32, 22, 17, 45, 46, 44, 25], ⟨378, true, (100289/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [5, 28, 44, 30, 45, 17, 15], ⟨478, true, (86149/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [5, 13, 10, 30, 22, 9, 52], ⟨37, true, (291699/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [6, 14, 11, 31, 21, 9], ⟨78, true, (30757/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [7, 15, 12, 32, 7], ⟨567, false, (237207/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 6,9, true⟩, [8, 16, 13, 33, 5, 20], ⟨679, true, (82003/500000)⟩⟩, ⟨.polynomial 83, [3, 25, 15], ⟨35, true, (807217/1000000)⟩⟩, ⟨.polynomial 83, [44, 26, 16], ⟨37, false, (14079/40000)⟩⟩]
def state29 : List Endpoint := [⟨37, false, (14079/40000)⟩, ⟨35, true, (807217/1000000)⟩, ⟨679, true, (82003/500000)⟩, ⟨567, false, (237207/1000000)⟩, ⟨78, true, (30757/125000)⟩, ⟨37, true, (291699/1000000)⟩, ⟨478, true, (86149/500000)⟩, ⟨378, true, (100289/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 1, [57, 56, 18], ⟨45, true, (451409/1000000)⟩⟩, ⟨.polynomial 58, [28, 5, 17], ⟨58, true, (820169/1000000)⟩⟩, ⟨.polynomial 58, [45, 6, 18], ⟨57, false, (420659/1000000)⟩⟩, ⟨.polynomial 85, [58, 13, 5], ⟨79, true, (373631/1000000)⟩⟩, ⟨.polynomial 104, [8, 0, 35], ⟨89, true, (386803/500000)⟩⟩, ⟨.polynomial 60, [53, 11, 24], ⟨468, true, (380753/1000000)⟩⟩, ⟨.polynomial 61, [27, 22, 52], ⟨158, true, (596797/1000000)⟩⟩, ⟨.polynomial 62, [43, 23, 26], ⟨568, true, (31473/62500)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (31473/62500)⟩, ⟨158, true, (596797/1000000)⟩, ⟨468, true, (380753/1000000)⟩, ⟨89, true, (386803/500000)⟩, ⟨79, true, (373631/1000000)⟩, ⟨57, false, (420659/1000000)⟩, ⟨58, true, (820169/1000000)⟩, ⟨45, true, (451409/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 105, [54, 28, 39], ⟨189, true, (256983/500000)⟩⟩, ⟨.polynomial 64, [10, 64, 14, 65, 6], ⟨36, true, (4859/20000)⟩⟩, ⟨.polynomial 106, [69, 44, 11, 64, 51], ⟨38, true, (116717/1000000)⟩⟩, ⟨.polynomial 66, [12, 62, 16, 43, 55], ⟨357, true, (15589/100000)⟩⟩, ⟨.polynomial 67, [11, 59, 41, 61, 51], ⟨59, true, (147591/1000000)⟩⟩, ⟨.polynomial 14, [63, 60, 62, 6, 52], ⟨589, true, (32599/200000)⟩⟩, ⟨.polynomial 68, [70, 33, 69, 6, 17], ⟨68, true, (48539/200000)⟩⟩, ⟨.polynomial 107, [42, 22, 19, 3, 15], ⟨578, true, (213551/1000000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (213551/1000000)⟩, ⟨68, true, (48539/200000)⟩, ⟨589, true, (32599/200000)⟩, ⟨59, true, (147591/1000000)⟩, ⟨357, true, (15589/100000)⟩, ⟨38, true, (116717/1000000)⟩, ⟨36, true, (4859/20000)⟩, ⟨189, true, (256983/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨578, true, (213551/1000000)⟩, ⟨68, true, (48539/200000)⟩, ⟨589, true, (32599/200000)⟩, ⟨59, true, (147591/1000000)⟩, ⟨357, true, (15589/100000)⟩, ⟨38, true, (116717/1000000)⟩, ⟨36, true, (4859/20000)⟩, ⟨189, true, (256983/500000)⟩, ⟨468, true, (380753/1000000)⟩, ⟨89, true, (386803/500000)⟩, ⟨79, true, (373631/1000000)⟩, ⟨58, true, (820169/1000000)⟩, ⟨37, false, (14079/40000)⟩, ⟨35, true, (807217/1000000)⟩, ⟨37, true, (291699/1000000)⟩, ⟨378, true, (100289/1000000)⟩, ⟨78, false, (149853/500000)⟩, ⟨568, false, (279883/500000)⟩, ⟨367, false, (42907/250000)⟩, ⟨678, true, (23091/200000)⟩, ⟨57, true, (367009/1000000)⟩, ⟨149, false, (15743/40000)⟩, ⟨89, false, (873819/1000000)⟩, ⟨35, false, (867493/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 16, 17, 21, 23, 25, 27, 29, 35, 43, 54, 58, 61, 63, 65, 66, 67, 71, 72] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 108, [14, 19, 28, 15, 18], ⟨78, true, (25057/100000)⟩⟩, ⟨.polynomial 90, [0, 28, 11, 16, 13], ⟨789, true, (34533/200000)⟩⟩, ⟨.polynomial 91, [22, 21, 30, 2, 18], ⟨567, true, (207647/1000000)⟩⟩, ⟨.polynomial 92, [31, 1, 13, 22, 19], ⟨679, true, (197511/1000000)⟩⟩, ⟨.polynomial 109, [8, 23, 19, 1, 22], ⟨578, true, (56551/250000)⟩⟩, ⟨.polynomial 110, [20, 1, 32, 24, 23], ⟨789, true, (7119/40000)⟩⟩, ⟨.polynomial 111, [11, 25, 7, 21, 22], ⟨368, true, (63087/500000)⟩⟩, ⟨.polynomial 112, [8, 1, 16, 26, 23], ⟨689, true, (221067/500000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (221067/500000)⟩, ⟨368, true, (63087/500000)⟩, ⟨789, true, (7119/40000)⟩, ⟨578, true, (56551/250000)⟩, ⟨679, true, (197511/1000000)⟩, ⟨567, true, (207647/1000000)⟩, ⟨789, true, (34533/200000)⟩, ⟨78, true, (25057/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 113, [34, 0, 16, 10, 25], ⟨489, true, (7373/40000)⟩⟩, ⟨.polynomial 114, [34, 16, 0, 33, 30], ⟨589, true, (165003/1000000)⟩⟩, ⟨.polynomial 115, [7, 15, 29, 23, 5, 16, 27], ⟨37, true, (153983/500000)⟩⟩, ⟨.polynomial 30, [22, 38, 1, 0, 14, 26, 33], ⟨357, true, (81191/500000)⟩⟩, ⟨.polynomial 97, [25, 31, 0, 13, 32, 5, 29], ⟨37, true, (159811/500000)⟩⟩, ⟨.polynomial 99, [36, 0, 1], ⟨57, false, (385489/1000000)⟩⟩, ⟨.polynomial 43, [0, 42, 11], ⟨56, false, (42421/500000)⟩⟩]
def state33 : List Endpoint := [⟨56, false, (42421/500000)⟩, ⟨57, false, (385489/1000000)⟩, ⟨37, true, (159811/500000)⟩, ⟨357, true, (81191/500000)⟩, ⟨37, true, (153983/500000)⟩, ⟨589, true, (165003/1000000)⟩, ⟨489, true, (7373/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 44) (u := 0) (low := (93/1000)) (high := (42421/500000))
    hstate33 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpppmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage2.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmpmm
