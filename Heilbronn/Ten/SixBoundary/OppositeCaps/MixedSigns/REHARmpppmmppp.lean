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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmpp

/-! The scalar contradiction of the HA/RE route Rmpppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-737355579/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8736622501/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((1560502589/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-34043922999/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-8736667/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-64211871/976562500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11669641821/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-107000572959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (5,0,7) true) :: tb17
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10766368729/15625000000))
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
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb20 := (Bracket.fact (0,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨168, false, (140785847047/250000000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨134, false, (437643/500000)⟩, ⟨345, false, (7914639713/15625000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (48695274139/500000000000)⟩, ⟨145, true, (62357/500000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (65457265803/200000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (140785847047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((140785847047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (104300427/160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((104300427/160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (33165335377/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((33165335377/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (186423/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((186423/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219073/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219073/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (81500785961/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((81500785961/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (437643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437643/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (7914639713/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7914639713/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437716247611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437716247611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (275661652869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((275661652869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (207252847047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((207252847047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25948479789/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25948479789/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437643/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109553807507/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109553807507/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (23491/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((23491/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (27388531573/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((27388531573/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (23491/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((23491/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (83689846241/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((83689846241/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (5146243843/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((5146243843/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219073/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219073/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (133075891109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((133075891109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (10766368729/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10766368729/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (85816074857/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((85816074857/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (34028346741/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-34028346741/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (48695274139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-48695274139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (62357/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-62357/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (7710360287/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7710360287/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (61101659581/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-61101659581/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30927/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30927/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (65457265803/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-65457265803/200000000000))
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(-1,[12, 168]), (1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (-1,[126, 148]), (1,[128, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (-1,[268, 178]), (1,[278, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 3 0 1 7 8
def clause : Clause := [[(-1,[17, 238]), (-1,[178, 23]), (-1,[78, 123]), (1,[18, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (-1,[678, 12]), (-1,[78, 126]), (1,[68, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 2 1 6 8
def clause : Clause := [[(-1,[126, 478]), (-1,[168, 247]), (1,[268, 147]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (-1,[128, 67]), (1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 2 4 1 6
def clause : Clause := [[(-1,[124, 678]), (1,[146, 278]), (-1,[126, 478]), (-1,[246, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 2 3 1 8
def clause : Clause := [[(-1,[123, 789]), (1,[138, 279]), (-1,[128, 379]), (-1,[238, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (1,[128, 169]), (-1,[129, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (-1,[168, 24]), (1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(-1,[345, 178]), (-1,[458, 137]), (1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (1,[456, 18]), (-1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 7 2 1 6 8
def clause : Clause := [[(-1,[126, 78]), (-1,[168, 27]), (1,[268, 17]), (-1,[128, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 8 2 5 1 6
def clause : Clause := [[(-1,[125, 678]), (1,[156, 278]), (-1,[126, 578]), (-1,[256, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,1,6,8⟩
def clause : Clause := [[(-1,[127, 678]), (-1,[267, 178]), (1,[278, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(-1,[138, 678]), (-1,[368, 178]), (1,[378, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 7 2 5 6 9
def clause : Clause := [[(1,[256, 79]), (-1,[569, 27]), (-1,[269, 57]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(-1,[25, 67]), (1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(-1,[26, 168]), (1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(-1,[57, 179]), (-1,[17, 579]), (1,[79, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(1,[26, 567]), (-1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,0,2,1,6⟩
def clause : Clause := [[(-1,[27, 167]), (1,[17, 267]), (-1,[67, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,0,2,6,8⟩
def clause : Clause := [[(-1,[27, 678]), (-1,[67, 278]), (1,[78, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 0 6 4 5 1 9
def clause : Clause := [[(1,[145, 69]), (-1,[159, 46]), (-1,[149, 56]), (-1,[459, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by
      have h := p.upper_area.1
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C123.terms (by
      have h := p.upper_area.2
      norm_num [C123.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 34], ⟨167, false, (68859/250000)⟩⟩, ⟨.polynomial 1, [12, 27], ⟨267, false, (114581/500000)⟩⟩, ⟨.polynomial 2, [23, 77, 48], ⟨37, false, (126073/250000)⟩⟩, ⟨.polynomial 3, [82, 79, 40], ⟨45, true, (28339/100000)⟩⟩, ⟨.polynomial 4, [20, 80, 71], ⟨568, false, (345217/500000)⟩⟩, ⟨.polynomial 5, [20, 77, 34], ⟨68, false, (5933/15625)⟩⟩, ⟨.polynomial 6, [19, 66, 62], ⟨146, false, (251643/500000)⟩⟩, ⟨.polynomial 7, [18, 63, 36], ⟨268, false, (114253/250000)⟩⟩]
def state0 : List Endpoint := [⟨268, false, (114253/250000)⟩, ⟨146, false, (251643/500000)⟩, ⟨68, false, (5933/15625)⟩, ⟨568, false, (345217/500000)⟩, ⟨45, true, (28339/100000)⟩, ⟨37, false, (126073/250000)⟩, ⟨267, false, (114581/500000)⟩, ⟨167, false, (68859/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [19, 60, 36], ⟨127, false, (160753/250000)⟩⟩, ⟨.polynomial 9, [12, 50, 37], ⟨137, false, (477307/1000000)⟩⟩, ⟨.polynomial 10, [97, 80, 95, 90, 30], ⟨28, true, (111111/1000000)⟩⟩, ⟨.polynomial 11, [93, 87, 92, 90, 29], ⟨36, true, (137651/1000000)⟩⟩, ⟨.polynomial 12, [86, 81, 85, 82, 26], ⟨15, true, (147283/1000000)⟩⟩, ⟨.polynomial 13, [73, 68, 71, 69, 26], ⟨268, true, (46219/200000)⟩⟩, ⟨.polynomial 14, [77, 53, 76, 56, 17], ⟨239, true, (16299/125000)⟩⟩, ⟨.polynomial 15, [65, 51, 63, 53, 23], ⟨148, true, (112643/1000000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (112643/1000000)⟩, ⟨239, true, (16299/125000)⟩, ⟨268, true, (46219/200000)⟩, ⟨15, true, (147283/1000000)⟩, ⟨36, true, (137651/1000000)⟩, ⟨28, true, (111111/1000000)⟩, ⟨137, false, (477307/1000000)⟩, ⟨127, false, (160753/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [97, 46, 3, 61, 21], ⟨59, true, (60273/500000)⟩⟩, ⟨.polynomial 17, [91, 52, 0, 53, 35], ⟨589, true, (54893/500000)⟩⟩, ⟨.polynomial 18, [103, 47, 88, 74, 29], ⟨16, true, (3411/31250)⟩⟩, ⟨.polynomial 19, [82, 49, 73, 66, 31], ⟨139, true, (49263/250000)⟩⟩, ⟨.polynomial 20, [81, 50, 74, 58, 32], ⟨149, true, (7477/62500)⟩⟩, ⟨.polynomial 21, [82, 50, 77, 5, 32], ⟨146, true, (246199/1000000)⟩⟩, ⟨.polynomial 22, [77, 52, 76, 53, 34], ⟨189, true, (169197/1000000)⟩⟩, ⟨.polynomial 23, [107, 49, 91, 9, 21], ⟨68, true, (65763/500000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (65763/500000)⟩, ⟨189, true, (169197/1000000)⟩, ⟨146, true, (246199/1000000)⟩, ⟨149, true, (7477/62500)⟩, ⟨139, true, (49263/250000)⟩, ⟨16, true, (3411/31250)⟩, ⟨589, true, (54893/500000)⟩, ⟨59, true, (60273/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 50, 92, 53, 18], ⟨167, true, (95067/1000000)⟩⟩, ⟨.polynomial 25, [81, 50, 78, 54, 17], ⟨169, true, (2271/20000)⟩⟩, ⟨.polynomial 26, [101, 66, 91, 72, 23], ⟨579, true, (12863/125000)⟩⟩, ⟨.polynomial 27, [98, 53, 95, 55, 26], ⟨78, true, (31401/250000)⟩⟩, ⟨.polynomial 28, [17, 71, 98, 90, 39], ⟨38, true, (7203/62500)⟩⟩, ⟨.polynomial 29, [106, 60, 99, 65, 45], ⟨148, true, (160301/1000000)⟩⟩, ⟨.polynomial 30, [107, 12, 94, 66, 46], ⟨489, true, (10859/100000)⟩⟩, ⟨.polynomial 31, [105, 59, 3, 62, 46], ⟨578, true, (65673/500000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (65673/500000)⟩, ⟨489, true, (10859/100000)⟩, ⟨148, true, (160301/1000000)⟩, ⟨38, true, (7203/62500)⟩, ⟨78, true, (31401/250000)⟩, ⟨579, true, (12863/125000)⟩, ⟨169, true, (2271/20000)⟩, ⟨167, true, (95067/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [102, 58, 8, 60, 32], ⟨78, true, (136331/1000000)⟩⟩, ⟨.polynomial 33, [0, 10, 97, 61, 48], ⟨789, true, (23309/200000)⟩⟩, ⟨.polynomial 34, [89, 60, 20, 62, 34], ⟨278, true, (76387/500000)⟩⟩, ⟨.polynomial 35, [20, 65, 89, 80, 37], ⟨259, true, (130387/1000000)⟩⟩, ⟨.polynomial 36, [99, 115, 80, 122, 92, 118, 53], ⟨236, true, (4381/40000)⟩⟩, ⟨.polynomial 37, [67, 26, 91, 111, 1, 107, 51], ⟨125, true, (167981/500000)⟩⟩, ⟨.polynomial 38, [109, 100, 66, 125, 5, 101, 53], ⟨237, true, (48311/500000)⟩⟩, ⟨.polynomial 39, [107, 94, 65, 124, 6, 95, 30], ⟨68, true, (133543/1000000)⟩⟩]
def state4 : List Endpoint := [⟨68, true, (133543/1000000)⟩, ⟨237, true, (48311/500000)⟩, ⟨125, true, (167981/500000)⟩, ⟨236, true, (4381/40000)⟩, ⟨259, true, (130387/1000000)⟩, ⟨278, true, (76387/500000)⟩, ⟨789, true, (23309/200000)⟩, ⟨78, true, (136331/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [121, 93, 85, 124, 23, 3, 59], ⟨256, true, (1239/10000)⟩⟩, ⟨.polynomial 41, [68, 103, 81, 96, 21, 6, 50], ⟨137, true, (117993/1000000)⟩⟩, ⟨.polynomial 42, [38, 86, 118, 92, 121, 89, 62], ⟨456, true, (17869/100000)⟩⟩, ⟨.polynomial 43, [119, 1, 111, 90, 118, 87, 63], ⟨567, true, (125717/1000000)⟩⟩, ⟨.polynomial 44, [6, 84, 74, 5, 98, 90, 34], ⟨259, true, (138647/1000000)⟩⟩, ⟨.polynomial 45, [100, 85, 22, 6, 99, 86, 54], ⟨137, true, (122039/1000000)⟩⟩, ⟨.polynomial 46, [24, 108, 102, 94, 106, 89, 59], ⟨368, true, (31243/250000)⟩⟩, ⟨.polynomial 47, [103, 79, 76, 106, 102, 81, 39], ⟨147, true, (108463/500000)⟩⟩]
def state5 : List Endpoint := [⟨147, true, (108463/500000)⟩, ⟨368, true, (31243/250000)⟩, ⟨137, true, (122039/1000000)⟩, ⟨259, true, (138647/1000000)⟩, ⟨567, true, (125717/1000000)⟩, ⟨456, true, (17869/100000)⟩, ⟨137, true, (117993/1000000)⟩, ⟨256, true, (1239/10000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨147, true, (108463/500000)⟩, ⟨368, true, (31243/250000)⟩, ⟨137, true, (122039/1000000)⟩, ⟨259, true, (138647/1000000)⟩, ⟨567, true, (125717/1000000)⟩, ⟨456, true, (17869/100000)⟩, ⟨256, true, (1239/10000)⟩, ⟨68, true, (133543/1000000)⟩, ⟨237, true, (48311/500000)⟩, ⟨236, true, (4381/40000)⟩, ⟨789, true, (23309/200000)⟩, ⟨78, true, (136331/1000000)⟩, ⟨578, true, (65673/500000)⟩, ⟨489, true, (10859/100000)⟩, ⟨148, true, (160301/1000000)⟩, ⟨38, true, (7203/62500)⟩, ⟨579, true, (12863/125000)⟩, ⟨169, true, (2271/20000)⟩, ⟨167, true, (95067/1000000)⟩, ⟨146, true, (246199/1000000)⟩, ⟨149, true, (7477/62500)⟩, ⟨16, true, (3411/31250)⟩, ⟨59, true, (60273/500000)⟩, ⟨15, true, (147283/1000000)⟩, ⟨36, true, (137651/1000000)⟩, ⟨28, true, (111111/1000000)⟩, ⟨146, false, (251643/500000)⟩, ⟨568, false, (345217/500000)⟩, ⟨45, true, (28339/100000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨134, false, (437643/500000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 31, 35, 36, 37, 41, 43, 44, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 92, 94, 95, 96, 97, 99, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [95, 52, 72, 83, 25, 18, 42], ⟨267, true, (111417/1000000)⟩⟩, ⟨.polynomial 49, [93, 53, 67, 8, 88, 2, 28], ⟨37, true, (10123/62500)⟩⟩, ⟨.polynomial 50, [79, 54, 75, 59, 78, 56, 28], ⟨278, true, (196981/1000000)⟩⟩, ⟨.polynomial 51, [31, 13, 64, 84, 92, 19, 46], ⟨479, true, (100047/1000000)⟩⟩, ⟨.polynomial 52, [83, 14, 76, 67, 82, 57, 35], ⟨279, true, (159363/1000000)⟩⟩, ⟨.polynomial 53, [99, 93, 11], ⟨25, true, (3099/10000)⟩⟩, ⟨.polynomial 54, [4, 96, 75], ⟨34, true, (5437/15625)⟩⟩, ⟨.polynomial 55, [98, 95, 12], ⟨45, true, (36469/100000)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (36469/100000)⟩, ⟨34, true, (5437/15625)⟩, ⟨25, true, (3099/10000)⟩, ⟨279, true, (159363/1000000)⟩, ⟨479, true, (100047/1000000)⟩, ⟨278, true, (196981/1000000)⟩, ⟨37, true, (10123/62500)⟩, ⟨267, true, (111417/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [96, 91, 12], ⟨57, true, (311717/1000000)⟩⟩, ⟨.polynomial 57, [30, 92, 27], ⟨17, true, (297219/1000000)⟩⟩, ⟨.polynomial 58, [52, 21, 64], ⟨17, false, (522381/1000000)⟩⟩, ⟨.polynomial 59, [22, 52, 21], ⟨79, false, (124711/200000)⟩⟩, ⟨.polynomial 60, [20, 86, 78], ⟨235, true, (141311/500000)⟩⟩, ⟨.polynomial 61, [22, 86, 78], ⟨123, true, (11821/40000)⟩⟩, ⟨.polynomial 62, [54, 87, 33], ⟨246, false, (536087/1000000)⟩⟩, ⟨.polynomial 63, [90, 14, 74], ⟨246, true, (297417/1000000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (297417/1000000)⟩, ⟨246, false, (536087/1000000)⟩, ⟨123, true, (11821/40000)⟩, ⟨235, true, (141311/500000)⟩, ⟨79, false, (124711/200000)⟩, ⟨17, false, (522381/1000000)⟩, ⟨17, true, (297219/1000000)⟩, ⟨57, true, (311717/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [91, 11, 12], ⟨249, true, (35241/100000)⟩⟩, ⟨.polynomial 65, [90, 16, 35], ⟨127, true, (74871/250000)⟩⟩, ⟨.polynomial 66, [91, 89, 35], ⟨129, true, (5991/20000)⟩⟩, ⟨.polynomial 67, [57, 16, 73], ⟨127, false, (539031/1000000)⟩⟩, ⟨.polynomial 68, [86, 83, 36], ⟨359, true, (36113/125000)⟩⟩, ⟨.polynomial 69, [23, 85, 75], ⟨138, true, (308039/1000000)⟩⟩, ⟨.polynomial 70, [40, 76, 74], ⟨168, true, (281067/1000000)⟩⟩, ⟨.polynomial 71, [116, 11], ⟨27, true, (108939/1000000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (108939/1000000)⟩, ⟨168, true, (281067/1000000)⟩, ⟨138, true, (308039/1000000)⟩, ⟨359, true, (36113/125000)⟩, ⟨127, false, (539031/1000000)⟩, ⟨129, true, (5991/20000)⟩, ⟨127, true, (74871/250000)⟩, ⟨249, true, (35241/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [82, 9], ⟨248, true, (66397/500000)⟩⟩, ⟨.polynomial 73, [6, 5], ⟨179, true, (141713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [77, 101, 116, 2, 48, 29, 86], ⟨579, true, (20583/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 33, 115, 121, 111, 8, 82], ⟨169, true, (120877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 99, 110, 122, 19, 102, 1], ⟨567, true, (8309/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 94, 50, 53, 110, 92, 3], ⟨679, true, (129439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [75, 35, 118, 121, 23, 122], ⟨36, true, (140439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [76, 36, 119, 122, 79, 101], ⟨356, false, (623401/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, false, (623401/1000000)⟩, ⟨36, true, (140439/1000000)⟩, ⟨679, true, (129439/1000000)⟩, ⟨567, true, (8309/62500)⟩, ⟨169, true, (120877/1000000)⟩, ⟨579, true, (20583/200000)⟩, ⟨179, true, (141713/1000000)⟩, ⟨248, true, (66397/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, false, (623401/1000000)⟩, ⟨36, true, (140439/1000000)⟩, ⟨679, true, (129439/1000000)⟩, ⟨567, true, (8309/62500)⟩, ⟨169, true, (120877/1000000)⟩, ⟨248, true, (66397/500000)⟩, ⟨168, true, (281067/1000000)⟩, ⟨138, true, (308039/1000000)⟩, ⟨359, true, (36113/125000)⟩, ⟨129, true, (5991/20000)⟩, ⟨127, true, (74871/250000)⟩, ⟨249, true, (35241/100000)⟩, ⟨246, true, (297417/1000000)⟩, ⟨246, false, (536087/1000000)⟩, ⟨123, true, (11821/40000)⟩, ⟨235, true, (141311/500000)⟩, ⟨17, false, (522381/1000000)⟩, ⟨17, true, (297219/1000000)⟩, ⟨57, true, (311717/1000000)⟩, ⟨45, true, (36469/100000)⟩, ⟨25, true, (3099/10000)⟩, ⟨279, true, (159363/1000000)⟩, ⟨278, true, (196981/1000000)⟩, ⟨267, true, (111417/1000000)⟩, ⟨147, true, (108463/500000)⟩, ⟨137, true, (122039/1000000)⟩, ⟨456, true, (17869/100000)⟩, ⟨789, true, (23309/200000)⟩, ⟨78, true, (136331/1000000)⟩, ⟨578, true, (65673/500000)⟩, ⟨489, true, (10859/100000)⟩, ⟨148, true, (160301/1000000)⟩, ⟨38, true, (7203/62500)⟩, ⟨167, true, (95067/1000000)⟩, ⟨146, true, (246199/1000000)⟩, ⟨149, true, (7477/62500)⟩, ⟨16, true, (3411/31250)⟩, ⟨59, true, (60273/500000)⟩, ⟨15, true, (147283/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨134, false, (437643/500000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 31, 32, 34, 37, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 112, 115, 116, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [55, 26, 87, 89, 53, 67], ⟨568, false, (627643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 30, 29, 19, 95, 16, 82], ⟨237, true, (1914/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [18, 35, 85, 38, 87, 30], ⟨68, true, (152039/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [19, 36, 86, 39, 97, 17, 1], ⟨236, true, (67609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,5, false⟩, [56, 10, 1, 40, 42, 57], ⟨56, false, (341679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [57, 11, 2, 41, 24, 73, 72], ⟨456, true, (200999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [58, 67, 34, 23, 100, 20, 87], ⟨237, true, (12973/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [59, 68, 35, 24, 93, 70], ⟨578, true, (135231/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (135231/1000000)⟩, ⟨237, true, (12973/100000)⟩, ⟨456, true, (200999/1000000)⟩, ⟨56, false, (341679/1000000)⟩, ⟨236, true, (67609/500000)⟩, ⟨68, true, (152039/1000000)⟩, ⟨237, true, (1914/15625)⟩, ⟨568, false, (627643/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [58, 42, 86, 20, 13, 85], ⟨268, true, (124963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 43, 87, 21, 90, 82, 16], ⟨368, true, (41517/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [60, 44, 88, 22, 60], ⟨146, false, (484869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [61, 45, 89, 23, 59, 42], ⟨168, false, (442203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 36, 22, 92, 93, 85, 19], ⟨378, true, (14481/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [26, 78, 36, 93, 22, 48, 17], ⟨179, true, (7553/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [62, 20, 5, 92, 107, 99], ⟨16, true, (13673/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [63, 21, 6, 93, 65, 20], ⟨246, false, (232721/500000)⟩⟩]
def state11 : List Endpoint := [⟨246, false, (232721/500000)⟩, ⟨16, true, (13673/125000)⟩, ⟨179, true, (7553/50000)⟩, ⟨378, true, (14481/125000)⟩, ⟨168, false, (442203/1000000)⟩, ⟨146, false, (484869/1000000)⟩, ⟨368, true, (41517/250000)⟩, ⟨268, true, (124963/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [64, 22, 7, 94, 64], ⟨268, false, (90989/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [65, 78, 39, 27, 28, 52, 47], ⟨479, true, (27713/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [65, 22, 94, 96, 11, 43, 87], ⟨367, true, (105951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 43, 44, 93, 27, 85, 81], ⟨579, true, (141551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 2, 89, 94, 16, 32, 96], ⟨267, true, (123503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 24, 2, 92, 94, 88, 85], ⟨478, true, (120747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [64, 2, 91, 93, 116, 42, 113], ⟨27, true, (8953/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [62, 50, 92, 10, 37, 100, 32], ⟨127, true, (5517/15625)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (5517/15625)⟩, ⟨27, true, (8953/62500)⟩, ⟨478, true, (120747/1000000)⟩, ⟨267, true, (123503/1000000)⟩, ⟨579, true, (141551/1000000)⟩, ⟨367, true, (105951/1000000)⟩, ⟨479, true, (27713/200000)⟩, ⟨268, false, (90989/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨127, true, (5517/15625)⟩, ⟨27, true, (8953/62500)⟩, ⟨478, true, (120747/1000000)⟩, ⟨267, true, (123503/1000000)⟩, ⟨579, true, (141551/1000000)⟩, ⟨367, true, (105951/1000000)⟩, ⟨268, false, (90989/200000)⟩, ⟨246, false, (232721/500000)⟩, ⟨16, true, (13673/125000)⟩, ⟨179, true, (7553/50000)⟩, ⟨378, true, (14481/125000)⟩, ⟨168, false, (442203/1000000)⟩, ⟨146, false, (484869/1000000)⟩, ⟨368, true, (41517/250000)⟩, ⟨268, true, (124963/500000)⟩, ⟨578, true, (135231/1000000)⟩, ⟨456, true, (200999/1000000)⟩, ⟨56, false, (341679/1000000)⟩, ⟨236, true, (67609/500000)⟩, ⟨68, true, (152039/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨36, true, (140439/1000000)⟩, ⟨679, true, (129439/1000000)⟩, ⟨567, true, (8309/62500)⟩, ⟨169, true, (120877/1000000)⟩, ⟨248, true, (66397/500000)⟩, ⟨168, true, (281067/1000000)⟩, ⟨129, true, (5991/20000)⟩, ⟨123, true, (11821/40000)⟩, ⟨279, true, (159363/1000000)⟩, ⟨137, true, (122039/1000000)⟩, ⟨789, true, (23309/200000)⟩, ⟨148, true, (160301/1000000)⟩, ⟨38, true, (7203/62500)⟩, ⟨59, true, (60273/500000)⟩, ⟨15, true, (147283/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨14, false, (23491/31250)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 33, 38, 45, 49, 51, 55, 56, 61, 62, 63, 64, 65, 67, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [36, 31, 60, 10, 61, 26, 24], ⟨167, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [21, 53, 16, 24, 81, 22, 34], ⟨37, true, (206431/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [13, 54, 55, 1, 37, 19, 48], ⟨57, false, (548671/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [14, 55, 56, 2, 78, 22], ⟨78, true, (177931/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [15, 56, 57, 3, 32, 22, 75], ⟨237, true, (18059/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [16, 57, 58, 4, 72, 19], ⟨278, true, (198517/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [17, 58, 59, 5, 33, 72, 46], ⟨279, false, (8493/20000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [18, 59, 60, 6, 68, 45], ⟨137, false, (364747/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, false, (364747/1000000)⟩, ⟨279, false, (8493/20000)⟩, ⟨278, true, (198517/1000000)⟩, ⟨237, true, (18059/125000)⟩, ⟨78, true, (177931/1000000)⟩, ⟨57, false, (548671/1000000)⟩, ⟨37, true, (206431/1000000)⟩, ⟨167, true, (7799/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [81, 13], ⟨35, true, (705801/1000000)⟩⟩, ⟨.polynomial 0, [65, 8], ⟨124, true, (362317/500000)⟩⟩, ⟨.polynomial 1, [13, 62], ⟨128, true, (723353/1000000)⟩⟩, ⟨.polynomial 75, [12, 89, 81], ⟨24, true, (10289/31250)⟩⟩, ⟨.polynomial 3, [91, 89, 28], ⟨45, true, (386999/1000000)⟩⟩, ⟨.polynomial 76, [91, 9, 15], ⟨48, true, (195839/500000)⟩⟩, ⟨.polynomial 77, [91, 87, 37], ⟨57, true, (9967/31250)⟩⟩, ⟨.polynomial 78, [60, 11, 68], ⟨17, false, (480781/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, false, (480781/1000000)⟩, ⟨57, true, (9967/31250)⟩, ⟨48, true, (195839/500000)⟩, ⟨45, true, (386999/1000000)⟩, ⟨24, true, (10289/31250)⟩, ⟨128, true, (723353/1000000)⟩, ⟨124, true, (362317/500000)⟩, ⟨35, true, (705801/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [34, 84, 77], ⟨123, true, (160609/500000)⟩⟩, ⟨.polynomial 80, [60, 87, 17], ⟨147, false, (214599/500000)⟩⟩, ⟨.polynomial 81, [88, 21, 74], ⟨246, true, (309503/1000000)⟩⟩, ⟨.polynomial 82, [87, 85, 43], ⟨129, true, (306877/1000000)⟩⟩, ⟨.polynomial 83, [14, 49, 51], ⟨289, true, (18977/40000)⟩⟩, ⟨.polynomial 84, [83, 81, 25], ⟨359, true, (327551/1000000)⟩⟩, ⟨.polynomial 9, [52, 32, 75], ⟨138, true, (330887/1000000)⟩⟩, ⟨.polynomial 85, [79, 25, 75], ⟨468, true, (306747/1000000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (306747/1000000)⟩, ⟨138, true, (330887/1000000)⟩, ⟨359, true, (327551/1000000)⟩, ⟨289, true, (18977/40000)⟩, ⟨129, true, (306877/1000000)⟩, ⟨246, true, (309503/1000000)⟩, ⟨147, false, (214599/500000)⟩, ⟨123, true, (160609/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [23, 77, 76], ⟨168, true, (4856/15625)⟩⟩, ⟨.polynomial 87, [109, 97, 106, 58, 73], ⟨28, true, (115541/1000000)⟩⟩, ⟨.polynomial 88, [17, 99, 24, 103, 23], ⟨36, true, (154623/1000000)⟩⟩, ⟨.polynomial 12, [103, 101, 61, 102, 71], ⟨15, true, (21137/125000)⟩⟩, ⟨.polynomial 89, [105, 100, 62, 47, 74], ⟨69, true, (94553/1000000)⟩⟩, ⟨.polynomial 90, [37, 25, 104, 102, 13], ⟨68, true, (6989/40000)⟩⟩, ⟨.polynomial 91, [13, 9, 101, 10, 71], ⟨239, true, (54563/250000)⟩⟩, ⟨.polynomial 13, [12, 20, 56, 99, 74], ⟨268, true, (4217/15625)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (4217/15625)⟩, ⟨239, true, (54563/250000)⟩, ⟨68, true, (6989/40000)⟩, ⟨69, true, (94553/1000000)⟩, ⟨15, true, (21137/125000)⟩, ⟨36, true, (154623/1000000)⟩, ⟨28, true, (115541/1000000)⟩, ⟨168, true, (4856/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [4, 94, 17, 95, 82], ⟨157, true, (197551/1000000)⟩⟩, ⟨.polynomial 16, [24, 87, 5, 11, 72], ⟨59, true, (2158/15625)⟩⟩, ⟨.polynomial 18, [117, 9, 109, 102, 75], ⟨16, true, (56359/500000)⟩⟩, ⟨.polynomial 19, [18, 89, 15, 98, 77], ⟨139, true, (54587/250000)⟩⟩, ⟨.polynomial 20, [26, 90, 16, 95, 78], ⟨149, true, (509/4000)⟩⟩, ⟨.polynomial 21, [27, 12, 105, 69, 78], ⟨146, true, (289637/1000000)⟩⟩, ⟨.polynomial 22, [27, 92, 18, 93, 80], ⟨189, true, (22703/125000)⟩⟩, ⟨.polynomial 93, [107, 0, 19, 14, 80], ⟨169, true, (67709/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (67709/500000)⟩, ⟨189, true, (22703/125000)⟩, ⟨146, true, (289637/1000000)⟩, ⟨149, true, (509/4000)⟩, ⟨139, true, (54587/250000)⟩, ⟨16, true, (56359/500000)⟩, ⟨59, true, (2158/15625)⟩, ⟨157, true, (197551/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [14, 17, 115, 111, 81], ⟨38, true, (12397/100000)⟩⟩, ⟨.polynomial 29, [27, 96, 116, 99, 87], ⟨148, true, (195299/1000000)⟩⟩, ⟨.polynomial 31, [118, 95, 38, 97, 87], ⟨578, true, (18787/125000)⟩⟩, ⟨.polynomial 32, [118, 95, 13, 96, 54], ⟨78, true, (91351/500000)⟩⟩, ⟨.polynomial 33, [0, 5, 116, 97, 89], ⟨789, true, (130003/1000000)⟩⟩, ⟨.polynomial 34, [34, 97, 13, 98, 56], ⟨278, true, (208889/1000000)⟩⟩, ⟨.polynomial 35, [15, 100, 26, 24, 83], ⟨259, true, (87547/500000)⟩⟩, ⟨.polynomial 94, [115, 33, 22, 35, 36, 126, 94], ⟨268, true, (274071/1000000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (274071/1000000)⟩, ⟨259, true, (87547/500000)⟩, ⟨278, true, (208889/1000000)⟩, ⟨789, true, (130003/1000000)⟩, ⟨78, true, (91351/500000)⟩, ⟨578, true, (18787/125000)⟩, ⟨148, true, (195299/1000000)⟩, ⟨38, true, (12397/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨268, true, (274071/1000000)⟩, ⟨259, true, (87547/500000)⟩, ⟨278, true, (208889/1000000)⟩, ⟨789, true, (130003/1000000)⟩, ⟨78, true, (91351/500000)⟩, ⟨578, true, (18787/125000)⟩, ⟨148, true, (195299/1000000)⟩, ⟨38, true, (12397/100000)⟩, ⟨169, true, (67709/500000)⟩, ⟨189, true, (22703/125000)⟩, ⟨146, true, (289637/1000000)⟩, ⟨149, true, (509/4000)⟩, ⟨139, true, (54587/250000)⟩, ⟨16, true, (56359/500000)⟩, ⟨59, true, (2158/15625)⟩, ⟨157, true, (197551/1000000)⟩, ⟨68, true, (6989/40000)⟩, ⟨69, true, (94553/1000000)⟩, ⟨15, true, (21137/125000)⟩, ⟨36, true, (154623/1000000)⟩, ⟨28, true, (115541/1000000)⟩, ⟨168, true, (4856/15625)⟩, ⟨468, true, (306747/1000000)⟩, ⟨359, true, (327551/1000000)⟩, ⟨129, true, (306877/1000000)⟩, ⟨246, true, (309503/1000000)⟩, ⟨147, false, (214599/500000)⟩, ⟨123, true, (160609/500000)⟩, ⟨57, true, (9967/31250)⟩, ⟨48, true, (195839/500000)⟩, ⟨45, true, (386999/1000000)⟩, ⟨128, true, (723353/1000000)⟩, ⟨124, true, (362317/500000)⟩, ⟨35, true, (705801/1000000)⟩, ⟨137, false, (364747/1000000)⟩, ⟨279, false, (8493/20000)⟩, ⟨237, true, (18059/125000)⟩, ⟨37, true, (206431/1000000)⟩, ⟨167, true, (7799/62500)⟩, ⟨127, true, (5517/15625)⟩, ⟨478, true, (120747/1000000)⟩, ⟨267, true, (123503/1000000)⟩, ⟨579, true, (141551/1000000)⟩, ⟨268, false, (90989/200000)⟩, ⟨246, false, (232721/500000)⟩, ⟨179, true, (7553/50000)⟩, ⟨378, true, (14481/125000)⟩, ⟨146, false, (484869/1000000)⟩, ⟨368, true, (41517/250000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨679, true, (129439/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 43, 46, 47, 48, 50, 51, 52, 54, 55, 57, 58, 60, 61, 68, 70, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [67, 20, 24, 87, 1, 86, 58], ⟨125, true, (98477/250000)⟩⟩, ⟨.polynomial 95, [68, 82, 12, 81, 71, 40, 36], ⟨145, true, (125563/1000000)⟩⟩, ⟨.polynomial 41, [47, 84, 74, 33, 14, 4, 56], ⟨137, true, (4531/31250)⟩⟩, ⟨.polynomial 43, [91, 0, 87, 78, 31, 76, 65], ⟨567, true, (2112/15625)⟩⟩, ⟨.polynomial 96, [34, 50, 75, 41, 33, 78, 64], ⟨347, true, (5731/50000)⟩⟩, ⟨.polynomial 44, [4, 77, 72, 41, 29, 79, 39], ⟨259, true, (53879/250000)⟩⟩, ⟨.polynomial 45, [37, 78, 15, 42, 30, 52, 60], ⟨137, true, (147427/1000000)⟩⟩, ⟨.polynomial 47, [86, 47, 28, 88, 38, 76, 50], ⟨147, true, (236081/1000000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (236081/1000000)⟩, ⟨137, true, (147427/1000000)⟩, ⟨259, true, (53879/250000)⟩, ⟨347, true, (5731/50000)⟩, ⟨567, true, (2112/15625)⟩, ⟨137, true, (4531/31250)⟩, ⟨145, true, (125563/1000000)⟩, ⟨125, true, (98477/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 97, [85, 74, 79, 1, 84, 23, 34], ⟨358, true, (25389/250000)⟩⟩, ⟨.polynomial 98, [39, 30, 97, 15, 99, 77, 68], ⟨456, true, (2723/12500)⟩⟩, ⟨.polynomial 49, [43, 75, 84, 26, 38, 58, 59], ⟨37, true, (214859/1000000)⟩⟩, ⟨.polynomial 50, [43, 76, 90, 51, 36, 77, 58], ⟨278, true, (221511/1000000)⟩⟩, ⟨.polynomial 55, [102, 100, 2], ⟨45, true, (1262/3125)⟩⟩, ⟨.polynomial 56, [101, 97, 9], ⟨57, true, (20073/62500)⟩⟩, ⟨.polynomial 99, [102, 74, 30], ⟨568, false, (608709/1000000)⟩⟩, ⟨.polynomial 100, [75, 19, 20], ⟨57, false, (135859/250000)⟩⟩]
def state20 : List Endpoint := [⟨57, false, (135859/250000)⟩, ⟨568, false, (608709/1000000)⟩, ⟨57, true, (20073/62500)⟩, ⟨45, true, (1262/3125)⟩, ⟨278, true, (221511/1000000)⟩, ⟨37, true, (214859/1000000)⟩, ⟨456, true, (2723/12500)⟩, ⟨358, true, (25389/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [29, 100, 54], ⟨17, true, (165251/500000)⟩⟩, ⟨.polynomial 58, [76, 21, 83], ⟨17, false, (47601/100000)⟩⟩, ⟨.polynomial 101, [102, 35, 68], ⟨79, true, (4953/15625)⟩⟩, ⟨.polynomial 62, [76, 44, 98], ⟨146, false, (472783/1000000)⟩⟩, ⟨.polynomial 102, [100, 8, 25], ⟨258, true, (464807/1000000)⟩⟩, ⟨.polynomial 103, [100, 76, 42], ⟨268, false, (106307/250000)⟩⟩, ⟨.polynomial 66, [101, 100, 30], ⟨129, true, (160709/500000)⟩⟩, ⟨.polynomial 67, [78, 11, 89], ⟨127, false, (514501/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, false, (514501/1000000)⟩, ⟨129, true, (160709/500000)⟩, ⟨268, false, (106307/250000)⟩, ⟨258, true, (464807/1000000)⟩, ⟨146, false, (472783/1000000)⟩, ⟨79, true, (4953/15625)⟩, ⟨17, false, (47601/100000)⟩, ⟨17, true, (165251/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [17, 70, 90], ⟨138, true, (14251/40000)⟩⟩, ⟨.polynomial 104, [21, 30, 90], ⟨568, true, (11827/31250)⟩⟩, ⟨.polynomial 72, [48, 70], ⟨248, true, (10449/62500)⟩⟩, ⟨.polynomial 73, [4, 3], ⟨179, true, (79883/500000)⟩⟩, ⟨.polynomial 105, [26], ⟨134, false, (874437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [93, 107, 46, 120, 18, 65, 101], ⟨367, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [94, 108, 47, 121, 16, 110, 72], ⟨567, true, (70673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 104, 44, 50, 12, 103, 3], ⟨679, true, (17537/125000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (17537/125000)⟩, ⟨567, true, (70673/500000)⟩, ⟨367, true, (123433/1000000)⟩, ⟨134, false, (874437/1000000)⟩, ⟨179, true, (79883/500000)⟩, ⟨248, true, (10449/62500)⟩, ⟨568, true, (11827/31250)⟩, ⟨138, true, (14251/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨679, true, (17537/125000)⟩, ⟨567, true, (70673/500000)⟩, ⟨367, true, (123433/1000000)⟩, ⟨134, false, (874437/1000000)⟩, ⟨248, true, (10449/62500)⟩, ⟨568, true, (11827/31250)⟩, ⟨138, true, (14251/40000)⟩, ⟨129, true, (160709/500000)⟩, ⟨268, false, (106307/250000)⟩, ⟨258, true, (464807/1000000)⟩, ⟨146, false, (472783/1000000)⟩, ⟨17, false, (47601/100000)⟩, ⟨17, true, (165251/500000)⟩, ⟨57, false, (135859/250000)⟩, ⟨568, false, (608709/1000000)⟩, ⟨45, true, (1262/3125)⟩, ⟨278, true, (221511/1000000)⟩, ⟨37, true, (214859/1000000)⟩, ⟨358, true, (25389/250000)⟩, ⟨147, true, (236081/1000000)⟩, ⟨137, true, (147427/1000000)⟩, ⟨259, true, (53879/250000)⟩, ⟨347, true, (5731/50000)⟩, ⟨145, true, (125563/1000000)⟩, ⟨268, true, (274071/1000000)⟩, ⟨789, true, (130003/1000000)⟩, ⟨78, true, (91351/500000)⟩, ⟨148, true, (195299/1000000)⟩, ⟨38, true, (12397/100000)⟩, ⟨169, true, (67709/500000)⟩, ⟨189, true, (22703/125000)⟩, ⟨146, true, (289637/1000000)⟩, ⟨149, true, (509/4000)⟩, ⟨16, true, (56359/500000)⟩, ⟨59, true, (2158/15625)⟩, ⟨68, true, (6989/40000)⟩, ⟨15, true, (21137/125000)⟩, ⟨168, true, (4856/15625)⟩, ⟨468, true, (306747/1000000)⟩, ⟨359, true, (327551/1000000)⟩, ⟨246, true, (309503/1000000)⟩, ⟨123, true, (160609/500000)⟩, ⟨128, true, (723353/1000000)⟩, ⟨35, true, (705801/1000000)⟩, ⟨237, true, (18059/125000)⟩, ⟨167, true, (7799/62500)⟩, ⟨127, true, (5517/15625)⟩, ⟨267, true, (123503/1000000)⟩, ⟨246, false, (232721/500000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 30, 32, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 48, 50, 53, 54, 55, 57, 59, 63, 65, 68, 70, 71, 73, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [13, 1, 82, 86, 43, 17], ⟨36, true, (31511/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [59, 6, 36, 87, 35, 82], ⟨69, true, (4047/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [60, 7, 37, 88, 63, 20], ⟨356, false, (298917/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [14, 48, 85, 36, 87, 29], ⟨68, true, (44713/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [15, 49, 86, 37, 95, 45, 48], ⟨236, true, (9361/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [62, 42, 1, 38, 20, 28, 74], ⟨456, true, (229259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 0,5, false⟩, [63, 70, 32, 18, 42, 64], ⟨57, false, (51389/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [64, 71, 33, 19, 97, 60], ⟨127, false, (513453/1000000)⟩⟩]
def state23 : List Endpoint := [⟨127, false, (513453/1000000)⟩, ⟨57, false, (51389/100000)⟩, ⟨456, true, (229259/1000000)⟩, ⟨236, true, (9361/62500)⟩, ⟨68, true, (44713/250000)⟩, ⟨356, false, (298917/500000)⟩, ⟨69, true, (4047/40000)⟩, ⟨36, true, (31511/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [65, 72, 34, 20, 93, 74], ⟨578, true, (19003/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 40, 86, 49, 89, 83, 15], ⟨368, true, (93047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [65, 41, 87, 50, 63, 37], ⟨168, false, (213519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 30, 57, 90, 91, 85, 17], ⟨378, true, (120973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [60, 79, 59, 91, 19, 44, 41], ⟨179, true, (83839/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [66, 50, 37, 90, 68, 17], ⟨246, false, (430209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [67, 51, 38, 91, 68, 23], ⟨256, false, (93443/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [68, 52, 39, 92, 22, 45], ⟨169, true, (140869/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (140869/1000000)⟩, ⟨256, false, (93443/250000)⟩, ⟨246, false, (430209/1000000)⟩, ⟨179, true, (83839/500000)⟩, ⟨378, true, (120973/1000000)⟩, ⟨168, false, (213519/500000)⟩, ⟨368, true, (93047/500000)⟩, ⟨578, true, (19003/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 35, 36, 38, 55, 84, 81], ⟨579, true, (39081/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 18, 19, 89, 91, 86, 55], ⟨478, true, (101/800)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [67, 43, 88, 6, 59, 60, 25], ⟨127, true, (3029/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [68, 44, 89, 7, 14, 43, 95], ⟨267, true, (26031/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [69, 45, 90, 8, 91, 57, 4], ⟨167, true, (132953/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 84, 12, 22, 64, 20, 49], ⟨37, true, (221251/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [11, 85, 86, 1, 106, 18], ⟨78, true, (190089/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [12, 86, 87, 2, 64, 18, 103], ⟨237, true, (31013/200000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (31013/200000)⟩, ⟨78, true, (190089/1000000)⟩, ⟨37, true, (221251/1000000)⟩, ⟨167, true, (132953/1000000)⟩, ⟨267, true, (26031/200000)⟩, ⟨127, true, (3029/8000)⟩, ⟨478, true, (101/800)⟩, ⟨579, true, (39081/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨237, true, (31013/200000)⟩, ⟨78, true, (190089/1000000)⟩, ⟨37, true, (221251/1000000)⟩, ⟨167, true, (132953/1000000)⟩, ⟨267, true, (26031/200000)⟩, ⟨127, true, (3029/8000)⟩, ⟨478, true, (101/800)⟩, ⟨579, true, (39081/250000)⟩, ⟨169, true, (140869/1000000)⟩, ⟨256, false, (93443/250000)⟩, ⟨246, false, (430209/1000000)⟩, ⟨179, true, (83839/500000)⟩, ⟨378, true, (120973/1000000)⟩, ⟨168, false, (213519/500000)⟩, ⟨368, true, (93047/500000)⟩, ⟨127, false, (513453/1000000)⟩, ⟨57, false, (51389/100000)⟩, ⟨456, true, (229259/1000000)⟩, ⟨236, true, (9361/62500)⟩, ⟨68, true, (44713/250000)⟩, ⟨69, true, (4047/40000)⟩, ⟨679, true, (17537/125000)⟩, ⟨567, true, (70673/500000)⟩, ⟨367, true, (123433/1000000)⟩, ⟨134, false, (874437/1000000)⟩, ⟨129, true, (160709/500000)⟩, ⟨268, false, (106307/250000)⟩, ⟨146, false, (472783/1000000)⟩, ⟨278, true, (221511/1000000)⟩, ⟨137, true, (147427/1000000)⟩, ⟨259, true, (53879/250000)⟩, ⟨145, true, (125563/1000000)⟩, ⟨789, true, (130003/1000000)⟩, ⟨38, true, (12397/100000)⟩, ⟨16, true, (56359/500000)⟩, ⟨59, true, (2158/15625)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 31, 32, 34, 40, 44, 45, 47, 49, 52, 57, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [13, 50, 51, 3, 64, 26], ⟨267, false, (219763/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [14, 51, 52, 4, 26, 64, 40], ⟨279, false, (403879/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [15, 52, 53, 5, 60, 39], ⟨137, false, (70829/200000)⟩⟩, ⟨.polynomial 74, [72, 26], ⟨35, true, (723283/1000000)⟩⟩, ⟨.polynomial 0, [58, 7], ⟨124, true, (732803/1000000)⟩⟩, ⟨.polynomial 1, [9, 55], ⟨128, true, (146001/200000)⟩⟩, ⟨.polynomial 106, [82, 26, 69], ⟨29, true, (11487/40000)⟩⟩, ⟨.polynomial 3, [82, 80, 24], ⟨45, true, (415259/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (415259/1000000)⟩, ⟨29, true, (11487/40000)⟩, ⟨128, true, (146001/200000)⟩, ⟨124, true, (732803/1000000)⟩, ⟨35, true, (723283/1000000)⟩, ⟨137, false, (70829/200000)⟩, ⟨279, false, (403879/1000000)⟩, ⟨267, false, (219763/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 76, [82, 9, 14], ⟨48, true, (409339/1000000)⟩⟩, ⟨.polynomial 77, [82, 78, 31], ⟨57, true, (163673/500000)⟩⟩, ⟨.polynomial 4, [55, 83, 29], ⟨568, false, (302291/500000)⟩⟩, ⟨.polynomial 107, [45, 80, 14], ⟨17, true, (338671/1000000)⟩⟩, ⟨.polynomial 78, [56, 13, 63], ⟨17, false, (468623/1000000)⟩⟩, ⟨.polynomial 108, [82, 33, 34], ⟨79, true, (334471/1000000)⟩⟩, ⟨.polynomial 79, [32, 78, 72], ⟨123, true, (10493/31250)⟩⟩, ⟨.polynomial 80, [57, 81, 20], ⟨147, false, (403661/1000000)⟩⟩]
def state27 : List Endpoint := [⟨147, false, (403661/1000000)⟩, ⟨123, true, (10493/31250)⟩, ⟨79, true, (334471/1000000)⟩, ⟨17, false, (468623/1000000)⟩, ⟨17, true, (338671/1000000)⟩, ⟨568, false, (302291/500000)⟩, ⟨57, true, (163673/500000)⟩, ⟨48, true, (409339/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 81, [82, 20, 70], ⟨246, true, (63231/200000)⟩⟩, ⟨.polynomial 8, [57, 22, 68], ⟨278, false, (357387/1000000)⟩⟩, ⟨.polynomial 82, [82, 81, 26], ⟨129, true, (326869/1000000)⟩⟩, ⟨.polynomial 84, [78, 76, 26], ⟨359, true, (85581/250000)⟩⟩, ⟨.polynomial 9, [49, 32, 71], ⟨138, true, (1807/5000)⟩⟩, ⟨.polynomial 86, [24, 72, 71], ⟨168, true, (318953/1000000)⟩⟩, ⟨.polynomial 109, [72, 43, 54], ⟨689, true, (363299/1000000)⟩⟩, ⟨.polynomial 87, [101, 91, 16, 56, 69], ⟨28, true, (119659/1000000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (119659/1000000)⟩, ⟨689, true, (363299/1000000)⟩, ⟨168, true, (318953/1000000)⟩, ⟨138, true, (1807/5000)⟩, ⟨359, true, (85581/250000)⟩, ⟨129, true, (326869/1000000)⟩, ⟨278, false, (357387/1000000)⟩, ⟨246, true, (63231/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [20, 93, 26, 97, 40], ⟨36, true, (85467/500000)⟩⟩, ⟨.polynomial 12, [97, 95, 60, 96, 68], ⟨15, true, (36601/200000)⟩⟩, ⟨.polynomial 89, [99, 94, 61, 45, 71], ⟨69, true, (4073/40000)⟩⟩, ⟨.polynomial 90, [61, 28, 98, 96, 14], ⟨68, true, (183449/1000000)⟩⟩, ⟨.polynomial 110, [90, 7, 89, 88, 52], ⟨358, true, (103609/1000000)⟩⟩, ⟨.polynomial 111, [25, 85, 21, 0, 74], ⟨345, true, (125839/1000000)⟩⟩, ⟨.polynomial 16, [26, 82, 4, 10, 68], ⟨59, true, (37063/250000)⟩⟩, ⟨.polynomial 18, [108, 9, 102, 95, 71], ⟨16, true, (56817/500000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (56817/500000)⟩, ⟨59, true, (37063/250000)⟩, ⟨345, true, (125839/1000000)⟩, ⟨358, true, (103609/1000000)⟩, ⟨68, true, (183449/1000000)⟩, ⟨69, true, (4073/40000)⟩, ⟨15, true, (36601/200000)⟩, ⟨36, true, (85467/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 22, [26, 84, 13, 85, 73], ⟨189, true, (188923/1000000)⟩⟩, ⟨.polynomial 25, [97, 10, 96, 11, 59], ⟨169, true, (37303/250000)⟩⟩, ⟨.polynomial 112, [108, 39, 22, 100, 18], ⟨27, true, (82629/500000)⟩⟩, ⟨.polynomial 113, [36, 46, 21, 86, 22], ⟨789, true, (16799/125000)⟩⟩, ⟨.polynomial 114, [102, 86, 64, 90, 35], ⟨478, true, (26619/200000)⟩⟩, ⟨.polynomial 29, [28, 90, 108, 93, 82], ⟨148, true, (40157/200000)⟩⟩, ⟨.polynomial 31, [110, 89, 39, 91, 82], ⟨578, true, (154699/1000000)⟩⟩, ⟨.polynomial 32, [110, 89, 11, 90, 52], ⟨78, true, (19109/100000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (19109/100000)⟩, ⟨578, true, (154699/1000000)⟩, ⟨148, true, (40157/200000)⟩, ⟨478, true, (26619/200000)⟩, ⟨789, true, (16799/125000)⟩, ⟨27, true, (82629/500000)⟩, ⟨169, true, (37303/250000)⟩, ⟨189, true, (188923/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 115, [104, 0, 18, 5, 34, 109, 27], ⟨268, true, (36909/125000)⟩⟩, ⟨.polynomial 37, [93, 17, 22, 113, 71, 112, 84], ⟨125, true, (442183/1000000)⟩⟩, ⟨.polynomial 39, [111, 36, 92, 119, 2, 106, 57], ⟨68, true, (183679/1000000)⟩⟩, ⟨.polynomial 40, [39, 106, 23, 119, 12, 61, 89], ⟨256, true, (144947/1000000)⟩⟩, ⟨.polynomial 116, [104, 107, 96, 62, 24, 108, 53], ⟨139, true, (122611/500000)⟩⟩, ⟨.polynomial 117, [76, 108, 97, 28, 100, 109, 54], ⟨149, true, (26609/200000)⟩⟩, ⟨.polynomial 95, [98, 112, 0, 111, 101, 51, 44], ⟨145, true, (27847/200000)⟩⟩, ⟨.polynomial 41, [58, 114, 104, 41, 2, 75, 86], ⟨137, true, (39353/250000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (39353/250000)⟩, ⟨145, true, (27847/200000)⟩, ⟨149, true, (26609/200000)⟩, ⟨139, true, (122611/500000)⟩, ⟨256, true, (144947/1000000)⟩, ⟨68, true, (183679/1000000)⟩, ⟨125, true, (442183/1000000)⟩, ⟨268, true, (36909/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨137, true, (39353/250000)⟩, ⟨145, true, (27847/200000)⟩, ⟨149, true, (26609/200000)⟩, ⟨256, true, (144947/1000000)⟩, ⟨68, true, (183679/1000000)⟩, ⟨125, true, (442183/1000000)⟩, ⟨268, true, (36909/125000)⟩, ⟨78, true, (19109/100000)⟩, ⟨578, true, (154699/1000000)⟩, ⟨148, true, (40157/200000)⟩, ⟨478, true, (26619/200000)⟩, ⟨789, true, (16799/125000)⟩, ⟨169, true, (37303/250000)⟩, ⟨189, true, (188923/1000000)⟩, ⟨16, true, (56817/500000)⟩, ⟨59, true, (37063/250000)⟩, ⟨345, true, (125839/1000000)⟩, ⟨69, true, (4073/40000)⟩, ⟨15, true, (36601/200000)⟩, ⟨36, true, (85467/500000)⟩, ⟨28, true, (119659/1000000)⟩, ⟨168, true, (318953/1000000)⟩, ⟨359, true, (85581/250000)⟩, ⟨129, true, (326869/1000000)⟩, ⟨278, false, (357387/1000000)⟩, ⟨246, true, (63231/200000)⟩, ⟨123, true, (10493/31250)⟩, ⟨79, true, (334471/1000000)⟩, ⟨568, false, (302291/500000)⟩, ⟨57, true, (163673/500000)⟩, ⟨48, true, (409339/1000000)⟩, ⟨45, true, (415259/1000000)⟩, ⟨128, true, (146001/200000)⟩, ⟨124, true, (732803/1000000)⟩, ⟨35, true, (723283/1000000)⟩, ⟨137, false, (70829/200000)⟩, ⟨279, false, (403879/1000000)⟩, ⟨237, true, (31013/200000)⟩, ⟨37, true, (221251/1000000)⟩, ⟨167, true, (132953/1000000)⟩, ⟨267, true, (26031/200000)⟩, ⟨127, true, (3029/8000)⟩, ⟨579, true, (39081/250000)⟩, ⟨246, false, (430209/1000000)⟩, ⟨378, true, (120973/1000000)⟩, ⟨368, true, (93047/500000)⟩, ⟨57, false, (51389/100000)⟩, ⟨679, true, (17537/125000)⟩, ⟨567, true, (70673/500000)⟩, ⟨268, false, (106307/250000)⟩, ⟨146, false, (472783/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 55, 58, 60, 62, 64, 69, 70, 74, 75, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 96, [31, 44, 70, 38, 30, 73, 59], ⟨347, true, (12423/100000)⟩⟩, ⟨.polynomial 44, [6, 72, 67, 38, 24, 74, 36], ⟨259, true, (242677/1000000)⟩⟩, ⟨.polynomial 47, [78, 12, 23, 80, 34, 70, 51], ⟨147, true, (129261/500000)⟩⟩, ⟨.polynomial 98, [34, 24, 88, 12, 90, 70, 61], ⟨456, true, (46943/200000)⟩⟩, ⟨.polynomial 49, [38, 68, 77, 8, 33, 49, 32], ⟨37, true, (15017/62500)⟩⟩, ⟨.polynomial 50, [38, 69, 81, 15, 30, 70, 29], ⟨146, true, (76899/250000)⟩⟩, ⟨.polynomial 50, [39, 70, 82, 16, 31, 71, 56], ⟨278, true, (116259/500000)⟩⟩, ⟨.polynomial 118, [12, 71, 83, 15, 10, 72, 31], ⟨156, true, (2413/12500)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (2413/12500)⟩, ⟨278, true, (116259/500000)⟩, ⟨146, true, (76899/250000)⟩, ⟨37, true, (15017/62500)⟩, ⟨456, true, (46943/200000)⟩, ⟨147, true, (129261/500000)⟩, ⟨259, true, (242677/1000000)⟩, ⟨347, true, (12423/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 119, [98, 19, 87, 35, 28, 79, 44], ⟨38, true, (135517/1000000)⟩⟩, ⟨.polynomial 53, [97, 94, 12], ⟨25, true, (330947/1000000)⟩⟩, ⟨.polynomial 55, [97, 95, 6], ⟨45, true, (84143/200000)⟩⟩, ⟨.polynomial 57, [25, 92, 50], ⟨17, true, (339587/1000000)⟩⟩, ⟨.polynomial 58, [70, 19, 77], ⟨17, false, (233811/500000)⟩⟩, ⟨.polynomial 101, [94, 30, 60], ⟨79, true, (335121/1000000)⟩⟩, ⟨.polynomial 62, [70, 39, 90], ⟨146, false, (466131/1000000)⟩⟩, ⟨.polynomial 102, [92, 8, 23], ⟨258, true, (480217/1000000)⟩⟩]
def state33 : List Endpoint := [⟨258, true, (480217/1000000)⟩, ⟨146, false, (466131/1000000)⟩, ⟨79, true, (335121/1000000)⟩, ⟨17, false, (233811/500000)⟩, ⟨17, true, (339587/1000000)⟩, ⟨45, true, (84143/200000)⟩, ⟨25, true, (330947/1000000)⟩, ⟨38, true, (135517/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 103, [92, 70, 37], ⟨268, false, (417059/1000000)⟩⟩, ⟨.polynomial 66, [93, 92, 29], ⟨129, true, (83803/250000)⟩⟩, ⟨.polynomial 67, [72, 11, 83], ⟨127, false, (251747/500000)⟩⟩, ⟨.polynomial 120, [18, 19, 16], ⟨134, true, (135041/250000)⟩⟩, ⟨.polynomial 69, [20, 64, 85], ⟨138, true, (74277/200000)⟩⟩, ⟨.polynomial 121, [89, 31, 85], ⟨468, true, (63819/200000)⟩⟩, ⟨.polynomial 104, [70, 30, 86], ⟨568, true, (77809/200000)⟩⟩, ⟨.polynomial 72, [1, 66], ⟨248, true, (184903/1000000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (184903/1000000)⟩, ⟨568, true, (77809/200000)⟩, ⟨468, true, (63819/200000)⟩, ⟨138, true, (74277/200000)⟩, ⟨134, true, (135041/250000)⟩, ⟨127, false, (251747/500000)⟩, ⟨129, true, (83803/250000)⟩, ⟨268, false, (417059/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 73, [6, 5], ⟨179, true, (170229/1000000)⟩⟩, ⟨.polynomial 122, [47, 76], ⟨589, true, (124187/1000000)⟩⟩, ⟨.polynomial 105, [27], ⟨134, false, (172153/200000)⟩⟩, ⟨.polynomial 123, [43], ⟨135, false, (874161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 103, 45, 116, 23, 65, 99], ⟨367, true, (65301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 104, 46, 117, 58, 106, 71], ⟨567, true, (72503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 102, 44, 49, 16, 101, 5], ⟨679, true, (147223/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [77, 1, 112, 116, 91, 53, 102], ⟨369, false, (227603/500000)⟩⟩]
def state35 : List Endpoint := [⟨369, false, (227603/500000)⟩, ⟨679, true, (147223/1000000)⟩, ⟨567, true, (72503/500000)⟩, ⟨367, true, (65301/500000)⟩, ⟨135, false, (874161/1000000)⟩, ⟨134, false, (172153/200000)⟩, ⟨589, true, (124187/1000000)⟩, ⟨179, true, (170229/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [91, 9, 36, 117, 47, 112], ⟨69, true, (104711/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,5, false⟩, [20, 72, 114, 47, 51, 79], ⟨56, false, (45837/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [21, 73, 115, 48, 117, 41], ⟨68, true, (184457/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [22, 74, 116, 49, 125, 61, 72], ⟨236, true, (39091/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [94, 57, 1, 50, 25, 37, 106], ⟨456, true, (48679/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 0,9, false⟩, [95, 102, 44, 25, 119, 94], ⟨79, false, (260783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 32, 114, 63, 117, 112, 17], ⟨368, true, (193553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [95, 33, 115, 64, 93, 48], ⟨168, false, (210077/500000)⟩⟩]
def state36 : List Endpoint := [⟨168, false, (210077/500000)⟩, ⟨368, true, (193553/1000000)⟩, ⟨79, false, (260783/500000)⟩, ⟨456, true, (48679/200000)⟩, ⟨236, true, (39091/250000)⟩, ⟨68, true, (184457/1000000)⟩, ⟨56, false, (45837/200000)⟩, ⟨69, true, (104711/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨168, false, (210077/500000)⟩, ⟨368, true, (193553/1000000)⟩, ⟨79, false, (260783/500000)⟩, ⟨456, true, (48679/200000)⟩, ⟨236, true, (39091/250000)⟩, ⟨68, true, (184457/1000000)⟩, ⟨56, false, (45837/200000)⟩, ⟨69, true, (104711/1000000)⟩, ⟨369, false, (227603/500000)⟩, ⟨679, true, (147223/1000000)⟩, ⟨567, true, (72503/500000)⟩, ⟨367, true, (65301/500000)⟩, ⟨135, false, (874161/1000000)⟩, ⟨134, false, (172153/200000)⟩, ⟨589, true, (124187/1000000)⟩, ⟨248, true, (184903/1000000)⟩, ⟨468, true, (63819/200000)⟩, ⟨138, true, (74277/200000)⟩, ⟨134, true, (135041/250000)⟩, ⟨127, false, (251747/500000)⟩, ⟨129, true, (83803/250000)⟩, ⟨268, false, (417059/1000000)⟩, ⟨258, true, (480217/1000000)⟩, ⟨146, false, (466131/1000000)⟩, ⟨25, true, (330947/1000000)⟩, ⟨38, true, (135517/1000000)⟩, ⟨156, true, (2413/12500)⟩, ⟨278, true, (116259/500000)⟩, ⟨37, true, (15017/62500)⟩, ⟨147, true, (129261/500000)⟩, ⟨259, true, (242677/1000000)⟩, ⟨347, true, (12423/100000)⟩, ⟨137, true, (39353/250000)⟩, ⟨145, true, (27847/200000)⟩, ⟨149, true, (26609/200000)⟩, ⟨125, true, (442183/1000000)⟩, ⟨268, true, (36909/125000)⟩, ⟨148, true, (40157/200000)⟩, ⟨478, true, (26619/200000)⟩, ⟨789, true, (16799/125000)⟩, ⟨169, true, (37303/250000)⟩, ⟨189, true, (188923/1000000)⟩, ⟨16, true, (56817/500000)⟩, ⟨59, true, (37063/250000)⟩, ⟨15, true, (36601/200000)⟩, ⟨28, true, (119659/1000000)⟩, ⟨168, true, (318953/1000000)⟩, ⟨359, true, (85581/250000)⟩, ⟨123, true, (10493/31250)⟩, ⟨128, true, (146001/200000)⟩, ⟨267, true, (26031/200000)⟩, ⟨127, true, (3029/8000)⟩, ⟨246, false, (430209/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 45, 46, 49, 50, 51, 52, 53, 54, 55, 58, 60, 61, 62, 66, 72, 80, 81, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 29, 51, 80, 81, 76, 17], ⟨378, true, (61289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [53, 71, 51, 81, 36, 34, 27], ⟨157, true, (43271/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [54, 72, 52, 82, 22, 36, 42], ⟨179, true, (180243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [59, 49, 39, 81, 61, 18], ⟨246, false, (104899/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [60, 50, 40, 82, 61, 26], ⟨256, false, (363861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [61, 51, 41, 83, 35, 73, 19], ⟨569, true, (30817/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [62, 52, 42, 84, 26, 47], ⟨169, true, (75081/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [63, 74, 34, 58, 52, 67], ⟨78, false, (3883/12500)⟩⟩]
def state37 : List Endpoint := [⟨78, false, (3883/12500)⟩, ⟨169, true, (75081/500000)⟩, ⟨569, true, (30817/200000)⟩, ⟨256, false, (363861/1000000)⟩, ⟨246, false, (104899/250000)⟩, ⟨179, true, (180243/1000000)⟩, ⟨157, true, (43271/200000)⟩, ⟨378, true, (61289/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 37, 40, 39, 55, 79, 76], ⟨579, true, (167881/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [62, 48, 82, 8, 57, 58, 29], ⟨127, true, (391651/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [63, 49, 83, 9, 14, 46, 87], ⟨267, true, (3373/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [64, 50, 84, 10, 85, 57, 4], ⟨167, true, (8499/62500)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [12, 78, 79, 0, 56, 18, 73], ⟨57, false, (498663/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [13, 79, 80, 1, 98, 18], ⟨78, true, (48611/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [14, 80, 81, 2, 62, 18, 95], ⟨237, true, (160763/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [15, 81, 82, 3, 93, 36], ⟨267, false, (52961/250000)⟩⟩]
def state38 : List Endpoint := [⟨267, false, (52961/250000)⟩, ⟨237, true, (160763/1000000)⟩, ⟨78, true, (48611/250000)⟩, ⟨57, false, (498663/1000000)⟩, ⟨167, true, (8499/62500)⟩, ⟨267, true, (3373/25000)⟩, ⟨127, true, (391651/1000000)⟩, ⟨579, true, (167881/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [16, 82, 83, 4, 36, 93, 71], ⟨279, false, (3931/10000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [17, 83, 84, 5, 91, 71], ⟨137, false, (349079/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,8, false⟩, [18, 84, 85, 6, 35, 19], ⟨378, true, (125047/1000000)⟩⟩, ⟨.polynomial 74, [102, 30], ⟨35, true, (182613/250000)⟩⟩, ⟨.polynomial 1, [9, 86], ⟨128, true, (73477/100000)⟩⟩, ⟨.polynomial 3, [110, 108, 24], ⟨45, true, (85879/200000)⟩⟩, ⟨.polynomial 76, [110, 8, 60], ⟨48, true, (420539/1000000)⟩⟩, ⟨.polynomial 77, [110, 106, 33], ⟨57, true, (165503/500000)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (165503/500000)⟩, ⟨48, true, (420539/1000000)⟩, ⟨45, true, (85879/200000)⟩, ⟨128, true, (73477/100000)⟩, ⟨35, true, (182613/250000)⟩, ⟨378, true, (125047/1000000)⟩, ⟨137, false, (349079/1000000)⟩, ⟨279, false, (3931/10000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 4, [85, 111, 29], ⟨568, false, (598977/1000000)⟩⟩, ⟨.polynomial 107, [67, 108, 13], ⟨17, true, (171309/500000)⟩⟩, ⟨.polynomial 78, [86, 12, 93], ⟨17, false, (116067/250000)⟩⟩, ⟨.polynomial 108, [110, 34, 36], ⟨79, true, (172467/500000)⟩⟩, ⟨.polynomial 79, [32, 106, 102], ⟨123, true, (85591/250000)⟩⟩, ⟨.polynomial 80, [109, 19, 58], ⟨124, true, (743173/1000000)⟩⟩, ⟨.polynomial 80, [88, 110, 20], ⟨147, false, (78127/200000)⟩⟩, ⟨.polynomial 81, [111, 20, 101], ⟨246, true, (8023/25000)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (8023/25000)⟩, ⟨147, false, (78127/200000)⟩, ⟨124, true, (743173/1000000)⟩, ⟨123, true, (85591/250000)⟩, ⟨79, true, (172467/500000)⟩, ⟨17, false, (116067/250000)⟩, ⟨17, true, (171309/500000)⟩, ⟨568, false, (598977/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [88, 22, 99], ⟨278, false, (344361/1000000)⟩⟩, ⟨.polynomial 82, [111, 110, 26], ⟨129, true, (168081/500000)⟩⟩, ⟨.polynomial 84, [109, 107, 25], ⟨359, true, (353881/1000000)⟩⟩, ⟨.polynomial 9, [67, 16, 102], ⟨138, true, (375459/1000000)⟩⟩, ⟨.polynomial 86, [24, 103, 102], ⟨168, true, (5031/15625)⟩⟩, ⟨.polynomial 109, [103, 46, 76], ⟨689, true, (74923/200000)⟩⟩, ⟨.polynomial 124, [130, 124, 62, 63, 102], ⟨28, true, (124833/1000000)⟩⟩, ⟨.polynomial 88, [19, 122, 67, 126, 26], ⟨36, true, (90519/500000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (90519/500000)⟩, ⟨28, true, (124833/1000000)⟩, ⟨689, true, (74923/200000)⟩, ⟨168, true, (5031/15625)⟩, ⟨138, true, (375459/1000000)⟩, ⟨359, true, (353881/1000000)⟩, ⟨129, true, (168081/500000)⟩, ⟨278, false, (344361/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨36, true, (90519/500000)⟩, ⟨28, true, (124833/1000000)⟩, ⟨689, true, (74923/200000)⟩, ⟨168, true, (5031/15625)⟩, ⟨138, true, (375459/1000000)⟩, ⟨359, true, (353881/1000000)⟩, ⟨129, true, (168081/500000)⟩, ⟨278, false, (344361/1000000)⟩, ⟨246, true, (8023/25000)⟩, ⟨147, false, (78127/200000)⟩, ⟨124, true, (743173/1000000)⟩, ⟨123, true, (85591/250000)⟩, ⟨79, true, (172467/500000)⟩, ⟨17, false, (116067/250000)⟩, ⟨17, true, (171309/500000)⟩, ⟨568, false, (598977/1000000)⟩, ⟨57, true, (165503/500000)⟩, ⟨48, true, (420539/1000000)⟩, ⟨45, true, (85879/200000)⟩, ⟨128, true, (73477/100000)⟩, ⟨35, true, (182613/250000)⟩, ⟨137, false, (349079/1000000)⟩, ⟨279, false, (3931/10000)⟩, ⟨267, false, (52961/250000)⟩, ⟨237, true, (160763/1000000)⟩, ⟨78, true, (48611/250000)⟩, ⟨57, false, (498663/1000000)⟩, ⟨267, true, (3373/25000)⟩, ⟨127, true, (391651/1000000)⟩, ⟨579, true, (167881/1000000)⟩, ⟨78, false, (3883/12500)⟩, ⟨569, true, (30817/200000)⟩, ⟨256, false, (363861/1000000)⟩, ⟨246, false, (104899/250000)⟩, ⟨179, true, (180243/1000000)⟩, ⟨157, true, (43271/200000)⟩, ⟨168, false, (210077/500000)⟩, ⟨368, true, (193553/1000000)⟩, ⟨79, false, (260783/500000)⟩, ⟨369, false, (227603/500000)⟩, ⟨679, true, (147223/1000000)⟩, ⟨135, false, (874161/1000000)⟩, ⟨468, true, (63819/200000)⟩, ⟨134, true, (135041/250000)⟩, ⟨127, false, (251747/500000)⟩, ⟨268, false, (417059/1000000)⟩, ⟨146, false, (466131/1000000)⟩, ⟨38, true, (135517/1000000)⟩, ⟨278, true, (116259/500000)⟩, ⟨37, true, (15017/62500)⟩, ⟨259, true, (242677/1000000)⟩, ⟨145, true, (27847/200000)⟩, ⟨149, true, (26609/200000)⟩, ⟨148, true, (40157/200000)⟩, ⟨16, true, (56817/500000)⟩, ⟨59, true, (37063/250000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 48, 49, 52, 56, 58, 59, 61, 63, 65, 67, 68, 70, 73, 74, 77, 82, 83, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [89, 87, 55, 88, 62], ⟨15, true, (95517/500000)⟩⟩, ⟨.polynomial 90, [55, 26, 89, 87, 14], ⟨68, true, (18661/100000)⟩⟩, ⟨.polynomial 16, [22, 73, 1, 7, 43], ⟨59, true, (77523/500000)⟩⟩, ⟨.polynomial 18, [97, 6, 91, 84, 62], ⟨16, true, (56987/500000)⟩⟩, ⟨.polynomial 125, [15, 56, 10, 47, 65], ⟨139, true, (51899/200000)⟩⟩, ⟨.polynomial 20, [15, 76, 11, 56, 65], ⟨149, true, (34901/250000)⟩⟩, ⟨.polynomial 126, [25, 0, 12, 59, 67], ⟨189, true, (38861/200000)⟩⟩, ⟨.polynomial 127, [97, 9, 5, 38, 22], ⟨69, true, (106169/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (106169/1000000)⟩, ⟨189, true, (38861/200000)⟩, ⟨149, true, (34901/250000)⟩, ⟨139, true, (51899/200000)⟩, ⟨16, true, (56987/500000)⟩, ⟨59, true, (77523/500000)⟩, ⟨68, true, (18661/100000)⟩, ⟨15, true, (95517/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [89, 10, 88, 11, 53], ⟨169, true, (77667/500000)⟩⟩, ⟨.polynomial 112, [100, 37, 23, 92, 18], ⟨27, true, (17481/100000)⟩⟩, ⟨.polynomial 128, [26, 80, 35, 45, 23], ⟨578, true, (156919/1000000)⟩⟩, ⟨.polynomial 129, [27, 80, 97, 0, 41], ⟨567, true, (5843/40000)⟩⟩, ⟨.polynomial 113, [37, 46, 24, 82, 25], ⟨789, true, (18073/125000)⟩⟩, ⟨.polynomial 130, [37, 47, 41, 89, 35], ⟨137, true, (166369/1000000)⟩⟩, ⟨.polynomial 114, [97, 83, 62, 87, 37], ⟨478, true, (142903/1000000)⟩⟩, ⟨.polynomial 131, [43, 84, 42, 85, 22], ⟨167, true, (2222/15625)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (2222/15625)⟩, ⟨478, true, (142903/1000000)⟩, ⟨137, true, (166369/1000000)⟩, ⟨789, true, (18073/125000)⟩, ⟨567, true, (5843/40000)⟩, ⟨578, true, (156919/1000000)⟩, ⟨27, true, (17481/100000)⟩, ⟨169, true, (77667/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [104, 85, 14, 86, 52], ⟨78, true, (4873/25000)⟩⟩, ⟨.polynomial 132, [21, 86, 54, 87, 53], ⟨378, true, (125949/1000000)⟩⟩, ⟨.polynomial 133, [49, 8, 98, 34, 68, 104, 56], ⟨256, true, (9621/62500)⟩⟩, ⟨.polynomial 115, [100, 2, 22, 9, 38, 105, 32], ⟨268, true, (307467/1000000)⟩⟩, ⟨.polynomial 37, [91, 21, 26, 109, 70, 108, 82], ⟨125, true, (471599/1000000)⟩⟩, ⟨.polynomial 39, [107, 40, 90, 115, 4, 102, 65], ⟨68, true, (1889/10000)⟩⟩, ⟨.polynomial 117, [73, 102, 93, 30, 96, 103, 54], ⟨149, true, (70691/500000)⟩⟩, ⟨.polynomial 134, [94, 47, 18, 105, 28, 51, 64], ⟨279, true, (203259/1000000)⟩⟩]
def state44 : List Endpoint := [⟨279, true, (203259/1000000)⟩, ⟨149, true, (70691/500000)⟩, ⟨68, true, (1889/10000)⟩, ⟨125, true, (471599/1000000)⟩, ⟨268, true, (307467/1000000)⟩, ⟨256, true, (9621/62500)⟩, ⟨378, true, (125949/1000000)⟩, ⟨78, true, (4873/25000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 95, [95, 107, 1, 106, 98, 52, 46], ⟨145, true, (148107/1000000)⟩⟩, ⟨.polynomial 96, [43, 7, 100, 74, 42, 103, 89], ⟨347, true, (65913/500000)⟩⟩, ⟨.polynomial 44, [5, 102, 97, 50, 32, 104, 47], ⟨259, true, (258029/1000000)⟩⟩, ⟨.polynomial 47, [108, 12, 30, 110, 46, 100, 72], ⟨147, true, (267511/1000000)⟩⟩, ⟨.polynomial 49, [48, 97, 106, 6, 44, 65, 43], ⟨37, true, (249703/1000000)⟩⟩, ⟨.polynomial 135, [124, 31, 113, 21, 76, 109, 68], ⟨28, true, (15739/125000)⟩⟩, ⟨.polynomial 50, [40, 99, 111, 15, 38, 100, 37], ⟨146, true, (325967/1000000)⟩⟩, ⟨.polynomial 50, [41, 100, 112, 16, 39, 101, 77], ⟨278, true, (240813/1000000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (240813/1000000)⟩, ⟨146, true, (325967/1000000)⟩, ⟨28, true, (15739/125000)⟩, ⟨37, true, (249703/1000000)⟩, ⟨147, true, (267511/1000000)⟩, ⟨259, true, (258029/1000000)⟩, ⟨347, true, (65913/500000)⟩, ⟨145, true, (148107/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨278, true, (240813/1000000)⟩, ⟨146, true, (325967/1000000)⟩, ⟨28, true, (15739/125000)⟩, ⟨37, true, (249703/1000000)⟩, ⟨147, true, (267511/1000000)⟩, ⟨259, true, (258029/1000000)⟩, ⟨347, true, (65913/500000)⟩, ⟨145, true, (148107/1000000)⟩, ⟨279, true, (203259/1000000)⟩, ⟨149, true, (70691/500000)⟩, ⟨68, true, (1889/10000)⟩, ⟨125, true, (471599/1000000)⟩, ⟨268, true, (307467/1000000)⟩, ⟨256, true, (9621/62500)⟩, ⟨378, true, (125949/1000000)⟩, ⟨78, true, (4873/25000)⟩, ⟨167, true, (2222/15625)⟩, ⟨478, true, (142903/1000000)⟩, ⟨137, true, (166369/1000000)⟩, ⟨789, true, (18073/125000)⟩, ⟨567, true, (5843/40000)⟩, ⟨578, true, (156919/1000000)⟩, ⟨27, true, (17481/100000)⟩, ⟨169, true, (77667/500000)⟩, ⟨69, true, (106169/1000000)⟩, ⟨189, true, (38861/200000)⟩, ⟨16, true, (56987/500000)⟩, ⟨59, true, (77523/500000)⟩, ⟨15, true, (95517/500000)⟩, ⟨36, true, (90519/500000)⟩, ⟨359, true, (353881/1000000)⟩, ⟨278, false, (344361/1000000)⟩, ⟨246, true, (8023/25000)⟩, ⟨123, true, (85591/250000)⟩, ⟨79, true, (172467/500000)⟩, ⟨48, true, (420539/1000000)⟩, ⟨45, true, (85879/200000)⟩, ⟨128, true, (73477/100000)⟩, ⟨279, false, (3931/10000)⟩, ⟨237, true, (160763/1000000)⟩, ⟨57, false, (498663/1000000)⟩, ⟨267, true, (3373/25000)⟩, ⟨127, true, (391651/1000000)⟩, ⟨579, true, (167881/1000000)⟩, ⟨246, false, (104899/250000)⟩, ⟨179, true, (180243/1000000)⟩, ⟨168, false, (210077/500000)⟩, ⟨79, false, (260783/500000)⟩, ⟨679, true, (147223/1000000)⟩, ⟨468, true, (63819/200000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 32, 37, 39, 40, 43, 44, 49, 50, 51, 54, 56, 58, 59, 60, 61, 65, 66, 68, 70, 72, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 118, [11, 63, 75, 21, 13, 64, 31], ⟨156, true, (211313/1000000)⟩⟩, ⟨.polynomial 119, [90, 20, 79, 35, 3, 71, 39], ⟨38, true, (145599/1000000)⟩⟩, ⟨.polynomial 51, [38, 21, 71, 36, 37, 45, 60], ⟨479, true, (23499/125000)⟩⟩, ⟨.polynomial 53, [90, 87, 16], ⟨25, true, (10623/31250)⟩⟩, ⟨.polynomial 56, [88, 84, 24], ⟨57, true, (13283/40000)⟩⟩, ⟨.polynomial 99, [89, 63, 15], ⟨568, false, (297267/500000)⟩⟩, ⟨.polynomial 58, [63, 21, 70], ⟨17, false, (28987/62500)⟩⟩, ⟨.polynomial 101, [87, 31, 55], ⟨79, true, (43299/125000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (43299/125000)⟩, ⟨17, false, (28987/62500)⟩, ⟨568, false, (297267/500000)⟩, ⟨57, true, (13283/40000)⟩, ⟨25, true, (10623/31250)⟩, ⟨479, true, (23499/125000)⟩, ⟨38, true, (145599/1000000)⟩, ⟨156, true, (211313/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [63, 40, 83], ⟨146, false, (230683/500000)⟩⟩, ⟨.polynomial 136, [53, 21, 58], ⟨248, true, (103483/500000)⟩⟩, ⟨.polynomial 64, [87, 18, 7], ⟨249, true, (484251/1000000)⟩⟩, ⟨.polynomial 102, [87, 11, 32], ⟨258, true, (122683/250000)⟩⟩, ⟨.polynomial 66, [87, 86, 35], ⟨129, true, (170667/500000)⟩⟩, ⟨.polynomial 67, [66, 13, 77], ⟨127, false, (495199/1000000)⟩⟩, ⟨.polynomial 69, [32, 28, 78], ⟨138, true, (192659/500000)⟩⟩, ⟨.polynomial 137, [16, 64, 61], ⟨148, true, (56227/250000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (56227/250000)⟩, ⟨138, true, (192659/500000)⟩, ⟨127, false, (495199/1000000)⟩, ⟨129, true, (170667/500000)⟩, ⟨258, true, (122683/250000)⟩, ⟨249, true, (484251/1000000)⟩, ⟨248, true, (103483/500000)⟩, ⟨146, false, (230683/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 121, [83, 33, 79], ⟨468, true, (328903/1000000)⟩⟩, ⟨.polynomial 104, [37, 38, 80], ⟨568, true, (197997/500000)⟩⟩, ⟨.polynomial 70, [34, 82, 81], ⟨168, true, (20513/62500)⟩⟩, ⟨.polynomial 122, [49, 69], ⟨589, true, (6419/50000)⟩⟩, ⟨.polynomial 105, [27], ⟨134, false, (851893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [83, 95, 45, 108, 24, 60, 91], ⟨367, true, (133893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 96, 46, 109, 17, 98, 65], ⟨567, true, (147851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 94, 49, 52, 15, 93, 68], ⟨679, true, (152751/1000000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (152751/1000000)⟩, ⟨567, true, (147851/1000000)⟩, ⟨367, true, (133893/1000000)⟩, ⟨134, false, (851893/1000000)⟩, ⟨589, true, (6419/50000)⟩, ⟨168, true, (20513/62500)⟩, ⟨568, true, (197997/500000)⟩, ⟨468, true, (328903/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [64, 1, 104, 108, 20, 46], ⟨26, true, (95999/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [65, 2, 105, 109, 84, 55, 95], ⟨369, false, (88279/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [84, 8, 36, 110, 54, 108], ⟨16, true, (22963/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [85, 9, 37, 111, 54, 106], ⟨69, true, (107059/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,5, false⟩, [21, 44, 108, 1, 56, 68], ⟨56, false, (41493/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,9, false⟩, [22, 45, 109, 2, 110, 76], ⟨69, false, (23841/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [23, 46, 110, 3, 119, 63, 69], ⟨236, true, (159777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [88, 12, 41, 4, 67, 38, 100], ⟨456, true, (126861/500000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (126861/500000)⟩, ⟨236, true, (159777/1000000)⟩, ⟨69, false, (23841/100000)⟩, ⟨56, false, (41493/200000)⟩, ⟨69, true, (107059/1000000)⟩, ⟨16, true, (22963/200000)⟩, ⟨369, false, (88279/200000)⟩, ⟨26, true, (95999/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 33, 107, 64, 110, 105, 17], ⟨368, true, (200177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [88, 34, 108, 65, 86, 17], ⟨168, false, (206539/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [78, 101, 75, 111, 45, 41, 33], ⟨157, true, (46763/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [79, 102, 76, 112, 22, 44, 58], ⟨179, true, (23599/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [89, 17, 48, 111, 91, 26], ⟨246, false, (407349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [90, 18, 49, 112, 91, 25], ⟨256, false, (88353/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [91, 19, 50, 113, 91], ⟨268, false, (101951/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [92, 20, 51, 114, 44, 104, 19], ⟨569, true, (2536/15625)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (2536/15625)⟩, ⟨268, false, (101951/250000)⟩, ⟨256, false, (88353/250000)⟩, ⟨246, false, (407349/1000000)⟩, ⟨179, true, (23599/125000)⟩, ⟨157, true, (46763/200000)⟩, ⟨168, false, (206539/500000)⟩, ⟨368, true, (200177/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨569, true, (2536/15625)⟩, ⟨268, false, (101951/250000)⟩, ⟨256, false, (88353/250000)⟩, ⟨246, false, (407349/1000000)⟩, ⟨179, true, (23599/125000)⟩, ⟨157, true, (46763/200000)⟩, ⟨168, false, (206539/500000)⟩, ⟨368, true, (200177/1000000)⟩, ⟨456, true, (126861/500000)⟩, ⟨236, true, (159777/1000000)⟩, ⟨69, false, (23841/100000)⟩, ⟨56, false, (41493/200000)⟩, ⟨69, true, (107059/1000000)⟩, ⟨16, true, (22963/200000)⟩, ⟨369, false, (88279/200000)⟩, ⟨26, true, (95999/1000000)⟩, ⟨679, true, (152751/1000000)⟩, ⟨567, true, (147851/1000000)⟩, ⟨367, true, (133893/1000000)⟩, ⟨134, false, (851893/1000000)⟩, ⟨168, true, (20513/62500)⟩, ⟨468, true, (328903/1000000)⟩, ⟨148, true, (56227/250000)⟩, ⟨138, true, (192659/500000)⟩, ⟨127, false, (495199/1000000)⟩, ⟨129, true, (170667/500000)⟩, ⟨249, true, (484251/1000000)⟩, ⟨146, false, (230683/500000)⟩, ⟨568, false, (297267/500000)⟩, ⟨38, true, (145599/1000000)⟩, ⟨278, true, (240813/1000000)⟩, ⟨28, true, (15739/125000)⟩, ⟨37, true, (249703/1000000)⟩, ⟨147, true, (267511/1000000)⟩, ⟨259, true, (258029/1000000)⟩, ⟨347, true, (65913/500000)⟩, ⟨145, true, (148107/1000000)⟩, ⟨68, true, (1889/10000)⟩, ⟨268, true, (307467/1000000)⟩, ⟨256, true, (9621/62500)⟩, ⟨378, true, (125949/1000000)⟩, ⟨167, true, (2222/15625)⟩, ⟨478, true, (142903/1000000)⟩, ⟨137, true, (166369/1000000)⟩, ⟨789, true, (18073/125000)⟩, ⟨27, true, (17481/100000)⟩, ⟨189, true, (38861/200000)⟩, ⟨15, true, (95517/500000)⟩, ⟨359, true, (353881/1000000)⟩, ⟨123, true, (85591/250000)⟩, ⟨128, true, (73477/100000)⟩, ⟨127, true, (391651/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 31, 34, 38, 40, 42, 43, 44, 45, 46, 47, 50, 52, 53, 54, 56, 57, 58, 59, 62, 65, 68, 70, 73, 77, 82, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [55, 20, 38, 75, 25, 46], ⟨169, true, (39233/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [56, 65, 31, 52, 32, 60], ⟨78, false, (298127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 35, 45, 37, 50, 70, 67], ⟨579, true, (174921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [55, 47, 73, 43, 52, 53, 28], ⟨127, true, (397691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [56, 48, 74, 44, 13, 42, 78], ⟨267, true, (138407/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [11, 68, 69, 46, 52, 16, 65], ⟨57, false, (242747/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [12, 69, 70, 47, 87, 43], ⟨78, true, (7951/40000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,9, false⟩, [13, 70, 71, 48, 87, 17, 65], ⟨79, false, (514531/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, false, (514531/1000000)⟩, ⟨78, true, (7951/40000)⟩, ⟨57, false, (242747/500000)⟩, ⟨267, true, (138407/1000000)⟩, ⟨127, true, (397691/1000000)⟩, ⟨579, true, (174921/1000000)⟩, ⟨78, false, (298127/1000000)⟩, ⟨169, true, (39233/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [14, 71, 72, 49, 57, 17, 86], ⟨237, true, (6567/40000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [15, 72, 73, 50, 84, 10], ⟨267, false, (203241/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [16, 73, 74, 51, 35, 84, 64], ⟨279, false, (383459/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [17, 74, 75, 52, 82, 64], ⟨137, false, (343697/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,8, false⟩, [18, 75, 76, 53, 35, 19], ⟨378, true, (131817/1000000)⟩⟩, ⟨.polynomial 74, [92, 31], ⟨35, true, (733743/1000000)⟩⟩, ⟨.polynomial 1, [9, 77], ⟨128, true, (738257/1000000)⟩⟩, ⟨.polynomial 138, [30, 98, 54], ⟨25, true, (68587/200000)⟩⟩]
def state52 : List Endpoint := [⟨25, true, (68587/200000)⟩, ⟨128, true, (738257/1000000)⟩, ⟨35, true, (733743/1000000)⟩, ⟨378, true, (131817/1000000)⟩, ⟨137, false, (343697/1000000)⟩, ⟨279, false, (383459/1000000)⟩, ⟨267, false, (203241/1000000)⟩, ⟨237, true, (6567/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 3, [101, 99, 24], ⟨45, true, (219861/500000)⟩⟩, ⟨.polynomial 76, [101, 10, 59], ⟨48, true, (217339/500000)⟩⟩, ⟨.polynomial 77, [101, 97, 35], ⟨57, true, (333851/1000000)⟩⟩, ⟨.polynomial 107, [32, 98, 60], ⟨17, true, (350023/1000000)⟩⟩, ⟨.polynomial 78, [79, 13, 84], ⟨17, false, (459937/1000000)⟩⟩, ⟨.polynomial 108, [100, 33, 37], ⟨79, true, (35281/100000)⟩⟩, ⟨.polynomial 79, [31, 97, 93], ⟨123, true, (345777/1000000)⟩⟩, ⟨.polynomial 80, [100, 19, 56], ⟨124, true, (379101/500000)⟩⟩]
def state53 : List Endpoint := [⟨124, true, (379101/500000)⟩, ⟨123, true, (345777/1000000)⟩, ⟨79, true, (35281/100000)⟩, ⟨17, false, (459937/1000000)⟩, ⟨17, true, (350023/1000000)⟩, ⟨57, true, (333851/1000000)⟩, ⟨48, true, (217339/500000)⟩, ⟨45, true, (219861/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 80, [81, 101, 20], ⟨147, false, (76919/200000)⟩⟩, ⟨.polynomial 81, [102, 20, 92], ⟨246, true, (324407/1000000)⟩⟩, ⟨.polynomial 8, [81, 22, 90], ⟨278, false, (338321/1000000)⟩⟩, ⟨.polynomial 82, [102, 101, 26], ⟨129, true, (85733/250000)⟩⟩, ⟨.polynomial 84, [100, 98, 25], ⟨359, true, (360921/1000000)⟩⟩, ⟨.polynomial 9, [72, 16, 93], ⟨138, true, (195593/500000)⟩⟩, ⟨.polynomial 109, [93, 46, 74], ⟨689, true, (78067/200000)⟩⟩, ⟨.polynomial 124, [118, 113, 15, 60, 93], ⟨28, true, (130633/1000000)⟩⟩]
def state54 : List Endpoint := [⟨28, true, (130633/1000000)⟩, ⟨689, true, (78067/200000)⟩, ⟨138, true, (195593/500000)⟩, ⟨359, true, (360921/1000000)⟩, ⟨129, true, (85733/250000)⟩, ⟨278, false, (338321/1000000)⟩, ⟨246, true, (324407/1000000)⟩, ⟨147, false, (76919/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 139, [16, 111, 77, 115, 26], ⟨26, true, (99177/1000000)⟩⟩, ⟨.polynomial 88, [19, 112, 65, 116, 27], ⟨36, true, (94193/500000)⟩⟩, ⟨.polynomial 90, [47, 27, 115, 113, 13], ⟨68, true, (47487/250000)⟩⟩, ⟨.polynomial 20, [11, 100, 7, 71, 91], ⟨149, true, (73043/500000)⟩⟩, ⟨.polynomial 126, [21, 0, 8, 58, 93], ⟨189, true, (211333/1000000)⟩⟩, ⟨.polynomial 140, [4, 57, 2, 112, 38], ⟨16, true, (123137/1000000)⟩⟩, ⟨.polynomial 127, [121, 7, 3, 38, 66], ⟨69, true, (7057/62500)⟩⟩, ⟨.polynomial 25, [114, 8, 113, 59, 40], ⟨169, true, (20483/125000)⟩⟩]
def state55 : List Endpoint := [⟨169, true, (20483/125000)⟩, ⟨69, true, (7057/62500)⟩, ⟨16, true, (123137/1000000)⟩, ⟨189, true, (211333/1000000)⟩, ⟨149, true, (73043/500000)⟩, ⟨68, true, (47487/250000)⟩, ⟨36, true, (94193/500000)⟩, ⟨26, true, (99177/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨169, true, (20483/125000)⟩, ⟨69, true, (7057/62500)⟩, ⟨16, true, (123137/1000000)⟩, ⟨189, true, (211333/1000000)⟩, ⟨68, true, (47487/250000)⟩, ⟨36, true, (94193/500000)⟩, ⟨26, true, (99177/1000000)⟩, ⟨28, true, (130633/1000000)⟩, ⟨689, true, (78067/200000)⟩, ⟨138, true, (195593/500000)⟩, ⟨359, true, (360921/1000000)⟩, ⟨129, true, (85733/250000)⟩, ⟨278, false, (338321/1000000)⟩, ⟨246, true, (324407/1000000)⟩, ⟨147, false, (76919/200000)⟩, ⟨124, true, (379101/500000)⟩, ⟨123, true, (345777/1000000)⟩, ⟨79, true, (35281/100000)⟩, ⟨17, false, (459937/1000000)⟩, ⟨17, true, (350023/1000000)⟩, ⟨57, true, (333851/1000000)⟩, ⟨48, true, (217339/500000)⟩, ⟨45, true, (219861/500000)⟩, ⟨128, true, (738257/1000000)⟩, ⟨137, false, (343697/1000000)⟩, ⟨279, false, (383459/1000000)⟩, ⟨267, false, (203241/1000000)⟩, ⟨237, true, (6567/40000)⟩, ⟨79, false, (514531/1000000)⟩, ⟨78, true, (7951/40000)⟩, ⟨57, false, (242747/500000)⟩, ⟨267, true, (138407/1000000)⟩, ⟨127, true, (397691/1000000)⟩, ⟨579, true, (174921/1000000)⟩, ⟨78, false, (298127/1000000)⟩, ⟨569, true, (2536/15625)⟩, ⟨268, false, (101951/250000)⟩, ⟨256, false, (88353/250000)⟩, ⟨246, false, (407349/1000000)⟩, ⟨179, true, (23599/125000)⟩, ⟨157, true, (46763/200000)⟩, ⟨168, false, (206539/500000)⟩, ⟨368, true, (200177/1000000)⟩, ⟨369, false, (88279/200000)⟩, ⟨168, true, (20513/62500)⟩, ⟨468, true, (328903/1000000)⟩, ⟨127, false, (495199/1000000)⟩, ⟨249, true, (484251/1000000)⟩, ⟨146, false, (230683/500000)⟩, ⟨38, true, (145599/1000000)⟩, ⟨278, true, (240813/1000000)⟩, ⟨37, true, (249703/1000000)⟩, ⟨259, true, (258029/1000000)⟩, ⟨145, true, (148107/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 54, 60, 61, 64, 66, 67, 69, 70, 72, 74, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 112, [86, 32, 19, 79, 14], ⟨27, true, (90403/500000)⟩⟩, ⟨.polynomial 128, [21, 67, 30, 41, 19], ⟨578, true, (33711/200000)⟩⟩, ⟨.polynomial 141, [22, 41, 21, 35, 30], ⟨157, true, (241491/1000000)⟩⟩, ⟨.polynomial 129, [23, 68, 84, 1, 37], ⟨567, true, (39181/250000)⟩⟩, ⟨.polynomial 113, [33, 43, 21, 70, 22], ⟨789, true, (15293/100000)⟩⟩, ⟨.polynomial 142, [86, 0, 22, 70, 39], ⟨679, true, (39441/250000)⟩⟩, ⟨.polynomial 130, [33, 45, 38, 78, 31], ⟨137, true, (177281/1000000)⟩⟩, ⟨.polynomial 114, [86, 72, 57, 76, 33], ⟨478, true, (152747/1000000)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (152747/1000000)⟩, ⟨137, true, (177281/1000000)⟩, ⟨679, true, (39441/250000)⟩, ⟨789, true, (15293/100000)⟩, ⟨567, true, (39181/250000)⟩, ⟨157, true, (241491/1000000)⟩, ⟨578, true, (33711/200000)⟩, ⟨27, true, (90403/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 131, [40, 73, 39, 74, 20], ⟨167, true, (73683/500000)⟩⟩, ⟨.polynomial 32, [92, 74, 13, 75, 50], ⟨78, true, (199011/1000000)⟩⟩, ⟨.polynomial 132, [19, 75, 52, 76, 51], ⟨378, true, (66569/500000)⟩⟩, ⟨.polynomial 133, [46, 10, 87, 31, 63, 92, 39], ⟨256, true, (82007/500000)⟩⟩, ⟨.polynomial 115, [89, 2, 56, 11, 35, 93, 30], ⟨268, true, (318539/1000000)⟩⟩, ⟨.polynomial 37, [80, 20, 24, 97, 65, 96, 73], ⟨125, true, (489731/1000000)⟩⟩, ⟨.polynomial 39, [95, 37, 79, 102, 4, 91, 60], ⟨68, true, (193487/1000000)⟩⟩, ⟨.polynomial 117, [68, 91, 82, 28, 85, 92, 52], ⟨149, true, (74407/500000)⟩⟩]
def state57 : List Endpoint := [⟨149, true, (74407/500000)⟩, ⟨68, true, (193487/1000000)⟩, ⟨125, true, (489731/1000000)⟩, ⟨268, true, (318539/1000000)⟩, ⟨256, true, (82007/500000)⟩, ⟨378, true, (66569/500000)⟩, ⟨78, true, (199011/1000000)⟩, ⟨167, true, (73683/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 95, [83, 95, 0, 94, 86, 48, 41], ⟨145, true, (77549/500000)⟩⟩, ⟨.polynomial 96, [39, 6, 88, 68, 38, 91, 79], ⟨347, true, (69709/500000)⟩⟩, ⟨.polynomial 44, [4, 90, 85, 45, 29, 92, 42], ⟨259, true, (269731/1000000)⟩⟩, ⟨.polynomial 47, [96, 11, 63, 98, 42, 88, 55], ⟨147, true, (139021/500000)⟩⟩, ⟨.polynomial 135, [109, 28, 100, 21, 69, 96, 63], ⟨28, true, (136709/1000000)⟩⟩, ⟨.polynomial 50, [36, 86, 98, 13, 34, 87, 33], ⟨146, true, (339583/1000000)⟩⟩, ⟨.polynomial 50, [37, 87, 99, 14, 35, 88, 70], ⟨278, true, (249017/1000000)⟩⟩, ⟨.polynomial 143, [7, 0, 34, 15, 70, 89, 82], ⟨789, true, (76817/500000)⟩⟩]
def state58 : List Endpoint := [⟨789, true, (76817/500000)⟩, ⟨278, true, (249017/1000000)⟩, ⟨146, true, (339583/1000000)⟩, ⟨28, true, (136709/1000000)⟩, ⟨147, true, (139021/500000)⟩, ⟨259, true, (269731/1000000)⟩, ⟨347, true, (69709/500000)⟩, ⟨145, true, (77549/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨789, true, (76817/500000)⟩, ⟨278, true, (249017/1000000)⟩, ⟨146, true, (339583/1000000)⟩, ⟨28, true, (136709/1000000)⟩, ⟨147, true, (139021/500000)⟩, ⟨259, true, (269731/1000000)⟩, ⟨347, true, (69709/500000)⟩, ⟨145, true, (77549/500000)⟩, ⟨149, true, (74407/500000)⟩, ⟨68, true, (193487/1000000)⟩, ⟨125, true, (489731/1000000)⟩, ⟨268, true, (318539/1000000)⟩, ⟨256, true, (82007/500000)⟩, ⟨378, true, (66569/500000)⟩, ⟨78, true, (199011/1000000)⟩, ⟨167, true, (73683/500000)⟩, ⟨478, true, (152747/1000000)⟩, ⟨137, true, (177281/1000000)⟩, ⟨679, true, (39441/250000)⟩, ⟨567, true, (39181/250000)⟩, ⟨157, true, (241491/1000000)⟩, ⟨578, true, (33711/200000)⟩, ⟨27, true, (90403/500000)⟩, ⟨169, true, (20483/125000)⟩, ⟨69, true, (7057/62500)⟩, ⟨16, true, (123137/1000000)⟩, ⟨189, true, (211333/1000000)⟩, ⟨36, true, (94193/500000)⟩, ⟨26, true, (99177/1000000)⟩, ⟨359, true, (360921/1000000)⟩, ⟨278, false, (338321/1000000)⟩, ⟨246, true, (324407/1000000)⟩, ⟨123, true, (345777/1000000)⟩, ⟨79, true, (35281/100000)⟩, ⟨279, false, (383459/1000000)⟩, ⟨237, true, (6567/40000)⟩, ⟨79, false, (514531/1000000)⟩, ⟨57, false, (242747/500000)⟩, ⟨127, true, (397691/1000000)⟩, ⟨246, false, (407349/1000000)⟩, ⟨179, true, (23599/125000)⟩, ⟨168, false, (206539/500000)⟩, ⟨168, true, (20513/62500)⟩, ⟨468, true, (328903/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (34028346741/125000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 34, 36, 37, 40, 41, 49, 51, 52, 54, 56, 62, 63, 65, 68, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 118, [10, 55, 66, 21, 12, 56, 30], ⟨156, true, (226039/1000000)⟩⟩, ⟨.polynomial 119, [77, 1, 70, 34, 4, 62, 35], ⟨38, true, (155983/1000000)⟩⟩, ⟨.polynomial 53, [30, 75, 14], ⟨25, true, (356191/1000000)⟩⟩, ⟨.polynomial 56, [76, 73, 22], ⟨57, true, (85681/250000)⟩⟩, ⟨.polynomial 99, [77, 56, 13], ⟨568, false, (589947/1000000)⟩⟩, ⟨.polynomial 57, [30, 75, 20], ⟨17, true, (363503/1000000)⟩⟩, ⟨.polynomial 58, [57, 20, 62], ⟨17, false, (459701/1000000)⟩⟩, ⟨.polynomial 101, [77, 31, 25], ⟨79, true, (90919/250000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (90919/250000)⟩, ⟨17, false, (459701/1000000)⟩, ⟨17, true, (363503/1000000)⟩, ⟨568, false, (589947/1000000)⟩, ⟨57, true, (85681/250000)⟩, ⟨25, true, (356191/1000000)⟩, ⟨38, true, (155983/1000000)⟩, ⟨156, true, (226039/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [57, 39, 74], ⟨146, false, (457879/1000000)⟩⟩, ⟨.polynomial 102, [76, 10, 30], ⟨258, true, (127643/250000)⟩⟩, ⟨.polynomial 103, [76, 21, 52], ⟨128, true, (739747/1000000)⟩⟩, ⟨.polynomial 66, [77, 76, 34], ⟨129, true, (43733/125000)⟩⟩, ⟨.polynomial 69, [29, 25, 68], ⟨138, true, (403419/1000000)⟩⟩, ⟨.polynomial 137, [15, 56, 54], ⟨148, true, (15963/62500)⟩⟩, ⟨.polynomial 121, [73, 30, 69], ⟨468, true, (338747/1000000)⟩⟩, ⟨.polynomial 70, [30, 71, 70], ⟨168, true, (166683/500000)⟩⟩]
def state60 : List Endpoint := [⟨168, true, (166683/500000)⟩, ⟨468, true, (338747/1000000)⟩, ⟨148, true, (15963/62500)⟩, ⟨138, true, (403419/1000000)⟩, ⟨129, true, (43733/125000)⟩, ⟨128, true, (739747/1000000)⟩, ⟨258, true, (127643/250000)⟩, ⟨146, false, (457879/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 122, [45, 60], ⟨589, true, (65467/500000)⟩⟩, ⟨.polynomial 105, [24], ⟨134, false, (422451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 80, 43, 45, 10, 79, 58], ⟨679, true, (15861/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [56, 38, 89, 92, 16, 41], ⟨26, true, (20573/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [13, 35, 90, 45, 92, 34], ⟨68, true, (193707/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,9, false⟩, [14, 36, 91, 46, 92, 57], ⟨69, false, (113341/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [15, 37, 92, 47, 98, 54, 57], ⟨236, true, (163203/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,7, false⟩, [16, 38, 93, 48, 45, 61], ⟨267, true, (27683/200000)⟩⟩]
def state61 : List Endpoint := [⟨267, true, (27683/200000)⟩, ⟨236, true, (163203/1000000)⟩, ⟨69, false, (113341/500000)⟩, ⟨68, true, (193707/1000000)⟩, ⟨26, true, (20573/200000)⟩, ⟨679, true, (15861/100000)⟩, ⟨134, false, (422451/500000)⟩, ⟨589, true, (65467/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,7, true⟩, [17, 39, 94, 49, 20, 44], ⟨567, true, (158721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 27, 91, 56, 94, 89, 12], ⟨368, true, (4161/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [75, 28, 92, 57, 73, 12], ⟨168, false, (81307/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [66, 86, 3, 95, 37, 34, 26], ⟨157, true, (61923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [67, 87, 4, 96, 16, 36, 51], ⟨179, true, (3963/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [76, 13, 40, 95, 77, 19], ⟨256, false, (17301/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [77, 14, 41, 96, 77], ⟨268, false, (201323/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [78, 15, 42, 97, 41, 89], ⟨156, true, (227471/1000000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (227471/1000000)⟩, ⟨268, false, (201323/500000)⟩, ⟨256, false, (17301/50000)⟩, ⟨179, true, (3963/20000)⟩, ⟨157, true, (61923/250000)⟩, ⟨168, false, (81307/200000)⟩, ⟨368, true, (4161/20000)⟩, ⟨567, true, (158721/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨156, true, (227471/1000000)⟩, ⟨268, false, (201323/500000)⟩, ⟨256, false, (17301/50000)⟩, ⟨179, true, (3963/20000)⟩, ⟨157, true, (61923/250000)⟩, ⟨168, false, (81307/200000)⟩, ⟨368, true, (4161/20000)⟩, ⟨567, true, (158721/1000000)⟩, ⟨236, true, (163203/1000000)⟩, ⟨69, false, (113341/500000)⟩, ⟨68, true, (193707/1000000)⟩, ⟨26, true, (20573/200000)⟩, ⟨679, true, (15861/100000)⟩, ⟨134, false, (422451/500000)⟩, ⟨589, true, (65467/500000)⟩, ⟨168, true, (166683/500000)⟩, ⟨468, true, (338747/1000000)⟩, ⟨148, true, (15963/62500)⟩, ⟨138, true, (403419/1000000)⟩, ⟨129, true, (43733/125000)⟩, ⟨128, true, (739747/1000000)⟩, ⟨146, false, (457879/1000000)⟩, ⟨17, true, (363503/1000000)⟩, ⟨568, false, (589947/1000000)⟩, ⟨38, true, (155983/1000000)⟩, ⟨789, true, (76817/500000)⟩, ⟨278, true, (249017/1000000)⟩, ⟨28, true, (136709/1000000)⟩, ⟨147, true, (139021/500000)⟩, ⟨259, true, (269731/1000000)⟩, ⟨347, true, (69709/500000)⟩, ⟨145, true, (77549/500000)⟩, ⟨268, true, (318539/1000000)⟩, ⟨256, true, (82007/500000)⟩, ⟨378, true, (66569/500000)⟩, ⟨167, true, (73683/500000)⟩, ⟨137, true, (177281/1000000)⟩, ⟨578, true, (33711/200000)⟩, ⟨69, true, (7057/62500)⟩, ⟨16, true, (123137/1000000)⟩, ⟨189, true, (211333/1000000)⟩, ⟨359, true, (360921/1000000)⟩, ⟨123, true, (345777/1000000)⟩, ⟨127, true, (397691/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨138, false, (33165335377/50000000000)⟩, ⟨289, false, (437716247611/500000000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 30, 32, 33, 35, 36, 37, 38, 39, 43, 44, 45, 47, 49, 53, 56, 57, 58, 61, 64, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [47, 15, 32, 63, 29, 56, 14], ⟨569, true, (168323/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [48, 16, 33, 64, 20, 41], ⟨169, true, (41099/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [49, 57, 28, 45, 29, 53], ⟨78, false, (291439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 31, 39, 33, 44, 61, 59], ⟨579, true, (181167/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [48, 29, 63, 38, 46, 24, 23], ⟨127, true, (402817/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [49, 30, 64, 39, 13, 37, 67], ⟨267, true, (141721/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [11, 60, 61, 41, 75, 16], ⟨78, true, (101537/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,9, false⟩, [12, 61, 62, 42, 75, 16, 57], ⟨79, false, (506023/1000000)⟩⟩]
def state63 : List Endpoint := [⟨79, false, (506023/1000000)⟩, ⟨78, true, (101537/500000)⟩, ⟨267, true, (141721/1000000)⟩, ⟨127, true, (402817/1000000)⟩, ⟨579, true, (181167/1000000)⟩, ⟨78, false, (291439/1000000)⟩, ⟨169, true, (41099/250000)⟩, ⟨569, true, (168323/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [13, 62, 63, 43, 50, 16, 74], ⟨237, true, (33377/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [14, 63, 64, 44, 72, 10], ⟨267, false, (197151/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [15, 64, 65, 45, 29, 72, 56], ⟨279, false, (37359/100000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [16, 65, 66, 46, 71, 56], ⟨137, false, (338553/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,8, false⟩, [17, 66, 67, 47, 30, 18], ⟨378, true, (139881/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,6, true⟩, [18, 67, 68, 48, 13, 36], ⟨567, false, (53599/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,6, true⟩, [19, 68, 69, 49, 19], ⟨167, false, (44107/200000)⟩⟩, ⟨.polynomial 138, [26, 85, 48], ⟨25, true, (359879/1000000)⟩⟩]
def state64 : List Endpoint := [⟨25, true, (359879/1000000)⟩, ⟨167, false, (44107/200000)⟩, ⟨567, false, (53599/200000)⟩, ⟨378, true, (139881/1000000)⟩, ⟨137, false, (338553/1000000)⟩, ⟨279, false, (37359/100000)⟩, ⟨267, false, (197151/1000000)⟩, ⟨237, true, (33377/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 77, [86, 83, 23], ⟨57, true, (344721/1000000)⟩⟩, ⟨.polynomial 4, [69, 87, 27], ⟨568, false, (589727/1000000)⟩⟩, ⟨.polynomial 144, [1, 11, 55], ⟨58, true, (14327/20000)⟩⟩, ⟨.polynomial 78, [70, 12, 74], ⟨17, false, (227819/500000)⟩⟩, ⟨.polynomial 108, [87, 58, 32], ⟨79, true, (182261/500000)⟩⟩, ⟨.polynomial 79, [29, 84, 81], ⟨123, true, (349203/1000000)⟩⟩, ⟨.polynomial 80, [87, 17, 50], ⟨124, true, (773859/1000000)⟩⟩, ⟨.polynomial 80, [72, 88, 18], ⟨147, false, (379469/1000000)⟩⟩]
def state65 : List Endpoint := [⟨147, false, (379469/1000000)⟩, ⟨124, true, (773859/1000000)⟩, ⟨123, true, (349203/1000000)⟩, ⟨79, true, (182261/500000)⟩, ⟨17, false, (227819/500000)⟩, ⟨58, true, (14327/20000)⟩, ⟨568, false, (589727/1000000)⟩, ⟨57, true, (344721/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 81, [89, 18, 81], ⟨246, true, (327721/1000000)⟩⟩, ⟨.polynomial 7, [88, 57, 40], ⟨128, true, (148981/200000)⟩⟩, ⟨.polynomial 8, [73, 21, 81], ⟨278, false, (66639/200000)⟩⟩, ⟨.polynomial 82, [90, 89, 25], ⟨129, true, (87599/250000)⟩⟩, ⟨.polynomial 84, [89, 87, 24], ⟨359, true, (367167/1000000)⟩⟩, ⟨.polynomial 9, [65, 16, 84], ⟨138, true, (205081/500000)⟩⟩, ⟨.polynomial 109, [84, 42, 55], ⟨689, true, (101311/250000)⟩⟩, ⟨.polynomial 124, [104, 12, 15, 55, 84], ⟨28, true, (28017/200000)⟩⟩]
def state66 : List Endpoint := [⟨28, true, (28017/200000)⟩, ⟨689, true, (101311/250000)⟩, ⟨138, true, (205081/500000)⟩, ⟨359, true, (367167/1000000)⟩, ⟨129, true, (87599/250000)⟩, ⟨278, false, (66639/200000)⟩, ⟨128, true, (148981/200000)⟩, ⟨246, true, (327721/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨28, true, (28017/200000)⟩, ⟨689, true, (101311/250000)⟩, ⟨138, true, (205081/500000)⟩, ⟨359, true, (367167/1000000)⟩, ⟨129, true, (87599/250000)⟩, ⟨278, false, (66639/200000)⟩, ⟨128, true, (148981/200000)⟩, ⟨246, true, (327721/1000000)⟩, ⟨147, false, (379469/1000000)⟩, ⟨124, true, (773859/1000000)⟩, ⟨123, true, (349203/1000000)⟩, ⟨79, true, (182261/500000)⟩, ⟨17, false, (227819/500000)⟩, ⟨58, true, (14327/20000)⟩, ⟨568, false, (589727/1000000)⟩, ⟨57, true, (344721/1000000)⟩, ⟨167, false, (44107/200000)⟩, ⟨567, false, (53599/200000)⟩, ⟨137, false, (338553/1000000)⟩, ⟨279, false, (37359/100000)⟩, ⟨267, false, (197151/1000000)⟩, ⟨237, true, (33377/200000)⟩, ⟨79, false, (506023/1000000)⟩, ⟨78, true, (101537/500000)⟩, ⟨267, true, (141721/1000000)⟩, ⟨127, true, (402817/1000000)⟩, ⟨579, true, (181167/1000000)⟩, ⟨78, false, (291439/1000000)⟩, ⟨569, true, (168323/1000000)⟩, ⟨268, false, (201323/500000)⟩, ⟨256, false, (17301/50000)⟩, ⟨179, true, (3963/20000)⟩, ⟨157, true, (61923/250000)⟩, ⟨168, false, (81307/200000)⟩, ⟨368, true, (4161/20000)⟩, ⟨69, false, (113341/500000)⟩, ⟨168, true, (166683/500000)⟩, ⟨468, true, (338747/1000000)⟩, ⟨148, true, (15963/62500)⟩, ⟨146, false, (457879/1000000)⟩, ⟨17, true, (363503/1000000)⟩, ⟨278, true, (249017/1000000)⟩, ⟨259, true, (269731/1000000)⟩, ⟨145, true, (77549/500000)⟩, ⟨268, true, (318539/1000000)⟩, ⟨256, true, (82007/500000)⟩, ⟨167, true, (73683/500000)⟩, ⟨16, true, (123137/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 41, 47, 48, 49, 53, 54, 58, 61, 63, 64, 65, 67, 71, 76, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 90, [47, 23, 67, 66, 12], ⟨68, true, (196533/1000000)⟩⟩, ⟨.polynomial 20, [10, 58, 5, 44, 51], ⟨149, true, (152121/1000000)⟩⟩, ⟨.polynomial 126, [8, 0, 6, 40, 53], ⟨189, true, (115853/500000)⟩⟩, ⟨.polynomial 145, [71, 27, 69, 48, 20], ⟨26, true, (6631/62500)⟩⟩, ⟨.polynomial 140, [0, 40, 3, 67, 33], ⟨16, true, (66617/500000)⟩⟩, ⟨.polynomial 23, [1, 60, 71, 49, 25], ⟨68, true, (50077/250000)⟩⟩, ⟨.polynomial 127, [74, 7, 0, 34, 20], ⟨69, true, (121079/1000000)⟩⟩, ⟨.polynomial 25, [70, 8, 69, 43, 36], ⟨169, true, (85299/500000)⟩⟩]
def state67 : List Endpoint := [⟨169, true, (85299/500000)⟩, ⟨69, true, (121079/1000000)⟩, ⟨68, true, (50077/250000)⟩, ⟨16, true, (66617/500000)⟩, ⟨26, true, (6631/62500)⟩, ⟨189, true, (115853/500000)⟩, ⟨149, true, (152121/1000000)⟩, ⟨68, true, (196533/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 112, [77, 33, 48, 73, 16], ⟨27, true, (187809/1000000)⟩⟩, ⟨.polynomial 146, [0, 55, 75, 34, 21], ⟨267, true, (142961/1000000)⟩⟩, ⟨.polynomial 147, [1, 65, 76, 51, 30], ⟨78, true, (206059/1000000)⟩⟩, ⟨.polynomial 128, [26, 67, 0, 43, 23], ⟨578, true, (182377/1000000)⟩⟩, ⟨.polynomial 141, [27, 43, 52, 38, 34], ⟨157, true, (33141/125000)⟩⟩, ⟨.polynomial 129, [28, 68, 79, 1, 40], ⟨567, true, (841/5000)⟩⟩, ⟨.polynomial 113, [3, 45, 25, 70, 26], ⟨789, true, (82007/500000)⟩⟩, ⟨.polynomial 142, [81, 0, 26, 70, 42], ⟨679, true, (168659/1000000)⟩⟩]
def state68 : List Endpoint := [⟨679, true, (168659/1000000)⟩, ⟨789, true, (82007/500000)⟩, ⟨567, true, (841/5000)⟩, ⟨157, true, (33141/125000)⟩, ⟨578, true, (182377/1000000)⟩, ⟨78, true, (206059/1000000)⟩, ⟨267, true, (142961/1000000)⟩, ⟨27, true, (187809/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 114, [81, 71, 57, 74, 36], ⟨478, true, (20167/125000)⟩⟩, ⟨.polynomial 131, [42, 72, 7, 73, 22], ⟨167, true, (30467/200000)⟩⟩, ⟨.polynomial 148, [5, 73, 4, 74, 34], ⟨578, true, (36547/200000)⟩⟩, ⟨.polynomial 132, [21, 74, 53, 75, 52], ⟨378, true, (141423/1000000)⟩⟩, ⟨.polynomial 149, [77, 90, 18, 88, 79, 15, 55], ⟨145, true, (77613/500000)⟩⟩, ⟨.polynomial 133, [49, 12, 83, 36, 63, 87, 43], ⟨256, true, (877/5000)⟩⟩, ⟨.polynomial 115, [85, 11, 58, 13, 28, 88, 34], ⟨268, true, (33151/100000)⟩⟩, ⟨.polynomial 37, [80, 23, 27, 36, 65, 90, 75], ⟨125, true, (257423/500000)⟩⟩]
def state69 : List Endpoint := [⟨125, true, (257423/500000)⟩, ⟨268, true, (33151/100000)⟩, ⟨256, true, (877/5000)⟩, ⟨145, true, (77613/500000)⟩, ⟨378, true, (141423/1000000)⟩, ⟨578, true, (36547/200000)⟩, ⟨167, true, (30467/200000)⟩, ⟨478, true, (20167/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨125, true, (257423/500000)⟩, ⟨268, true, (33151/100000)⟩, ⟨256, true, (877/5000)⟩, ⟨145, true, (77613/500000)⟩, ⟨378, true, (141423/1000000)⟩, ⟨578, true, (36547/200000)⟩, ⟨167, true, (30467/200000)⟩, ⟨478, true, (20167/125000)⟩, ⟨679, true, (168659/1000000)⟩, ⟨789, true, (82007/500000)⟩, ⟨78, true, (206059/1000000)⟩, ⟨27, true, (187809/1000000)⟩, ⟨169, true, (85299/500000)⟩, ⟨69, true, (121079/1000000)⟩, ⟨68, true, (50077/250000)⟩, ⟨16, true, (66617/500000)⟩, ⟨189, true, (115853/500000)⟩, ⟨359, true, (367167/1000000)⟩, ⟨129, true, (87599/250000)⟩, ⟨278, false, (66639/200000)⟩, ⟨128, true, (148981/200000)⟩, ⟨246, true, (327721/1000000)⟩, ⟨124, true, (773859/1000000)⟩, ⟨123, true, (349203/1000000)⟩, ⟨137, false, (338553/1000000)⟩, ⟨279, false, (37359/100000)⟩, ⟨237, true, (33377/200000)⟩, ⟨127, true, (402817/1000000)⟩, ⟨268, false, (201323/500000)⟩, ⟨256, false, (17301/50000)⟩, ⟨179, true, (3963/20000)⟩, ⟨168, true, (166683/500000)⟩, ⟨468, true, (338747/1000000)⟩, ⟨146, false, (457879/1000000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 21, 27, 28, 29, 30, 31, 33, 34, 42, 43, 45, 49, 53, 54, 55, 60, 61, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 117, [3, 48, 43, 21, 45, 49, 29], ⟨149, true, (154797/1000000)⟩⟩, ⟨.polynomial 95, [44, 52, 0, 51, 46, 28, 26], ⟨145, true, (161961/1000000)⟩⟩, ⟨.polynomial 44, [2, 48, 45, 28, 20, 49, 26], ⟨259, true, (283523/1000000)⟩⟩, ⟨.polynomial 47, [52, 10, 34, 54, 23, 47, 31], ⟨147, true, (143157/500000)⟩⟩, ⟨.polynomial 50, [26, 45, 53, 11, 25, 46, 23], ⟨146, true, (352499/1000000)⟩⟩, ⟨.polynomial 50, [27, 46, 54, 12, 26, 47, 38], ⟨278, true, (256511/1000000)⟩⟩, ⟨.polynomial 118, [6, 47, 55, 11, 8, 48, 25], ⟨156, true, (121831/500000)⟩⟩, ⟨.polynomial 150, [18, 62, 58], ⟨24, true, (373809/1000000)⟩⟩]
def state70 : List Endpoint := [⟨24, true, (373809/1000000)⟩, ⟨156, true, (121831/500000)⟩, ⟨278, true, (256511/1000000)⟩, ⟨146, true, (352499/1000000)⟩, ⟨147, true, (143157/500000)⟩, ⟨259, true, (283523/1000000)⟩, ⟨145, true, (161961/1000000)⟩, ⟨149, true, (154797/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 99, [62, 48, 22], ⟨568, false, (291563/500000)⟩⟩, ⟨.polynomial 57, [24, 61, 15], ⟨17, true, (378569/1000000)⟩⟩, ⟨.polynomial 58, [49, 20, 52], ⟨17, false, (452653/1000000)⟩⟩, ⟨.polynomial 101, [63, 24, 19], ⟨79, true, (191369/500000)⟩⟩, ⟨.polynomial 151, [63, 39, 8], ⟨124, true, (782131/1000000)⟩⟩, ⟨.polynomial 103, [62, 14, 44], ⟨128, true, (189469/250000)⟩⟩, ⟨.polynomial 103, [63, 49, 15], ⟨168, false, (202251/500000)⟩⟩, ⟨.polynomial 66, [64, 63, 27], ⟨129, true, (178299/500000)⟩⟩]
def state71 : List Endpoint := [⟨129, true, (178299/500000)⟩, ⟨168, false, (202251/500000)⟩, ⟨128, true, (189469/250000)⟩, ⟨124, true, (782131/1000000)⟩, ⟨79, true, (191369/500000)⟩, ⟨17, false, (452653/1000000)⟩, ⟨17, true, (378569/1000000)⟩, ⟨568, false, (291563/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 137, [11, 48, 1], ⟨148, true, (35843/125000)⟩⟩, ⟨.polynomial 70, [23, 59, 58], ⟨168, true, (67667/200000)⟩⟩, ⟨.polynomial 152, [59, 26, 27], ⟨689, true, (425673/1000000)⟩⟩, ⟨.polynomial 122, [36, 53], ⟨589, true, (333/2500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,1, false⟩, [9, 26, 72, 35, 9], ⟨16, false, (103659/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [10, 27, 73, 36, 74, 31], ⟨68, true, (203237/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [11, 28, 74, 37, 14, 9, 73], ⟨246, true, (5142/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,7, false⟩, [12, 29, 75, 38, 34, 50], ⟨267, true, (29193/200000)⟩⟩]
def state72 : List Endpoint := [⟨267, true, (29193/200000)⟩, ⟨246, true, (5142/15625)⟩, ⟨68, true, (203237/1000000)⟩, ⟨16, false, (103659/500000)⟩, ⟨589, true, (333/2500)⟩, ⟨689, true, (425673/1000000)⟩, ⟨168, true, (67667/200000)⟩, ⟨148, true, (35843/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨267, true, (29193/200000)⟩, ⟨246, true, (5142/15625)⟩, ⟨68, true, (203237/1000000)⟩, ⟨16, false, (103659/500000)⟩, ⟨589, true, (333/2500)⟩, ⟨689, true, (425673/1000000)⟩, ⟨168, true, (67667/200000)⟩, ⟨148, true, (35843/125000)⟩, ⟨129, true, (178299/500000)⟩, ⟨128, true, (189469/250000)⟩, ⟨79, true, (191369/500000)⟩, ⟨17, false, (452653/1000000)⟩, ⟨17, true, (378569/1000000)⟩, ⟨568, false, (291563/500000)⟩, ⟨156, true, (121831/500000)⟩, ⟨278, true, (256511/1000000)⟩, ⟨146, true, (352499/1000000)⟩, ⟨147, true, (143157/500000)⟩, ⟨259, true, (283523/1000000)⟩, ⟨145, true, (161961/1000000)⟩, ⟨268, true, (33151/100000)⟩, ⟨256, true, (877/5000)⟩, ⟨378, true, (141423/1000000)⟩, ⟨167, true, (30467/200000)⟩, ⟨789, true, (82007/500000)⟩, ⟨69, true, (121079/1000000)⟩, ⟨16, true, (66617/500000)⟩, ⟨189, true, (115853/500000)⟩, ⟨123, true, (349203/1000000)⟩, ⟨179, true, (3963/20000)⟩, ⟨389, false, (104300427/160000000)⟩, ⟨128, false, (207252847047/250000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨89, false, (109553807507/125000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 28, 30, 33, 37, 39, 40, 47, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 72, 73, 75, 76, 77, 78, 79] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 7,9, false⟩, [11, 23, 44, 26, 10, 29], ⟨679, true, (42379/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [36, 7, 3, 27, 36], ⟨68, false, (280143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [36, 7, 27, 4, 36], ⟨689, false, (110423/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [36, 19, 45, 4, 34, 10], ⟨168, false, (99693/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [35, 10, 24, 46, 35], ⟨268, false, (397677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [36, 11, 25, 47, 23, 44, 9], ⟨569, true, (35053/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [37, 12, 26, 48, 14, 33], ⟨169, true, (171527/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [37, 31, 47, 29, 35, 16, 15], ⟨127, true, (40911/100000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (40911/100000)⟩, ⟨169, true, (171527/1000000)⟩, ⟨569, true, (35053/200000)⟩, ⟨268, false, (397677/1000000)⟩, ⟨168, false, (99693/250000)⟩, ⟨689, false, (110423/200000)⟩, ⟨68, false, (280143/1000000)⟩, ⟨679, true, (42379/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,1, false⟩, [4, 45, 46, 31, 11, 43], ⟨17, false, (2809/6250)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [5, 46, 47, 32, 54, 11], ⟨78, true, (837/4000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [6, 47, 48, 33, 52, 5], ⟨267, false, (190499/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,6, true⟩, [7, 48, 49, 34, 25, 24], ⟨567, false, (31789/125000)⟩⟩, ⟨.polynomial 4, [48, 58, 14], ⟨568, false, (580197/1000000)⟩⟩, ⟨.polynomial 80, [56, 5, 30], ⟨124, true, (98553/125000)⟩⟩, ⟨.polynomial 80, [47, 57, 6], ⟨147, false, (46647/125000)⟩⟩, ⟨.polynomial 7, [57, 35, 21], ⟨128, true, (152569/200000)⟩⟩]
def state74 : List Endpoint := [⟨128, true, (152569/200000)⟩, ⟨147, false, (46647/125000)⟩, ⟨124, true, (98553/125000)⟩, ⟨568, false, (580197/1000000)⟩, ⟨567, false, (31789/125000)⟩, ⟨267, false, (190499/1000000)⟩, ⟨78, true, (837/4000)⟩, ⟨17, false, (2809/6250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 82, [58, 57, 9], ⟨129, true, (357527/1000000)⟩⟩, ⟨.polynomial 109, [54, 16, 41], ⟨689, true, (42653/100000)⟩⟩, ⟨.polynomial 90, [44, 8, 63, 62, 9], ⟨68, true, (51409/250000)⟩⟩, ⟨.polynomial 20, [5, 58, 2, 38, 51], ⟨149, true, (3951/25000)⟩⟩, ⟨.polynomial 126, [4, 0, 3, 27, 53], ⟨189, true, (254863/1000000)⟩⟩, ⟨.polynomial 93, [63, 0, 4, 27, 52], ⟨169, true, (21813/125000)⟩⟩, ⟨.polynomial 145, [68, 22, 66, 43, 10], ⟨26, true, (1469/12500)⟩⟩, ⟨.polynomial 140, [0, 29, 4, 65, 18], ⟨16, true, (148073/1000000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (148073/1000000)⟩, ⟨26, true, (1469/12500)⟩, ⟨169, true, (21813/125000)⟩, ⟨189, true, (254863/1000000)⟩, ⟨149, true, (3951/25000)⟩, ⟨68, true, (51409/250000)⟩, ⟨689, true, (42653/100000)⟩, ⟨129, true, (357527/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨16, true, (148073/1000000)⟩, ⟨26, true, (1469/12500)⟩, ⟨169, true, (21813/125000)⟩, ⟨689, true, (42653/100000)⟩, ⟨147, false, (46647/125000)⟩, ⟨568, false, (580197/1000000)⟩, ⟨267, false, (190499/1000000)⟩, ⟨127, true, (40911/100000)⟩, ⟨569, true, (35053/200000)⟩, ⟨689, false, (110423/200000)⟩, ⟨68, false, (280143/1000000)⟩, ⟨168, true, (67667/200000)⟩, ⟨17, true, (378569/1000000)⟩, ⟨278, true, (256511/1000000)⟩, ⟨268, true, (33151/100000)⟩, ⟨18, false, (23491/31250)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 6, 9, 11, 13, 16, 18, 21, 22, 30, 36, 39, 44, 59, 61, 62, 67, 68, 70, 71] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 23, [1, 16, 19, 14, 6], ⟨68, true, (54803/250000)⟩⟩, ⟨.polynomial 127, [21, 4, 0, 9, 6], ⟨69, true, (134587/1000000)⟩⟩, ⟨.polynomial 24, [2, 18, 21, 13, 12], ⟨167, true, (80737/500000)⟩⟩, ⟨.polynomial 153, [2, 5, 1, 14, 12], ⟨16, true, (151759/1000000)⟩⟩, ⟨.polynomial 112, [25, 11, 16, 22, 8], ⟨27, true, (196299/1000000)⟩⟩, ⟨.polynomial 147, [0, 21, 24, 18, 11], ⟨78, true, (110529/500000)⟩⟩, ⟨.polynomial 57, [2, 25, 3], ⟨17, true, (406233/1000000)⟩⟩, ⟨.polynomial 58, [22, 1, 24], ⟨17, false, (218827/500000)⟩⟩]
def state76 : List Endpoint := [⟨17, false, (218827/500000)⟩, ⟨17, true, (406233/1000000)⟩, ⟨78, true, (110529/500000)⟩, ⟨27, true, (196299/1000000)⟩, ⟨16, true, (151759/1000000)⟩, ⟨167, true, (80737/500000)⟩, ⟨69, true, (134587/1000000)⟩, ⟨68, true, (54803/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 58, [1, 23, 25], ⟨78, false, (252479/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 7,8, false⟩, [1, 6, 28, 5, 0, 26], ⟨678, false, (45759/500000)⟩⟩]
def state77 : List Endpoint := [⟨678, false, (45759/500000)⟩, ⟨78, false, (252479/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 26) (u := 0) (low := (93/1000)) (high := (45759/500000))
    hstate77 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpppmmpp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppp
