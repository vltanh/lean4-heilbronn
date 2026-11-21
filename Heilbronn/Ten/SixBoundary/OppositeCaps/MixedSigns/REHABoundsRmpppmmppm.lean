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

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10766368729/15625000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (206544004199/250000000000)⟩, ⟨148, false, (18793/25000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨134, false, (437643/500000)⟩, ⟨345, false, (7914639713/15625000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨14, false, (23491/31250)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨34, false, (103479044181/125000000000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (48695274139/500000000000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (157043869337/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (65457265803/200000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (206544004199/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206544004199/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (18793/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((18793/25000))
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
    cap_seed hs (2,1,9) false (275661652869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((275661652869/500000000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (13174367229/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((13174367229/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (30103/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((30103/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (13174367229/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((13174367229/20000000000))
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
    cap_seed hs (0,4,8) false (18793/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((18793/25000))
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
    cap_seed hs (0,3,4) true (103479044181/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((103479044181/125000000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (157043869337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-157043869337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 72, 42], ⟨37, false, (126073/250000)⟩⟩, ⟨.polynomial 1, [78, 74, 35], ⟨45, true, (28339/100000)⟩⟩, ⟨.polynomial 2, [17, 75, 66], ⟨568, false, (345217/500000)⟩⟩, ⟨.polynomial 3, [84, 76, 83, 80, 21], ⟨36, true, (137651/1000000)⟩⟩, ⟨.polynomial 4, [84, 70, 83, 74, 23], ⟨15, true, (27031/250000)⟩⟩, ⟨.polynomial 5, [82, 76, 80, 78, 23], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [92, 47, 86, 65, 18], ⟨38, true, (48627/500000)⟩⟩, ⟨.polynomial 7, [67, 51, 66, 53, 20], ⟨138, true, (54201/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (54201/500000)⟩, ⟨38, true, (48627/500000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨15, true, (27031/250000)⟩, ⟨36, true, (137651/1000000)⟩, ⟨568, false, (345217/500000)⟩, ⟨45, true, (28339/100000)⟩, ⟨37, false, (126073/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 64, 84, 66, 33], ⟨147, true, (65903/500000)⟩⟩, ⟨.polynomial 9, [4, 51, 81, 52, 30], ⟨157, true, (168587/1000000)⟩⟩, ⟨.polynomial 10, [90, 38, 5, 50, 13], ⟨59, true, (54039/500000)⟩⟩, ⟨.polynomial 11, [69, 50, 64, 57, 22], ⟨146, true, (166993/1000000)⟩⟩, ⟨.polynomial 12, [67, 51, 65, 55, 23], ⟨156, true, (28503/250000)⟩⟩, ⟨.polynomial 13, [73, 41, 63, 56, 21], ⟨139, true, (49263/250000)⟩⟩, ⟨.polynomial 14, [72, 42, 64, 49, 22], ⟨149, true, (7477/62500)⟩⟩, ⟨.polynomial 15, [87, 51, 77, 57, 14], ⟨579, true, (12863/125000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (12863/125000)⟩, ⟨149, true, (7477/62500)⟩, ⟨139, true, (49263/250000)⟩, ⟨156, true, (28503/250000)⟩, ⟨146, true, (166993/1000000)⟩, ⟨59, true, (54039/500000)⟩, ⟨157, true, (168587/1000000)⟩, ⟨147, true, (65903/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 49, 87, 60, 32], ⟨358, true, (9789/100000)⟩⟩, ⟨.polynomial 17, [77, 94, 56, 102, 70, 98, 34], ⟨236, true, (4381/40000)⟩⟩, ⟨.polynomial 18, [45, 98, 55, 13, 10, 90, 33], ⟨137, true, (119623/1000000)⟩⟩, ⟨.polynomial 19, [99, 67, 59, 102, 8, 1, 38], ⟨256, true, (30567/250000)⟩⟩, ⟨.polynomial 20, [96, 60, 82, 67, 94, 62, 41], ⟨479, true, (98607/1000000)⟩⟩, ⟨.polynomial 21, [89, 4, 48, 101, 88, 63, 24], ⟨78, true, (13443/100000)⟩⟩, ⟨.polynomial 22, [20, 61, 95, 68, 99, 65, 42], ⟨456, true, (17869/100000)⟩⟩, ⟨.polynomial 23, [100, 9, 86, 69, 97, 62, 43], ⟨469, true, (68111/500000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (68111/500000)⟩, ⟨456, true, (17869/100000)⟩, ⟨78, true, (13443/100000)⟩, ⟨479, true, (98607/1000000)⟩, ⟨256, true, (30567/250000)⟩, ⟨137, true, (119623/1000000)⟩, ⟨236, true, (4381/40000)⟩, ⟨358, true, (9789/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 5, 89, 67, 96, 63, 44], ⟨567, true, (125947/1000000)⟩⟩, ⟨.polynomial 25, [8, 94, 96, 64, 18, 12, 46], ⟨168, true, (19339/200000)⟩⟩, ⟨.polynomial 26, [106, 53, 9, 94, 19, 16, 41], ⟨137, true, (12351/100000)⟩⟩, ⟨.polynomial 27, [112, 54, 83, 94, 103, 78, 28], ⟨27, true, (2071/20000)⟩⟩, ⟨.polynomial 28, [108, 54, 70, 22, 100, 66, 25], ⟨37, true, (5949/40000)⟩⟩, ⟨.polynomial 29, [112, 102, 9], ⟨25, true, (77067/250000)⟩⟩, ⟨.polynomial 30, [1, 106, 75], ⟨34, true, (13389/40000)⟩⟩, ⟨.polynomial 31, [27, 100, 70], ⟨13, true, (323651/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (323651/1000000)⟩, ⟨34, true, (13389/40000)⟩, ⟨25, true, (77067/250000)⟩, ⟨37, true, (5949/40000)⟩, ⟨27, true, (2071/20000)⟩, ⟨137, true, (12351/100000)⟩, ⟨168, true, (19339/200000)⟩, ⟨567, true, (125947/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [109, 105, 9], ⟨45, true, (36469/100000)⟩⟩, ⟨.polynomial 33, [110, 102, 21], ⟨14, true, (352993/1000000)⟩⟩, ⟨.polynomial 34, [111, 97, 10], ⟨49, true, (161111/500000)⟩⟩, ⟨.polynomial 35, [111, 13, 64], ⟨48, true, (32043/100000)⟩⟩, ⟨.polynomial 36, [109, 101, 11], ⟨57, true, (311947/1000000)⟩⟩, ⟨.polynomial 37, [19, 90, 76], ⟨123, true, (11821/40000)⟩⟩, ⟨.polynomial 38, [47, 94, 29], ⟨127, false, (8131/12500)⟩⟩, ⟨.polynomial 39, [84, 75, 18], ⟨349, true, (284607/1000000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (284607/1000000)⟩, ⟨127, false, (8131/12500)⟩, ⟨123, true, (11821/40000)⟩, ⟨57, true, (311947/1000000)⟩, ⟨48, true, (32043/100000)⟩, ⟨49, true, (161111/500000)⟩, ⟨14, true, (352993/1000000)⟩, ⟨45, true, (36469/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨349, true, (284607/1000000)⟩, ⟨127, false, (8131/12500)⟩, ⟨123, true, (11821/40000)⟩, ⟨57, true, (311947/1000000)⟩, ⟨48, true, (32043/100000)⟩, ⟨49, true, (161111/500000)⟩, ⟨14, true, (352993/1000000)⟩, ⟨45, true, (36469/100000)⟩, ⟨13, true, (323651/1000000)⟩, ⟨34, true, (13389/40000)⟩, ⟨25, true, (77067/250000)⟩, ⟨37, true, (5949/40000)⟩, ⟨27, true, (2071/20000)⟩, ⟨137, true, (12351/100000)⟩, ⟨168, true, (19339/200000)⟩, ⟨456, true, (17869/100000)⟩, ⟨78, true, (13443/100000)⟩, ⟨479, true, (98607/1000000)⟩, ⟨256, true, (30567/250000)⟩, ⟨358, true, (9789/100000)⟩, ⟨579, true, (12863/125000)⟩, ⟨149, true, (7477/62500)⟩, ⟨139, true, (49263/250000)⟩, ⟨146, true, (166993/1000000)⟩, ⟨59, true, (54039/500000)⟩, ⟨138, true, (54201/500000)⟩, ⟨38, true, (48627/500000)⟩, ⟨36, true, (137651/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨134, false, (437643/500000)⟩, ⟨345, false, (7914639713/15625000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨18, false, (23491/31250)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨34, false, (103479044181/125000000000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 32, 33, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 75, 76, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 105, 106, 109, 111, 113, 116, 117, 120, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [61, 59, 20], ⟨359, true, (36113/125000)⟩⟩, ⟨.polynomial 41, [7, 45], ⟨15, true, (114903/1000000)⟩⟩, ⟨.polynomial 42, [4, 3], ⟨237, true, (107613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [54, 76, 88, 15, 29, 79, 66], ⟨378, true, (11697/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [55, 77, 89, 16, 10, 79], ⟨147, true, (141829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 23, 89, 94, 86, 74, 58], ⟨169, true, (14763/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 73, 85, 95, 93, 83, 5], ⟨356, true, (70647/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 74, 86, 96, 18, 4, 66], ⟨367, true, (13161/125000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (13161/125000)⟩, ⟨356, true, (70647/200000)⟩, ⟨169, true, (14763/125000)⟩, ⟨147, true, (141829/1000000)⟩, ⟨378, true, (11697/125000)⟩, ⟨237, true, (107613/1000000)⟩, ⟨15, true, (114903/1000000)⟩, ⟨359, true, (36113/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 75, 87, 97, 11, 80, 28], ⟨567, true, (132983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [56, 70, 12, 20, 17, 39], ⟨137, false, (436997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [57, 71, 13, 21, 8, 72], ⟨157, true, (9393/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [58, 72, 14, 22, 94, 30], ⟨578, true, (217/2000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 73, 15, 23, 93, 34, 65], ⟨179, true, (3251/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [59, 73, 95, 40, 18, 13, 34], ⟨469, true, (6861/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 74, 96, 41, 30, 10, 66], ⟨678, true, (9893/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 75, 97, 42, 93, 74, 2], ⟨679, true, (127/1000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (127/1000)⟩, ⟨678, true, (9893/100000)⟩, ⟨469, true, (6861/40000)⟩, ⟨179, true, (3251/25000)⟩, ⟨578, true, (217/2000)⟩, ⟨157, true, (9393/50000)⟩, ⟨137, false, (436997/1000000)⟩, ⟨567, true, (132983/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 31, 100, 102, 25, 103], ⟨36, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 32, 101, 103, 21, 100], ⟨68, true, (136727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [62, 33, 102, 104, 69, 55], ⟨246, false, (298051/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [63, 34, 103, 105, 67, 52], ⟨346, false, (13459/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [64, 35, 104, 106, 67, 86], ⟨356, false, (623401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [65, 36, 105, 107, 63, 78], ⟨568, false, (627643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 36, 4, 104, 113, 24, 98], ⟨236, true, (32459/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 46, 94, 97, 99, 86, 48], ⟨368, true, (97909/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (97909/1000000)⟩, ⟨236, true, (32459/250000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (13459/20000)⟩, ⟨246, false, (298051/500000)⟩, ⟨68, true, (136727/1000000)⟩, ⟨36, true, (69327/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 19, 94, 97, 100, 87, 49], ⟨378, true, (23659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [6, 80, 93, 98, 94, 46, 19], ⟨179, true, (35861/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 21, 39, 90, 25, 82, 79], ⟨579, true, (124743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 44, 86, 91, 29, 102, 96], ⟨127, true, (164177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 45, 87, 92, 5, 102, 95], ⟨267, true, (118681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 46, 88, 93, 89, 52, 23], ⟨167, true, (104307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 21, 22, 91, 93, 87, 84], ⟨478, true, (120747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [60, 4, 90, 92, 122, 41, 119], ⟨27, true, (35761/250000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (35761/250000)⟩, ⟨478, true, (120747/1000000)⟩, ⟨167, true, (104307/1000000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨127, true, (164177/500000)⟩, ⟨579, true, (124743/1000000)⟩, ⟨179, true, (35861/250000)⟩, ⟨378, true, (23659/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (35761/250000)⟩, ⟨478, true, (120747/1000000)⟩, ⟨167, true, (104307/1000000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨127, true, (164177/500000)⟩, ⟨579, true, (124743/1000000)⟩, ⟨179, true, (35861/250000)⟩, ⟨378, true, (23659/250000)⟩, ⟨368, true, (97909/1000000)⟩, ⟨236, true, (32459/250000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (13459/20000)⟩, ⟨36, true, (69327/500000)⟩, ⟨679, true, (127/1000)⟩, ⟨678, true, (9893/100000)⟩, ⟨469, true, (6861/40000)⟩, ⟨578, true, (217/2000)⟩, ⟨157, true, (9393/50000)⟩, ⟨137, false, (436997/1000000)⟩, ⟨567, true, (132983/1000000)⟩, ⟨356, true, (70647/200000)⟩, ⟨169, true, (14763/125000)⟩, ⟨123, true, (11821/40000)⟩, ⟨45, true, (36469/100000)⟩, ⟨78, true, (13443/100000)⟩, ⟨358, true, (9789/100000)⟩, ⟨59, true, (54039/500000)⟩, ⟨38, true, (48627/500000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 34, 39, 48, 51, 56, 58, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [29, 49, 17, 18, 69, 23, 68], ⟨237, true, (70267/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 50, 18, 19, 22, 57, 9], ⟨367, true, (12341/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [12, 17, 19, 22, 79, 15, 30], ⟨37, true, (19847/100000)⟩⟩, ⟨.polynomial 43, [70, 36], ⟨249, true, (39751/100000)⟩⟩, ⟨.polynomial 44, [75, 2], ⟨35, true, (36163/50000)⟩⟩, ⟨.polynomial 45, [76, 20], ⟨58, true, (34939/50000)⟩⟩, ⟨.polynomial 46, [57, 8], ⟨124, true, (704157/1000000)⟩⟩, ⟨.polynomial 47, [4, 82, 67], ⟨34, true, (38447/100000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (38447/100000)⟩, ⟨124, true, (704157/1000000)⟩, ⟨58, true, (34939/50000)⟩, ⟨35, true, (36163/50000)⟩, ⟨249, true, (39751/100000)⟩, ⟨37, true, (19847/100000)⟩, ⟨367, true, (12341/100000)⟩, ⟨237, true, (70267/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [53, 5, 65], ⟨57, false, (292411/500000)⟩⟩, ⟨.polynomial 48, [22, 82, 65], ⟨13, true, (162327/500000)⟩⟩, ⟨.polynomial 49, [85, 35, 11], ⟨48, true, (348177/1000000)⟩⟩, ⟨.polynomial 50, [87, 81, 27], ⟨49, true, (14301/40000)⟩⟩, ⟨.polynomial 51, [86, 83, 32], ⟨57, true, (318983/1000000)⟩⟩, ⟨.polynomial 52, [86, 84, 15], ⟨17, true, (290307/1000000)⟩⟩, ⟨.polynomial 53, [85, 84, 28], ⟨79, true, (313/1000)⟩⟩, ⟨.polynomial 54, [14, 80, 72], ⟨235, true, (163267/500000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (163267/500000)⟩, ⟨79, true, (313/1000)⟩, ⟨17, true, (290307/1000000)⟩, ⟨57, true, (318983/1000000)⟩, ⟨49, true, (14301/40000)⟩, ⟨48, true, (348177/1000000)⟩, ⟨13, true, (162327/500000)⟩, ⟨57, false, (292411/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [25, 80, 72], ⟨123, true, (78959/250000)⟩⟩, ⟨.polynomial 56, [83, 20, 68], ⟨246, true, (304681/1000000)⟩⟩, ⟨.polynomial 57, [82, 81, 40], ⟨129, true, (38013/125000)⟩⟩, ⟨.polynomial 58, [76, 74, 24], ⟨359, true, (310743/1000000)⟩⟩, ⟨.polynomial 59, [71, 21, 35], ⟨468, true, (312677/1000000)⟩⟩, ⟨.polynomial 3, [13, 95, 16, 97, 63], ⟨36, true, (74651/500000)⟩⟩, ⟨.polynomial 4, [17, 94, 12, 49, 65], ⟨15, true, (61149/500000)⟩⟩, ⟨.polynomial 5, [99, 17, 12, 97, 65], ⟨68, true, (141111/1000000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (141111/1000000)⟩, ⟨15, true, (61149/500000)⟩, ⟨36, true, (74651/500000)⟩, ⟨468, true, (312677/1000000)⟩, ⟨359, true, (310743/1000000)⟩, ⟨129, true, (38013/125000)⟩, ⟨246, true, (304681/1000000)⟩, ⟨123, true, (78959/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [105, 50, 19, 92, 62], ⟨38, true, (50737/500000)⟩⟩, ⟨.polynomial 7, [8, 84, 93, 86, 64], ⟨138, true, (113603/1000000)⟩⟩, ⟨.polynomial 10, [21, 76, 3, 6, 57], ⟨59, true, (120127/1000000)⟩⟩, ⟨.polynomial 60, [14, 7, 0, 84, 72], ⟨579, true, (125863/1000000)⟩⟩, ⟨.polynomial 11, [21, 84, 92, 89, 65], ⟨146, true, (168427/1000000)⟩⟩, ⟨.polynomial 14, [22, 79, 10, 83, 63], ⟨149, true, (6227/50000)⟩⟩, ⟨.polynomial 16, [5, 83, 24, 89, 71], ⟨358, true, (24751/250000)⟩⟩, ⟨.polynomial 18, [80, 26, 38, 8, 5, 18, 71], ⟨137, true, (65649/500000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (65649/500000)⟩, ⟨358, true, (24751/250000)⟩, ⟨149, true, (6227/50000)⟩, ⟨146, true, (168427/1000000)⟩, ⟨579, true, (125863/1000000)⟩, ⟨59, true, (120127/1000000)⟩, ⟨138, true, (113603/1000000)⟩, ⟨38, true, (50737/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [27, 13, 12, 112, 5, 15, 75], ⟨125, true, (85669/250000)⟩⟩, ⟨.polynomial 19, [28, 96, 13, 112, 6, 42, 76], ⟨256, true, (133539/1000000)⟩⟩, ⟨.polynomial 20, [109, 14, 19, 96, 22, 91, 79], ⟨479, true, (115109/1000000)⟩⟩, ⟨.polynomial 62, [106, 4, 50, 30, 11, 92, 46], ⟨78, true, (150597/1000000)⟩⟩, ⟨.polynomial 22, [60, 92, 110, 97, 112, 94, 80], ⟨456, true, (23771/125000)⟩⟩, ⟨.polynomial 24, [111, 5, 108, 95, 24, 93, 81], ⟨567, true, (3331/25000)⟩⟩, ⟨.polynomial 63, [62, 45, 91, 35, 27, 95, 78], ⟨347, true, (12173/125000)⟩⟩, ⟨.polynomial 64, [6, 94, 89, 38, 20, 96, 58], ⟨259, true, (167553/1000000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (167553/1000000)⟩, ⟨347, true, (12173/125000)⟩, ⟨567, true, (3331/25000)⟩, ⟨456, true, (23771/125000)⟩, ⟨78, true, (150597/1000000)⟩, ⟨479, true, (115109/1000000)⟩, ⟨256, true, (133539/1000000)⟩, ⟨125, true, (85669/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨259, true, (167553/1000000)⟩, ⟨347, true, (12173/125000)⟩, ⟨567, true, (3331/25000)⟩, ⟨456, true, (23771/125000)⟩, ⟨78, true, (150597/1000000)⟩, ⟨479, true, (115109/1000000)⟩, ⟨256, true, (133539/1000000)⟩, ⟨358, true, (24751/250000)⟩, ⟨149, true, (6227/50000)⟩, ⟨146, true, (168427/1000000)⟩, ⟨579, true, (125863/1000000)⟩, ⟨59, true, (120127/1000000)⟩, ⟨138, true, (113603/1000000)⟩, ⟨38, true, (50737/500000)⟩, ⟨36, true, (74651/500000)⟩, ⟨468, true, (312677/1000000)⟩, ⟨359, true, (310743/1000000)⟩, ⟨129, true, (38013/125000)⟩, ⟨246, true, (304681/1000000)⟩, ⟨123, true, (78959/250000)⟩, ⟨235, true, (163267/500000)⟩, ⟨79, true, (313/1000)⟩, ⟨17, true, (290307/1000000)⟩, ⟨57, false, (292411/500000)⟩, ⟨124, true, (704157/1000000)⟩, ⟨58, true, (34939/50000)⟩, ⟨35, true, (36163/50000)⟩, ⟨249, true, (39751/100000)⟩, ⟨37, true, (19847/100000)⟩, ⟨367, true, (12341/100000)⟩, ⟨237, true, (70267/500000)⟩, ⟨27, true, (35761/250000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨127, true, (164177/500000)⟩, ⟨179, true, (35861/250000)⟩, ⟨378, true, (23659/250000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (13459/20000)⟩, ⟨169, true, (14763/125000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 50, 51, 52, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [26, 39, 16, 81, 11, 67, 54], ⟨156, true, (149947/1000000)⟩⟩, ⟨.polynomial 29, [87, 83, 7], ⟨25, true, (319539/1000000)⟩⟩, ⟨.polynomial 30, [30, 85, 3], ⟨34, true, (194427/500000)⟩⟩, ⟨.polynomial 31, [17, 84, 70], ⟨13, true, (167651/500000)⟩⟩, ⟨.polynomial 32, [88, 86, 7], ⟨45, true, (47021/125000)⟩⟩, ⟨.polynomial 33, [89, 86, 14], ⟨14, true, (354427/1000000)⟩⟩, ⟨.polynomial 36, [88, 85, 8], ⟨57, true, (7981/25000)⟩⟩, ⟨.polynomial 66, [13, 81, 6], ⟨125, true, (188243/500000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (188243/500000)⟩, ⟨57, true, (7981/25000)⟩, ⟨14, true, (354427/1000000)⟩, ⟨45, true, (47021/125000)⟩, ⟨13, true, (167651/500000)⟩, ⟨34, true, (194427/500000)⟩, ⟨25, true, (319539/1000000)⟩, ⟨156, true, (149947/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [9, 74, 13], ⟨349, true, (305493/1000000)⟩⟩, ⟨.polynomial 40, [77, 75, 19], ⟨359, true, (311863/1000000)⟩⟩, ⟨.polynomial 67, [32, 33], ⟨15, true, (62173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [70, 87, 94, 42, 5, 35], ⟨147, true, (717/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 18, 94, 98, 92, 29, 73], ⟨169, true, (30373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 86, 91, 99, 39, 33, 3], ⟨356, true, (193151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [71, 87, 92, 100, 7, 89, 24], ⟨567, true, (34567/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [71, 83, 8, 43, 11, 57], ⟨137, false, (428467/1000000)⟩⟩]
def state15 : List Endpoint := [⟨137, false, (428467/1000000)⟩, ⟨567, true, (34567/250000)⟩, ⟨356, true, (193151/500000)⟩, ⟨169, true, (30373/250000)⟩, ⟨147, true, (717/5000)⟩, ⟨15, true, (62173/500000)⟩, ⟨359, true, (311863/1000000)⟩, ⟨349, true, (305493/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 84, 9, 44, 5, 85], ⟨157, true, (192969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [73, 85, 10, 45, 42, 24], ⟨578, true, (27557/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 85, 99, 32, 22, 53, 78], ⟨678, true, (50681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 86, 100, 33, 40, 85, 53], ⟨679, true, (135493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [73, 23, 102, 104, 17, 46], ⟨36, true, (149893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [74, 24, 103, 105, 80, 68], ⟨246, false, (149011/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [45, 7, 101, 104, 110, 42, 52], ⟨236, true, (4303/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 90, 97, 0, 50, 14, 31], ⟨469, true, (94313/500000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (94313/500000)⟩, ⟨236, true, (4303/31250)⟩, ⟨246, false, (149011/250000)⟩, ⟨36, true, (149893/1000000)⟩, ⟨679, true, (135493/1000000)⟩, ⟨678, true, (50681/500000)⟩, ⟨578, true, (27557/250000)⟩, ⟨157, true, (192969/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [72, 91, 98, 1, 24, 14, 85], ⟨569, true, (5377/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 34, 99, 43, 102, 95, 37], ⟨368, true, (100171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 14, 59, 102, 103, 96, 38], ⟨378, true, (95189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [5, 89, 59, 103, 44, 35, 14], ⟨179, true, (150591/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [66, 90, 57, 29, 18, 91, 3], ⟨579, true, (129241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 34, 95, 30, 48, 53, 46], ⟨127, true, (35141/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [73, 35, 96, 31, 7, 48, 103], ⟨267, true, (123467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 36, 97, 32, 98, 40, 18], ⟨167, true, (105011/1000000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (105011/1000000)⟩, ⟨267, true, (123467/1000000)⟩, ⟨127, true, (35141/100000)⟩, ⟨579, true, (129241/1000000)⟩, ⟨179, true, (150591/1000000)⟩, ⟨378, true, (95189/1000000)⟩, ⟨368, true, (100171/1000000)⟩, ⟨569, true, (5377/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (105011/1000000)⟩, ⟨267, true, (123467/1000000)⟩, ⟨127, true, (35141/100000)⟩, ⟨579, true, (129241/1000000)⟩, ⟨179, true, (150591/1000000)⟩, ⟨378, true, (95189/1000000)⟩, ⟨368, true, (100171/1000000)⟩, ⟨469, true, (94313/500000)⟩, ⟨236, true, (4303/31250)⟩, ⟨36, true, (149893/1000000)⟩, ⟨679, true, (135493/1000000)⟩, ⟨678, true, (50681/500000)⟩, ⟨578, true, (27557/250000)⟩, ⟨157, true, (192969/1000000)⟩, ⟨137, false, (428467/1000000)⟩, ⟨567, true, (34567/250000)⟩, ⟨356, true, (193151/500000)⟩, ⟨169, true, (30373/250000)⟩, ⟨125, true, (188243/500000)⟩, ⟨45, true, (47021/125000)⟩, ⟨25, true, (319539/1000000)⟩, ⟨78, true, (150597/1000000)⟩, ⟨358, true, (24751/250000)⟩, ⟨59, true, (120127/1000000)⟩, ⟨38, true, (50737/500000)⟩, ⟨468, true, (312677/1000000)⟩, ⟨123, true, (78959/250000)⟩, ⟨235, true, (163267/500000)⟩, ⟨124, true, (704157/1000000)⟩, ⟨35, true, (36163/50000)⟩, ⟨367, true, (12341/100000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (13459/20000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 30, 36, 39, 43, 45, 47, 51, 52, 56, 58, 61, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 15, 30, 62, 64, 58, 25], ⟨478, true, (125771/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [36, 4, 61, 63, 83, 21, 80], ⟨27, true, (2889/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [36, 56, 14, 15, 29, 28, 73], ⟨237, true, (74509/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 57, 15, 16, 19, 64, 9], ⟨367, true, (12769/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 15, 16, 19, 33, 13, 28], ⟨37, true, (210393/1000000)⟩⟩, ⟨.polynomial 43, [33, 43], ⟨249, true, (6302/15625)⟩⟩, ⟨.polynomial 44, [79, 2], ⟨35, true, (36377/50000)⟩⟩, ⟨.polynomial 45, [80, 18], ⟨58, true, (175303/250000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (175303/250000)⟩, ⟨35, true, (36377/50000)⟩, ⟨249, true, (6302/15625)⟩, ⟨37, true, (210393/1000000)⟩, ⟨367, true, (12769/100000)⟩, ⟨237, true, (74509/500000)⟩, ⟨27, true, (2889/20000)⟩, ⟨478, true, (125771/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [64, 8], ⟨124, true, (704861/1000000)⟩⟩, ⟨.polynomial 0, [59, 4, 71], ⟨57, false, (572899/1000000)⟩⟩, ⟨.polynomial 48, [19, 85, 71], ⟨13, true, (335893/1000000)⟩⟩, ⟨.polynomial 49, [88, 32, 10], ⟨48, true, (46171/125000)⟩⟩, ⟨.polynomial 50, [90, 84, 19], ⟨49, true, (187313/500000)⟩⟩, ⟨.polynomial 51, [89, 86, 28], ⟨57, true, (81067/250000)⟩⟩, ⟨.polynomial 53, [87, 86, 24], ⟨79, true, (321493/1000000)⟩⟩, ⟨.polynomial 54, [12, 84, 77], ⟨235, true, (167509/500000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (167509/500000)⟩, ⟨79, true, (321493/1000000)⟩, ⟨57, true, (81067/250000)⟩, ⟨49, true, (187313/500000)⟩, ⟨48, true, (46171/125000)⟩, ⟨13, true, (335893/1000000)⟩, ⟨57, false, (572899/1000000)⟩, ⟨124, true, (704861/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [24, 84, 77], ⟨123, true, (20231/62500)⟩⟩, ⟨.polynomial 56, [87, 18, 73], ⟨246, true, (309467/1000000)⟩⟩, ⟨.polynomial 57, [86, 85, 35], ⟨129, true, (76873/250000)⟩⟩, ⟨.polynomial 58, [81, 79, 22], ⟨359, true, (315241/1000000)⟩⟩, ⟨.polynomial 59, [76, 19, 31], ⟨468, true, (320133/1000000)⟩⟩, ⟨.polynomial 4, [14, 95, 10, 44, 69], ⟨15, true, (129061/1000000)⟩⟩, ⟨.polynomial 68, [15, 95, 17, 98, 12], ⟨36, true, (2379/15625)⟩⟩, ⟨.polynomial 5, [101, 15, 11, 99, 70], ⟨68, true, (28859/200000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (28859/200000)⟩, ⟨36, true, (2379/15625)⟩, ⟨15, true, (129061/1000000)⟩, ⟨468, true, (320133/1000000)⟩, ⟨359, true, (315241/1000000)⟩, ⟨129, true, (76873/250000)⟩, ⟨246, true, (309467/1000000)⟩, ⟨123, true, (20231/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [106, 46, 17, 95, 67], ⟨38, true, (5107/50000)⟩⟩, ⟨.polynomial 7, [8, 89, 96, 90, 69], ⟨138, true, (14339/125000)⟩⟩, ⟨.polynomial 9, [4, 88, 12, 89, 76], ⟨157, true, (1963/10000)⟩⟩, ⟨.polynomial 10, [20, 82, 5, 7, 63], ⟨59, true, (61821/500000)⟩⟩, ⟨.polynomial 60, [14, 8, 0, 90, 78], ⟨579, true, (5191/40000)⟩⟩, ⟨.polynomial 11, [20, 90, 97, 94, 71], ⟨146, true, (84263/500000)⟩⟩, ⟨.polynomial 14, [21, 85, 11, 89, 69], ⟨149, true, (15641/125000)⟩⟩, ⟨.polynomial 16, [6, 89, 23, 95, 77], ⟨358, true, (99387/1000000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (99387/1000000)⟩, ⟨149, true, (15641/125000)⟩, ⟨146, true, (84263/500000)⟩, ⟨579, true, (5191/40000)⟩, ⟨59, true, (61821/500000)⟩, ⟨157, true, (1963/10000)⟩, ⟨138, true, (14339/125000)⟩, ⟨38, true, (5107/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [25, 99, 12, 112, 4, 40, 80], ⟨256, true, (136221/1000000)⟩⟩, ⟨.polynomial 20, [110, 13, 18, 99, 20, 95, 83], ⟨479, true, (593/5000)⟩⟩, ⟨.polynomial 62, [107, 2, 45, 27, 10, 96, 66], ⟨78, true, (154647/1000000)⟩⟩, ⟨.polynomial 22, [54, 96, 111, 100, 113, 98, 84], ⟨456, true, (191789/1000000)⟩⟩, ⟨.polynomial 63, [55, 41, 94, 31, 24, 98, 81], ⟨347, true, (51187/500000)⟩⟩, ⟨.polynomial 64, [55, 97, 92, 34, 18, 99, 51], ⟨259, true, (45201/250000)⟩⟩, ⟨.polynomial 29, [118, 114, 5], ⟨25, true, (322221/1000000)⟩⟩, ⟨.polynomial 30, [34, 116, 2], ⟨34, true, (405767/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (405767/1000000)⟩, ⟨25, true, (322221/1000000)⟩, ⟨259, true, (45201/250000)⟩, ⟨347, true, (51187/500000)⟩, ⟨456, true, (191789/1000000)⟩, ⟨78, true, (154647/1000000)⟩, ⟨479, true, (593/5000)⟩, ⟨256, true, (136221/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨34, true, (405767/1000000)⟩, ⟨25, true, (322221/1000000)⟩, ⟨259, true, (45201/250000)⟩, ⟨347, true, (51187/500000)⟩, ⟨456, true, (191789/1000000)⟩, ⟨78, true, (154647/1000000)⟩, ⟨479, true, (593/5000)⟩, ⟨256, true, (136221/1000000)⟩, ⟨358, true, (99387/1000000)⟩, ⟨149, true, (15641/125000)⟩, ⟨146, true, (84263/500000)⟩, ⟨579, true, (5191/40000)⟩, ⟨59, true, (61821/500000)⟩, ⟨157, true, (1963/10000)⟩, ⟨138, true, (14339/125000)⟩, ⟨38, true, (5107/50000)⟩, ⟨36, true, (2379/15625)⟩, ⟨468, true, (320133/1000000)⟩, ⟨129, true, (76873/250000)⟩, ⟨246, true, (309467/1000000)⟩, ⟨123, true, (20231/62500)⟩, ⟨235, true, (167509/500000)⟩, ⟨79, true, (321493/1000000)⟩, ⟨57, true, (81067/250000)⟩, ⟨57, false, (572899/1000000)⟩, ⟨124, true, (704861/1000000)⟩, ⟨58, true, (175303/250000)⟩, ⟨35, true, (36377/50000)⟩, ⟨249, true, (6302/15625)⟩, ⟨37, true, (210393/1000000)⟩, ⟨367, true, (12769/100000)⟩, ⟨237, true, (74509/500000)⟩, ⟨27, true, (2889/20000)⟩, ⟨267, true, (123467/1000000)⟩, ⟨127, true, (35141/100000)⟩, ⟨179, true, (150591/1000000)⟩, ⟨378, true, (95189/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (13459/20000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [56, 23, 68], ⟨37, false, (28689/62500)⟩⟩, ⟨.polynomial 32, [85, 83, 5], ⟨45, true, (377789/1000000)⟩⟩, ⟨.polynomial 33, [86, 83, 12], ⟨14, true, (177263/500000)⟩⟩, ⟨.polynomial 39, [6, 69, 9], ⟨349, true, (156987/500000)⟩⟩, ⟨.polynomial 40, [72, 70, 15], ⟨359, true, (12631/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 81, 88, 37, 2, 30], ⟨147, true, (35877/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 13, 88, 92, 86, 24, 67], ⟨169, true, (121949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 80, 85, 93, 34, 28, 2], ⟨356, true, (391077/1000000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (391077/1000000)⟩, ⟨169, true, (121949/1000000)⟩, ⟨147, true, (35877/250000)⟩, ⟨359, true, (12631/40000)⟩, ⟨349, true, (156987/500000)⟩, ⟨14, true, (177263/500000)⟩, ⟨45, true, (377789/1000000)⟩, ⟨37, false, (28689/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 81, 86, 94, 31, 83, 19], ⟨567, true, (13983/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [65, 77, 32, 38, 35, 17], ⟨578, true, (27799/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 77, 91, 26, 15, 46, 70], ⟨678, true, (25503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 78, 92, 27, 33, 77, 46], ⟨679, true, (13857/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [65, 16, 94, 96, 12, 39], ⟨36, true, (611/4000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [66, 17, 95, 97, 72, 60], ⟨246, false, (149009/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 5, 93, 96, 102, 35, 45], ⟨236, true, (7069/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 82, 89, 0, 43, 11, 24], ⟨469, true, (191067/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (191067/1000000)⟩, ⟨236, true, (7069/50000)⟩, ⟨246, false, (149009/250000)⟩, ⟨36, true, (611/4000)⟩, ⟨679, true, (13857/100000)⟩, ⟨678, true, (25503/250000)⟩, ⟨578, true, (27799/250000)⟩, ⟨567, true, (13983/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 90, 1, 18, 11, 77], ⟨569, true, (8553/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 27, 91, 36, 94, 87, 31], ⟨368, true, (25169/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 12, 52, 94, 95, 88, 32], ⟨378, true, (47653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [5, 81, 52, 95, 37, 28, 12], ⟨179, true, (151557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [59, 82, 50, 23, 15, 83, 3], ⟨579, true, (130457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 27, 87, 24, 41, 46, 39], ⟨127, true, (355193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 28, 88, 25, 7, 41, 95], ⟨267, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 29, 89, 26, 90, 33, 16], ⟨167, true, (52627/500000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (52627/500000)⟩, ⟨267, true, (124741/1000000)⟩, ⟨127, true, (355193/1000000)⟩, ⟨579, true, (130457/1000000)⟩, ⟨179, true, (151557/1000000)⟩, ⟨378, true, (47653/500000)⟩, ⟨368, true, (25169/250000)⟩, ⟨569, true, (8553/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (52627/500000)⟩, ⟨267, true, (124741/1000000)⟩, ⟨127, true, (355193/1000000)⟩, ⟨579, true, (130457/1000000)⟩, ⟨179, true, (151557/1000000)⟩, ⟨378, true, (47653/500000)⟩, ⟨368, true, (25169/250000)⟩, ⟨469, true, (191067/1000000)⟩, ⟨236, true, (7069/50000)⟩, ⟨36, true, (611/4000)⟩, ⟨679, true, (13857/100000)⟩, ⟨678, true, (25503/250000)⟩, ⟨578, true, (27799/250000)⟩, ⟨567, true, (13983/100000)⟩, ⟨356, true, (391077/1000000)⟩, ⟨169, true, (121949/1000000)⟩, ⟨45, true, (377789/1000000)⟩, ⟨37, false, (28689/62500)⟩, ⟨25, true, (322221/1000000)⟩, ⟨78, true, (154647/1000000)⟩, ⟨358, true, (99387/1000000)⟩, ⟨59, true, (61821/500000)⟩, ⟨157, true, (1963/10000)⟩, ⟨38, true, (5107/50000)⟩, ⟨468, true, (320133/1000000)⟩, ⟨123, true, (20231/62500)⟩, ⟨235, true, (167509/500000)⟩, ⟨124, true, (704861/1000000)⟩, ⟨35, true, (36377/50000)⟩, ⟨367, true, (12769/100000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨359, false, (186423/250000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25, 29, 32, 36, 37, 39, 41, 44, 45, 49, 51, 54, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [31, 13, 29, 59, 61, 55, 24], ⟨478, true, (31721/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [34, 4, 58, 60, 80, 19, 77], ⟨27, true, (9049/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [34, 54, 14, 24, 28, 27, 70], ⟨237, true, (37823/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 55, 15, 25, 17, 61, 9], ⟨367, true, (128377/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 15, 16, 17, 32, 13, 27], ⟨37, true, (212753/1000000)⟩⟩, ⟨.polynomial 43, [32, 41], ⟨249, true, (403731/1000000)⟩⟩, ⟨.polynomial 44, [76, 2], ⟨35, true, (728227/1000000)⟩⟩, ⟨.polynomial 45, [77, 18], ⟨58, true, (350931/500000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (350931/500000)⟩, ⟨35, true, (728227/1000000)⟩, ⟨249, true, (403731/1000000)⟩, ⟨37, true, (212753/1000000)⟩, ⟨367, true, (128377/1000000)⟩, ⟨237, true, (37823/250000)⟩, ⟨27, true, (9049/62500)⟩, ⟨478, true, (31721/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [62, 8], ⟨124, true, (44069/62500)⟩⟩, ⟨.polynomial 0, [57, 4, 68], ⟨57, false, (570539/1000000)⟩⟩, ⟨.polynomial 48, [19, 82, 68], ⟨13, true, (271/800)⟩⟩, ⟨.polynomial 49, [85, 30, 10], ⟨48, true, (374531/1000000)⟩⟩, ⟨.polynomial 50, [87, 81, 19], ⟨49, true, (377067/1000000)⟩⟩, ⟨.polynomial 51, [86, 83, 26], ⟨57, true, (32583/100000)⟩⟩, ⟨.polynomial 53, [84, 83, 24], ⟨79, true, (32457/100000)⟩⟩, ⟨.polynomial 54, [12, 81, 74], ⟨235, true, (84323/250000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (84323/250000)⟩, ⟨79, true, (32457/100000)⟩, ⟨57, true, (32583/100000)⟩, ⟨49, true, (377067/1000000)⟩, ⟨48, true, (374531/1000000)⟩, ⟨13, true, (271/800)⟩, ⟨57, false, (570539/1000000)⟩, ⟨124, true, (44069/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [24, 81, 74], ⟨123, true, (16369/50000)⟩⟩, ⟨.polynomial 56, [84, 18, 71], ⟨246, true, (310741/1000000)⟩⟩, ⟨.polynomial 57, [83, 82, 33], ⟨129, true, (307949/1000000)⟩⟩, ⟨.polynomial 58, [78, 76, 22], ⟨359, true, (316457/1000000)⟩⟩, ⟨.polynomial 59, [74, 19, 31], ⟨468, true, (40237/125000)⟩⟩, ⟨.polynomial 4, [14, 92, 10, 42, 67], ⟨15, true, (13097/100000)⟩⟩, ⟨.polynomial 68, [15, 92, 17, 95, 12], ⟨36, true, (153383/1000000)⟩⟩, ⟨.polynomial 5, [98, 15, 11, 96, 68], ⟨68, true, (145079/1000000)⟩⟩]
def state28 : List Endpoint := [⟨68, true, (145079/1000000)⟩, ⟨36, true, (153383/1000000)⟩, ⟨15, true, (13097/100000)⟩, ⟨468, true, (40237/125000)⟩, ⟨359, true, (316457/1000000)⟩, ⟨129, true, (307949/1000000)⟩, ⟨246, true, (310741/1000000)⟩, ⟨123, true, (16369/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [103, 44, 17, 92, 65], ⟨38, true, (1598/15625)⟩⟩, ⟨.polynomial 7, [8, 86, 93, 87, 67], ⟨138, true, (3601/31250)⟩⟩, ⟨.polynomial 9, [4, 85, 12, 86, 74], ⟨157, true, (197383/1000000)⟩⟩, ⟨.polynomial 10, [20, 80, 5, 7, 61], ⟨59, true, (124583/1000000)⟩⟩, ⟨.polynomial 11, [19, 86, 93, 90, 68], ⟨146, true, (168561/1000000)⟩⟩, ⟨.polynomial 14, [20, 82, 10, 85, 66], ⟨149, true, (15653/125000)⟩⟩, ⟨.polynomial 15, [16, 87, 15, 89, 47], ⟨579, true, (131773/1000000)⟩⟩, ⟨.polynomial 16, [6, 86, 23, 92, 75], ⟨358, true, (24871/250000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (24871/250000)⟩, ⟨579, true, (131773/1000000)⟩, ⟨149, true, (15653/125000)⟩, ⟨146, true, (168561/1000000)⟩, ⟨59, true, (124583/1000000)⟩, ⟨157, true, (197383/1000000)⟩, ⟨138, true, (3601/31250)⟩, ⟨38, true, (1598/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [25, 96, 12, 109, 4, 40, 78], ⟨256, true, (8571/62500)⟩⟩, ⟨.polynomial 20, [107, 13, 18, 96, 20, 92, 81], ⟨479, true, (119423/1000000)⟩⟩, ⟨.polynomial 62, [104, 2, 45, 27, 10, 93, 65], ⟨78, true, (155649/1000000)⟩⟩, ⟨.polynomial 22, [51, 93, 108, 97, 110, 95, 82], ⟨456, true, (96009/500000)⟩⟩, ⟨.polynomial 63, [52, 41, 91, 31, 24, 95, 79], ⟨347, true, (103399/1000000)⟩⟩, ⟨.polynomial 69, [85, 23, 96], ⟨37, false, (228731/500000)⟩⟩, ⟨.polynomial 31, [15, 110, 96], ⟨13, true, (339383/1000000)⟩⟩, ⟨.polynomial 32, [114, 112, 3], ⟨45, true, (189009/500000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (189009/500000)⟩, ⟨13, true, (339383/1000000)⟩, ⟨37, false, (228731/500000)⟩, ⟨347, true, (103399/1000000)⟩, ⟨456, true, (96009/500000)⟩, ⟨78, true, (155649/1000000)⟩, ⟨479, true, (119423/1000000)⟩, ⟨256, true, (8571/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨45, true, (189009/500000)⟩, ⟨13, true, (339383/1000000)⟩, ⟨37, false, (228731/500000)⟩, ⟨347, true, (103399/1000000)⟩, ⟨456, true, (96009/500000)⟩, ⟨78, true, (155649/1000000)⟩, ⟨479, true, (119423/1000000)⟩, ⟨256, true, (8571/62500)⟩, ⟨358, true, (24871/250000)⟩, ⟨579, true, (131773/1000000)⟩, ⟨149, true, (15653/125000)⟩, ⟨146, true, (168561/1000000)⟩, ⟨59, true, (124583/1000000)⟩, ⟨157, true, (197383/1000000)⟩, ⟨138, true, (3601/31250)⟩, ⟨38, true, (1598/15625)⟩, ⟨36, true, (153383/1000000)⟩, ⟨468, true, (40237/125000)⟩, ⟨129, true, (307949/1000000)⟩, ⟨246, true, (310741/1000000)⟩, ⟨123, true, (16369/50000)⟩, ⟨235, true, (84323/250000)⟩, ⟨79, true, (32457/100000)⟩, ⟨57, true, (32583/100000)⟩, ⟨57, false, (570539/1000000)⟩, ⟨124, true, (44069/62500)⟩, ⟨58, true, (350931/500000)⟩, ⟨35, true, (728227/1000000)⟩, ⟨249, true, (403731/1000000)⟩, ⟨37, true, (212753/1000000)⟩, ⟨367, true, (128377/1000000)⟩, ⟨237, true, (37823/250000)⟩, ⟨27, true, (9049/62500)⟩, ⟨267, true, (124741/1000000)⟩, ⟨127, true, (355193/1000000)⟩, ⟨179, true, (151557/1000000)⟩, ⟨378, true, (47653/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [81, 78, 11], ⟨14, true, (354561/1000000)⟩⟩, ⟨.polynomial 39, [4, 64, 7], ⟨349, true, (157911/500000)⟩⟩, ⟨.polynomial 40, [67, 65, 11], ⟨359, true, (317773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [60, 76, 83, 35, 2, 28], ⟨147, true, (71773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [60, 11, 83, 86, 81, 22, 63], ⟨169, true, (122011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 75, 80, 87, 32, 26, 2], ⟨356, true, (196447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 76, 81, 88, 29, 78, 15], ⟨567, true, (35113/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [61, 72, 30, 36, 33, 15], ⟨578, true, (55739/500000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (55739/500000)⟩, ⟨567, true, (35113/250000)⟩, ⟨356, true, (196447/500000)⟩, ⟨169, true, (122011/1000000)⟩, ⟨147, true, (71773/500000)⟩, ⟨359, true, (317773/1000000)⟩, ⟨349, true, (157911/500000)⟩, ⟨14, true, (354561/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 72, 86, 24, 13, 44, 66], ⟨678, true, (10217/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 73, 87, 25, 31, 72, 44], ⟨679, true, (2177/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [61, 14, 89, 91, 67, 55], ⟨246, false, (298017/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [35, 4, 87, 90, 95, 32, 42], ⟨236, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [58, 76, 83, 0, 40, 10, 22], ⟨469, true, (191453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 24, 84, 32, 87, 80, 27], ⟨368, true, (25223/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 10, 48, 87, 88, 81, 28], ⟨378, true, (47681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [4, 75, 48, 88, 33, 25, 10], ⟨179, true, (30339/200000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (30339/200000)⟩, ⟨378, true, (47681/500000)⟩, ⟨368, true, (25223/250000)⟩, ⟨469, true, (191453/1000000)⟩, ⟨236, true, (71161/500000)⟩, ⟨246, false, (298017/500000)⟩, ⟨679, true, (2177/15625)⟩, ⟨678, true, (10217/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 22, 79, 19, 36, 41, 34], ⟨127, true, (71223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 23, 80, 20, 5, 36, 87], ⟨267, true, (125073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 24, 81, 21, 82, 29, 13], ⟨167, true, (52651/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [57, 12, 49, 84, 86, 80, 36], ⟨478, true, (127147/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [59, 78, 12, 33, 41, 40, 94], ⟨237, true, (38031/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 79, 13, 34, 15, 85, 7], ⟨367, true, (128643/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [59, 13, 14, 15, 49, 38, 37], ⟨37, true, (42649/200000)⟩⟩, ⟨.polynomial 43, [48, 65], ⟨249, true, (40387/100000)⟩⟩]
def state33 : List Endpoint := [⟨249, true, (40387/100000)⟩, ⟨37, true, (42649/200000)⟩, ⟨367, true, (128643/1000000)⟩, ⟨237, true, (38031/250000)⟩, ⟨478, true, (127147/1000000)⟩, ⟨167, true, (52651/500000)⟩, ⟨267, true, (125073/1000000)⟩, ⟨127, true, (71223/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨249, true, (40387/100000)⟩, ⟨37, true, (42649/200000)⟩, ⟨367, true, (128643/1000000)⟩, ⟨237, true, (38031/250000)⟩, ⟨478, true, (127147/1000000)⟩, ⟨167, true, (52651/500000)⟩, ⟨267, true, (125073/1000000)⟩, ⟨127, true, (71223/200000)⟩, ⟨179, true, (30339/200000)⟩, ⟨378, true, (47681/500000)⟩, ⟨469, true, (191453/1000000)⟩, ⟨236, true, (71161/500000)⟩, ⟨246, false, (298017/500000)⟩, ⟨679, true, (2177/15625)⟩, ⟨678, true, (10217/100000)⟩, ⟨567, true, (35113/250000)⟩, ⟨169, true, (122011/1000000)⟩, ⟨359, true, (317773/1000000)⟩, ⟨14, true, (354561/1000000)⟩, ⟨45, true, (189009/500000)⟩, ⟨13, true, (339383/1000000)⟩, ⟨37, false, (228731/500000)⟩, ⟨78, true, (155649/1000000)⟩, ⟨358, true, (24871/250000)⟩, ⟨59, true, (124583/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 21, 23, 24, 25, 26, 29, 32, 36, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [63, 2], ⟨35, true, (728493/1000000)⟩⟩, ⟨.polynomial 45, [64, 15], ⟨58, true, (35101/50000)⟩⟩, ⟨.polynomial 46, [49, 7], ⟨124, true, (11018/15625)⟩⟩, ⟨.polynomial 0, [44, 4, 55], ⟨57, false, (570047/1000000)⟩⟩, ⟨.polynomial 49, [71, 26, 8], ⟨48, true, (93949/250000)⟩⟩, ⟨.polynomial 50, [73, 67, 15], ⟨49, true, (377453/1000000)⟩⟩, ⟨.polynomial 51, [72, 69, 21], ⟨57, true, (81613/250000)⟩⟩, ⟨.polynomial 53, [70, 69, 20], ⟨79, true, (20333/62500)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (20333/62500)⟩, ⟨57, true, (81613/250000)⟩, ⟨49, true, (377453/1000000)⟩, ⟨48, true, (93949/250000)⟩, ⟨57, false, (570047/1000000)⟩, ⟨124, true, (11018/15625)⟩, ⟨58, true, (35101/50000)⟩, ⟨35, true, (728493/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [11, 67, 60], ⟨235, true, (84531/250000)⟩⟩, ⟨.polynomial 55, [20, 67, 60], ⟨123, true, (164161/500000)⟩⟩, ⟨.polynomial 56, [70, 16, 57], ⟨246, true, (311073/1000000)⟩⟩, ⟨.polynomial 57, [69, 68, 27], ⟨129, true, (308011/1000000)⟩⟩, ⟨.polynomial 59, [59, 16, 26], ⟨468, true, (322317/1000000)⟩⟩, ⟨.polynomial 4, [12, 77, 33, 37, 52], ⟨15, true, (65737/500000)⟩⟩, ⟨.polynomial 68, [13, 77, 15, 80, 10], ⟨36, true, (153639/1000000)⟩⟩, ⟨.polynomial 5, [83, 13, 10, 81, 53], ⟨68, true, (14527/100000)⟩⟩]
def state35 : List Endpoint := [⟨68, true, (14527/100000)⟩, ⟨36, true, (153639/1000000)⟩, ⟨15, true, (65737/500000)⟩, ⟨468, true, (322317/1000000)⟩, ⟨129, true, (308011/1000000)⟩, ⟨246, true, (311073/1000000)⟩, ⟨123, true, (164161/500000)⟩, ⟨235, true, (84531/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 6, [87, 39, 15, 77, 50], ⟨38, true, (102317/1000000)⟩⟩, ⟨.polynomial 7, [7, 71, 78, 72, 52], ⟨138, true, (23073/200000)⟩⟩, ⟨.polynomial 8, [36, 78, 85, 15, 62], ⟨147, true, (143553/1000000)⟩⟩, ⟨.polynomial 9, [5, 71, 12, 72, 60], ⟨157, true, (98893/500000)⟩⟩, ⟨.polynomial 10, [19, 66, 6, 37, 48], ⟨59, true, (124991/1000000)⟩⟩, ⟨.polynomial 11, [18, 72, 79, 76, 54], ⟨146, true, (168567/1000000)⟩⟩, ⟨.polynomial 14, [19, 68, 10, 71, 53], ⟨149, true, (125239/1000000)⟩⟩, ⟨.polynomial 15, [16, 73, 15, 75, 44], ⟨579, true, (132503/1000000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (132503/1000000)⟩, ⟨149, true, (125239/1000000)⟩, ⟨146, true, (168567/1000000)⟩, ⟨59, true, (124991/1000000)⟩, ⟨157, true, (98893/500000)⟩, ⟨147, true, (143553/1000000)⟩, ⟨138, true, (23073/200000)⟩, ⟨38, true, (102317/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [7, 72, 22, 78, 61], ⟨358, true, (99509/1000000)⟩⟩, ⟨.polynomial 19, [24, 82, 42, 94, 4, 36, 64], ⟨256, true, (137521/1000000)⟩⟩, ⟨.polynomial 20, [93, 43, 18, 82, 20, 78, 67], ⟨479, true, (11971/100000)⟩⟩, ⟨.polynomial 62, [90, 2, 41, 26, 11, 79, 53], ⟨78, true, (15591/100000)⟩⟩, ⟨.polynomial 22, [47, 79, 94, 83, 96, 81, 68], ⟨456, true, (3841/20000)⟩⟩, ⟨.polynomial 63, [48, 38, 77, 30, 24, 81, 65], ⟨347, true, (20727/200000)⟩⟩, ⟨.polynomial 69, [71, 23, 82], ⟨37, false, (11421/25000)⟩⟩, ⟨.polynomial 31, [16, 96, 82], ⟨13, true, (339639/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (339639/1000000)⟩, ⟨37, false, (11421/25000)⟩, ⟨347, true, (20727/200000)⟩, ⟨456, true, (3841/20000)⟩, ⟨78, true, (15591/100000)⟩, ⟨479, true, (11971/100000)⟩, ⟨256, true, (137521/1000000)⟩, ⟨358, true, (99509/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [100, 98, 3], ⟨45, true, (7561/20000)⟩⟩, ⟨.polynomial 33, [101, 98, 11], ⟨14, true, (354567/1000000)⟩⟩, ⟨.polynomial 39, [4, 84, 7], ⟨349, true, (63269/200000)⟩⟩, ⟨.polynomial 40, [87, 85, 11], ⟨359, true, (318503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [79, 10, 102, 105, 100, 24, 82], ⟨169, true, (122019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 94, 99, 106, 36, 28, 1], ⟨356, true, (393561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 95, 100, 107, 31, 97, 14], ⟨567, true, (8793/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [80, 91, 32, 40, 37, 14], ⟨578, true, (4463/40000)⟩⟩]
def state38 : List Endpoint := [⟨578, true, (4463/40000)⟩, ⟨567, true, (8793/62500)⟩, ⟨356, true, (393561/1000000)⟩, ⟨169, true, (122019/1000000)⟩, ⟨359, true, (318503/1000000)⟩, ⟨349, true, (63269/200000)⟩, ⟨14, true, (354567/1000000)⟩, ⟨45, true, (7561/20000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 91, 105, 25, 12, 49, 85], ⟨678, true, (20443/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 92, 106, 26, 33, 91, 49], ⟨679, true, (13949/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 3, 105, 108, 113, 33, 45], ⟨236, true, (35659/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 94, 101, 0, 43, 8, 20], ⟨469, true, (191557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 22, 102, 33, 105, 98, 26], ⟨368, true, (25237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 26, 52, 105, 106, 99, 27], ⟨378, true, (5961/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [58, 93, 52, 106, 34, 23, 9], ⟨179, true, (30343/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [76, 20, 97, 17, 37, 44, 35], ⟨127, true, (356311/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (356311/1000000)⟩, ⟨179, true, (30343/200000)⟩, ⟨378, true, (5961/62500)⟩, ⟨368, true, (25237/250000)⟩, ⟨469, true, (191557/1000000)⟩, ⟨236, true, (35659/250000)⟩, ⟨679, true, (13949/100000)⟩, ⟨678, true, (20443/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨127, true, (356311/1000000)⟩, ⟨179, true, (30343/200000)⟩, ⟨378, true, (5961/62500)⟩, ⟨368, true, (25237/250000)⟩, ⟨469, true, (191557/1000000)⟩, ⟨236, true, (35659/250000)⟩, ⟨679, true, (13949/100000)⟩, ⟨678, true, (20443/200000)⟩, ⟨578, true, (4463/40000)⟩, ⟨567, true, (8793/62500)⟩, ⟨356, true, (393561/1000000)⟩, ⟨169, true, (122019/1000000)⟩, ⟨359, true, (318503/1000000)⟩, ⟨14, true, (354567/1000000)⟩, ⟨45, true, (7561/20000)⟩, ⟨13, true, (339639/1000000)⟩, ⟨37, false, (11421/25000)⟩, ⟨347, true, (20727/200000)⟩, ⟨78, true, (15591/100000)⟩, ⟨479, true, (11971/100000)⟩, ⟨358, true, (99509/1000000)⟩, ⟨146, true, (168567/1000000)⟩, ⟨59, true, (124991/1000000)⟩, ⟨157, true, (98893/500000)⟩, ⟨38, true, (102317/1000000)⟩, ⟨36, true, (153639/1000000)⟩, ⟨468, true, (322317/1000000)⟩, ⟨246, true, (311073/1000000)⟩, ⟨123, true, (164161/500000)⟩, ⟨235, true, (84531/250000)⟩, ⟨124, true, (11018/15625)⟩, ⟨35, true, (728493/1000000)⟩, ⟨367, true, (128643/1000000)⟩, ⟨246, false, (298017/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨24, false, (85816074857/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 26, 27, 28, 31, 33, 35, 37, 38, 39, 45, 47, 50, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [38, 19, 59, 17, 5, 27, 66], ⟨267, true, (62587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 20, 60, 18, 61, 22, 12], ⟨167, true, (3291/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [37, 11, 34, 63, 65, 59, 28], ⟨478, true, (127209/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [39, 57, 11, 26, 32, 31, 73], ⟨237, true, (152373/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 58, 12, 27, 14, 64, 7], ⟨367, true, (25747/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [39, 12, 13, 14, 36, 30, 29], ⟨37, true, (26677/125000)⟩⟩, ⟨.polynomial 43, [36, 45], ⟨249, true, (201949/500000)⟩⟩, ⟨.polynomial 44, [79, 2], ⟨35, true, (145717/200000)⟩⟩]
def state40 : List Endpoint := [⟨35, true, (145717/200000)⟩, ⟨249, true, (201949/500000)⟩, ⟨37, true, (26677/125000)⟩, ⟨367, true, (25747/200000)⟩, ⟨237, true, (152373/1000000)⟩, ⟨478, true, (127209/1000000)⟩, ⟨167, true, (3291/31250)⟩, ⟨267, true, (62587/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [80, 15], ⟨58, true, (140413/200000)⟩⟩, ⟨.polynomial 46, [65, 7], ⟨124, true, (352581/500000)⟩⟩, ⟨.polynomial 0, [60, 4, 71], ⟨57, false, (142469/250000)⟩⟩, ⟨.polynomial 49, [87, 29, 8], ⟨48, true, (376119/1000000)⟩⟩, ⟨.polynomial 50, [89, 83, 16], ⟨49, true, (377557/1000000)⟩⟩, ⟨.polynomial 51, [88, 85, 22], ⟨57, true, (10209/31250)⟩⟩, ⟨.polynomial 53, [86, 85, 20], ⟨79, true, (32549/100000)⟩⟩, ⟨.polynomial 54, [11, 83, 76], ⟨235, true, (338373/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (338373/1000000)⟩, ⟨79, true, (32549/100000)⟩, ⟨57, true, (10209/31250)⟩, ⟨49, true, (377557/1000000)⟩, ⟨48, true, (376119/1000000)⟩, ⟨57, false, (142469/250000)⟩, ⟨124, true, (352581/500000)⟩, ⟨58, true, (140413/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [21, 83, 76], ⟨123, true, (82159/250000)⟩⟩, ⟨.polynomial 56, [86, 16, 73], ⟨246, true, (155587/500000)⟩⟩, ⟨.polynomial 57, [85, 84, 29], ⟨129, true, (308019/1000000)⟩⟩, ⟨.polynomial 59, [75, 16, 26], ⟨468, true, (40303/125000)⟩⟩, ⟨.polynomial 4, [12, 93, 35, 42, 68], ⟨15, true, (16461/125000)⟩⟩, ⟨.polynomial 68, [13, 93, 15, 96, 10], ⟨36, true, (2402/15625)⟩⟩, ⟨.polynomial 5, [99, 13, 10, 97, 69], ⟨68, true, (3633/25000)⟩⟩, ⟨.polynomial 6, [103, 43, 15, 93, 66], ⟨38, true, (25583/250000)⟩⟩]
def state42 : List Endpoint := [⟨38, true, (25583/250000)⟩, ⟨68, true, (3633/25000)⟩, ⟨36, true, (2402/15625)⟩, ⟨15, true, (16461/125000)⟩, ⟨468, true, (40303/125000)⟩, ⟨129, true, (308019/1000000)⟩, ⟨246, true, (155587/500000)⟩, ⟨123, true, (82159/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 7, [7, 87, 94, 88, 68], ⟨138, true, (11541/100000)⟩⟩, ⟨.polynomial 8, [38, 94, 101, 15, 78], ⟨147, true, (28711/200000)⟩⟩, ⟨.polynomial 9, [5, 87, 12, 88, 76], ⟨157, true, (98971/500000)⟩⟩, ⟨.polynomial 10, [19, 82, 6, 39, 64], ⟨59, true, (31297/250000)⟩⟩, ⟨.polynomial 11, [18, 88, 95, 92, 70], ⟨146, true, (168569/1000000)⟩⟩, ⟨.polynomial 14, [19, 84, 10, 87, 69], ⟨149, true, (125241/1000000)⟩⟩, ⟨.polynomial 15, [16, 89, 15, 91, 46], ⟨579, true, (26553/200000)⟩⟩, ⟨.polynomial 16, [7, 88, 22, 94, 77], ⟨358, true, (99517/1000000)⟩⟩]
def state43 : List Endpoint := [⟨358, true, (99517/1000000)⟩, ⟨579, true, (26553/200000)⟩, ⟨149, true, (125241/1000000)⟩, ⟨146, true, (168569/1000000)⟩, ⟨59, true, (31297/250000)⟩, ⟨157, true, (98971/500000)⟩, ⟨147, true, (28711/200000)⟩, ⟨138, true, (11541/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [24, 98, 44, 110, 4, 37, 80], ⟨256, true, (137693/1000000)⟩⟩, ⟨.polynomial 20, [109, 45, 18, 98, 20, 94, 83], ⟨479, true, (59911/500000)⟩⟩, ⟨.polynomial 62, [106, 2, 41, 26, 11, 95, 69], ⟨78, true, (77993/500000)⟩⟩, ⟨.polynomial 22, [49, 95, 110, 99, 112, 97, 84], ⟨456, true, (38411/200000)⟩⟩, ⟨.polynomial 63, [50, 38, 93, 30, 24, 97, 81], ⟨347, true, (103697/1000000)⟩⟩, ⟨.polynomial 69, [87, 23, 98], ⟨37, false, (114151/250000)⟩⟩, ⟨.polynomial 31, [16, 112, 98], ⟨13, true, (21233/62500)⟩⟩, ⟨.polynomial 32, [116, 114, 3], ⟨45, true, (75611/200000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (75611/200000)⟩, ⟨13, true, (21233/62500)⟩, ⟨37, false, (114151/250000)⟩, ⟨347, true, (103697/1000000)⟩, ⟨456, true, (38411/200000)⟩, ⟨78, true, (77993/500000)⟩, ⟨479, true, (59911/500000)⟩, ⟨256, true, (137693/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨45, true, (75611/200000)⟩, ⟨13, true, (21233/62500)⟩, ⟨37, false, (114151/250000)⟩, ⟨347, true, (103697/1000000)⟩, ⟨456, true, (38411/200000)⟩, ⟨78, true, (77993/500000)⟩, ⟨479, true, (59911/500000)⟩, ⟨256, true, (137693/1000000)⟩, ⟨358, true, (99517/1000000)⟩, ⟨579, true, (26553/200000)⟩, ⟨149, true, (125241/1000000)⟩, ⟨146, true, (168569/1000000)⟩, ⟨59, true, (31297/250000)⟩, ⟨157, true, (98971/500000)⟩, ⟨147, true, (28711/200000)⟩, ⟨138, true, (11541/100000)⟩, ⟨38, true, (25583/250000)⟩, ⟨36, true, (2402/15625)⟩, ⟨468, true, (40303/125000)⟩, ⟨129, true, (308019/1000000)⟩, ⟨246, true, (155587/500000)⟩, ⟨123, true, (82159/250000)⟩, ⟨235, true, (338373/1000000)⟩, ⟨79, true, (32549/100000)⟩, ⟨57, true, (10209/31250)⟩, ⟨57, false, (142469/250000)⟩, ⟨124, true, (352581/500000)⟩, ⟨58, true, (140413/200000)⟩, ⟨35, true, (145717/200000)⟩, ⟨249, true, (201949/500000)⟩, ⟨37, true, (26677/125000)⟩, ⟨367, true, (25747/200000)⟩, ⟨237, true, (152373/1000000)⟩, ⟨267, true, (62587/500000)⟩, ⟨127, true, (356311/1000000)⟩, ⟨179, true, (30343/200000)⟩, ⟨378, true, (5961/62500)⟩, ⟨246, false, (298017/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [3, 62, 6], ⟨349, true, (316519/1000000)⟩⟩, ⟨.polynomial 40, [65, 63, 10], ⟨359, true, (63753/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 9, 80, 83, 78, 21, 60], ⟨169, true, (6101/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 72, 77, 84, 31, 25, 1], ⟨356, true, (393791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 73, 78, 85, 28, 75, 13], ⟨567, true, (5631/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [59, 69, 29, 35, 32, 13], ⟨578, true, (11161/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 69, 83, 23, 11, 42, 63], ⟨678, true, (25557/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 70, 84, 24, 30, 69, 42], ⟨679, true, (69763/500000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (69763/500000)⟩, ⟨678, true, (25557/250000)⟩, ⟨578, true, (11161/100000)⟩, ⟨567, true, (5631/40000)⟩, ⟨356, true, (393791/1000000)⟩, ⟨169, true, (6101/50000)⟩, ⟨359, true, (63753/200000)⟩, ⟨349, true, (316519/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [33, 3, 83, 86, 91, 30, 40], ⟨236, true, (35683/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 72, 79, 0, 38, 8, 19], ⟨469, true, (191587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 21, 80, 30, 83, 76, 25], ⟨368, true, (100967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 25, 45, 83, 84, 77, 26], ⟨378, true, (95381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [49, 71, 45, 84, 31, 22, 9], ⟨179, true, (75859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 19, 75, 16, 34, 39, 32], ⟨127, true, (356367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [56, 20, 76, 17, 5, 34, 83], ⟨267, true, (125207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 21, 77, 18, 78, 26, 12], ⟨167, true, (21063/200000)⟩⟩]
def state46 : List Endpoint := [⟨167, true, (21063/200000)⟩, ⟨267, true, (125207/1000000)⟩, ⟨127, true, (356367/1000000)⟩, ⟨179, true, (75859/500000)⟩, ⟨378, true, (95381/1000000)⟩, ⟨368, true, (100967/1000000)⟩, ⟨469, true, (191587/1000000)⟩, ⟨236, true, (35683/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 11, 47, 80, 82, 76, 34], ⟨478, true, (5089/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 74, 11, 30, 39, 38, 90], ⟨237, true, (152453/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 75, 12, 31, 14, 81, 7], ⟨367, true, (128767/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [57, 12, 13, 14, 47, 36, 35], ⟨37, true, (213473/1000000)⟩⟩, ⟨.polynomial 43, [46, 63], ⟨249, true, (403903/1000000)⟩⟩, ⟨.polynomial 44, [96, 2], ⟨35, true, (728617/1000000)⟩⟩, ⟨.polynomial 45, [97, 15], ⟨58, true, (351039/500000)⟩⟩, ⟨.polynomial 46, [82, 7], ⟨124, true, (141033/200000)⟩⟩]
def state47 : List Endpoint := [⟨124, true, (141033/200000)⟩, ⟨58, true, (351039/500000)⟩, ⟨35, true, (728617/1000000)⟩, ⟨249, true, (403903/1000000)⟩, ⟨37, true, (213473/1000000)⟩, ⟨367, true, (128767/1000000)⟩, ⟨237, true, (152453/1000000)⟩, ⟨478, true, (5089/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨124, true, (141033/200000)⟩, ⟨58, true, (351039/500000)⟩, ⟨35, true, (728617/1000000)⟩, ⟨249, true, (403903/1000000)⟩, ⟨37, true, (213473/1000000)⟩, ⟨367, true, (128767/1000000)⟩, ⟨237, true, (152453/1000000)⟩, ⟨478, true, (5089/40000)⟩, ⟨267, true, (125207/1000000)⟩, ⟨127, true, (356367/1000000)⟩, ⟨179, true, (75859/500000)⟩, ⟨378, true, (95381/1000000)⟩, ⟨469, true, (191587/1000000)⟩, ⟨236, true, (35683/250000)⟩, ⟨679, true, (69763/500000)⟩, ⟨678, true, (25557/250000)⟩, ⟨567, true, (5631/40000)⟩, ⟨169, true, (6101/50000)⟩, ⟨359, true, (63753/200000)⟩, ⟨45, true, (75611/200000)⟩, ⟨13, true, (21233/62500)⟩, ⟨37, false, (114151/250000)⟩, ⟨456, true, (38411/200000)⟩, ⟨78, true, (77993/500000)⟩, ⟨358, true, (99517/1000000)⟩, ⟨149, true, (125241/1000000)⟩, ⟨146, true, (168569/1000000)⟩, ⟨59, true, (31297/250000)⟩, ⟨147, true, (28711/200000)⟩, ⟨246, false, (298017/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨25, false, (10766368729/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26, 28, 29, 32, 34, 35, 36, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 0, [46, 4, 56], ⟨57, false, (569819/1000000)⟩⟩, ⟨.polynomial 49, [72, 24, 8], ⟨48, true, (376211/1000000)⟩⟩, ⟨.polynomial 50, [74, 68, 14], ⟨49, true, (377587/1000000)⟩⟩, ⟨.polynomial 51, [73, 70, 19], ⟨57, true, (13071/40000)⟩⟩, ⟨.polynomial 53, [71, 70, 18], ⟨79, true, (162763/500000)⟩⟩, ⟨.polynomial 54, [11, 68, 61], ⟨235, true, (338453/1000000)⟩⟩, ⟨.polynomial 55, [19, 68, 61], ⟨123, true, (82183/250000)⟩⟩, ⟨.polynomial 56, [71, 15, 58], ⟨246, true, (311207/1000000)⟩⟩]
def state48 : List Endpoint := [⟨246, true, (311207/1000000)⟩, ⟨123, true, (82183/250000)⟩, ⟨235, true, (338453/1000000)⟩, ⟨79, true, (162763/500000)⟩, ⟨57, true, (13071/40000)⟩, ⟨49, true, (377587/1000000)⟩, ⟨48, true, (376211/1000000)⟩, ⟨57, false, (569819/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 57, [70, 69, 25], ⟨129, true, (15401/50000)⟩⟩, ⟨.polynomial 59, [60, 16, 24], ⟨468, true, (322453/1000000)⟩⟩, ⟨.polynomial 4, [12, 78, 30, 37, 54], ⟨15, true, (26357/200000)⟩⟩, ⟨.polynomial 68, [13, 78, 15, 81, 10], ⟨36, true, (76879/500000)⟩⟩, ⟨.polynomial 5, [84, 13, 10, 82, 55], ⟨68, true, (72667/500000)⟩⟩, ⟨.polynomial 6, [88, 37, 15, 78, 52], ⟨38, true, (102337/1000000)⟩⟩, ⟨.polynomial 7, [7, 72, 79, 73, 54], ⟨138, true, (115423/1000000)⟩⟩, ⟨.polynomial 9, [4, 71, 11, 72, 61], ⟨157, true, (198001/1000000)⟩⟩]
def state49 : List Endpoint := [⟨157, true, (198001/1000000)⟩, ⟨138, true, (115423/1000000)⟩, ⟨38, true, (102337/1000000)⟩, ⟨68, true, (72667/500000)⟩, ⟨36, true, (76879/500000)⟩, ⟨15, true, (26357/200000)⟩, ⟨468, true, (322453/1000000)⟩, ⟨129, true, (15401/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [18, 66, 5, 34, 49], ⟨59, true, (62633/500000)⟩⟩, ⟨.polynomial 15, [13, 71, 12, 73, 38], ⟨579, true, (132859/1000000)⟩⟩, ⟨.polynomial 16, [4, 70, 19, 76, 60], ⟨358, true, (99519/1000000)⟩⟩, ⟨.polynomial 19, [21, 80, 37, 92, 2, 32, 63], ⟨256, true, (137753/1000000)⟩⟩, ⟨.polynomial 20, [91, 38, 15, 80, 17, 76, 66], ⟨479, true, (59929/500000)⟩⟩, ⟨.polynomial 62, [88, 2, 36, 23, 8, 77, 52], ⟨78, true, (156009/1000000)⟩⟩, ⟨.polynomial 63, [41, 33, 74, 26, 20, 78, 63], ⟨347, true, (20743/200000)⟩⟩, ⟨.polynomial 69, [69, 19, 79], ⟨37, false, (456517/1000000)⟩⟩]
def state50 : List Endpoint := [⟨37, false, (456517/1000000)⟩, ⟨347, true, (20743/200000)⟩, ⟨78, true, (156009/1000000)⟩, ⟨479, true, (59929/500000)⟩, ⟨256, true, (137753/1000000)⟩, ⟨358, true, (99519/1000000)⟩, ⟨579, true, (132859/1000000)⟩, ⟨59, true, (62633/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 31, [12, 93, 79], ⟨13, true, (169879/500000)⟩⟩, ⟨.polynomial 39, [2, 79, 4], ⟨349, true, (316573/1000000)⟩⟩, ⟨.polynomial 40, [82, 80, 8], ⟨359, true, (318859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [75, 7, 97, 100, 95, 18, 77], ⟨169, true, (122021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 94, 101, 30, 22, 1], ⟨356, true, (24617/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 95, 102, 25, 92, 11], ⟨567, true, (140807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [76, 86, 26, 34, 31, 11], ⟨578, true, (55811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 86, 100, 19, 9, 42, 80], ⟨678, true, (102231/1000000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (102231/1000000)⟩, ⟨578, true, (55811/500000)⟩, ⟨567, true, (140807/1000000)⟩, ⟨356, true, (24617/62500)⟩, ⟨169, true, (122021/1000000)⟩, ⟨359, true, (318859/1000000)⟩, ⟨349, true, (316573/1000000)⟩, ⟨13, true, (169879/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 87, 101, 20, 27, 86, 42], ⟨679, true, (69767/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [32, 3, 100, 103, 108, 27, 39], ⟨236, true, (142763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 89, 96, 0, 37, 8, 59], ⟨469, true, (47899/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 61, 97, 27, 100, 93, 20], ⟨368, true, (25243/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 64, 45, 100, 101, 94, 21], ⟨378, true, (47691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [66, 88, 45, 101, 28, 62, 9], ⟨179, true, (151719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [72, 17, 92, 15, 4, 30, 99], ⟨267, true, (125217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 18, 93, 16, 94, 65, 11], ⟨167, true, (26329/250000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (26329/250000)⟩, ⟨267, true, (125217/1000000)⟩, ⟨179, true, (151719/1000000)⟩, ⟨378, true, (47691/500000)⟩, ⟨368, true, (25243/250000)⟩, ⟨469, true, (47899/250000)⟩, ⟨236, true, (142763/1000000)⟩, ⟨679, true, (69767/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨167, true, (26329/250000)⟩, ⟨267, true, (125217/1000000)⟩, ⟨179, true, (151719/1000000)⟩, ⟨378, true, (47691/500000)⟩, ⟨368, true, (25243/250000)⟩, ⟨469, true, (47899/250000)⟩, ⟨236, true, (142763/1000000)⟩, ⟨679, true, (69767/500000)⟩, ⟨678, true, (102231/1000000)⟩, ⟨578, true, (55811/500000)⟩, ⟨567, true, (140807/1000000)⟩, ⟨356, true, (24617/62500)⟩, ⟨169, true, (122021/1000000)⟩, ⟨359, true, (318859/1000000)⟩, ⟨13, true, (169879/500000)⟩, ⟨37, false, (456517/1000000)⟩, ⟨78, true, (156009/1000000)⟩, ⟨358, true, (99519/1000000)⟩, ⟨59, true, (62633/500000)⟩, ⟨157, true, (198001/1000000)⟩, ⟨38, true, (102337/1000000)⟩, ⟨36, true, (76879/500000)⟩, ⟨468, true, (322453/1000000)⟩, ⟨123, true, (82183/250000)⟩, ⟨235, true, (338453/1000000)⟩, ⟨124, true, (141033/200000)⟩, ⟨35, true, (728617/1000000)⟩, ⟨367, true, (128767/1000000)⟩, ⟨45, true, (75611/200000)⟩, ⟨456, true, (38411/200000)⟩, ⟨146, true, (168569/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨129, false, (275661652869/500000000000)⟩, ⟨125, false, (25948479789/31250000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨234, false, (13174367229/20000000000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62357/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61101659581/125000000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 23, 24, 26, 28, 30, 33, 34, 40, 42, 45, 59, 62, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 10, 27, 56, 58, 52, 22], ⟨478, true, (12723/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [34, 50, 10, 20, 25, 24, 66], ⟨237, true, (76239/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 51, 11, 21, 13, 57, 6], ⟨367, true, (64389/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 11, 12, 13, 29, 24, 23], ⟨37, true, (21349/100000)⟩⟩, ⟨.polynomial 43, [29, 40], ⟨249, true, (80781/200000)⟩⟩, ⟨.polynomial 44, [72, 2], ⟨35, true, (182157/250000)⟩⟩, ⟨.polynomial 45, [73, 14], ⟨58, true, (702081/1000000)⟩⟩, ⟨.polynomial 46, [58, 7], ⟨124, true, (352583/500000)⟩⟩]
def state53 : List Endpoint := [⟨124, true, (352583/500000)⟩, ⟨58, true, (702081/1000000)⟩, ⟨35, true, (182157/250000)⟩, ⟨249, true, (80781/200000)⟩, ⟨37, true, (21349/100000)⟩, ⟨367, true, (64389/500000)⟩, ⟨237, true, (76239/500000)⟩, ⟨478, true, (12723/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [55, 4, 64], ⟨57, false, (284901/500000)⟩⟩, ⟨.polynomial 49, [80, 25, 8], ⟨48, true, (376239/1000000)⟩⟩, ⟨.polynomial 50, [82, 76, 15], ⟨49, true, (94399/250000)⟩⟩, ⟨.polynomial 51, [81, 78, 21], ⟨57, true, (326807/1000000)⟩⟩, ⟨.polynomial 53, [79, 78, 19], ⟨79, true, (162767/500000)⟩⟩, ⟨.polynomial 54, [11, 76, 69], ⟨235, true, (169239/500000)⟩⟩, ⟨.polynomial 55, [20, 76, 69], ⟨123, true, (328763/1000000)⟩⟩, ⟨.polynomial 56, [79, 16, 66], ⟨246, true, (311217/1000000)⟩⟩]
def state54 : List Endpoint := [⟨246, true, (311217/1000000)⟩, ⟨123, true, (328763/1000000)⟩, ⟨235, true, (169239/500000)⟩, ⟨79, true, (162767/500000)⟩, ⟨57, true, (326807/1000000)⟩, ⟨49, true, (94399/250000)⟩, ⟨48, true, (376239/1000000)⟩, ⟨57, false, (284901/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [78, 77, 28], ⟨129, true, (308021/1000000)⟩⟩, ⟨.polynomial 59, [68, 16, 25], ⟨468, true, (322461/1000000)⟩⟩, ⟨.polynomial 4, [12, 86, 32, 36, 63], ⟨15, true, (131823/1000000)⟩⟩, ⟨.polynomial 68, [13, 86, 15, 89, 10], ⟨36, true, (153767/1000000)⟩⟩, ⟨.polynomial 5, [92, 13, 10, 90, 64], ⟨68, true, (72669/500000)⟩⟩, ⟨.polynomial 6, [96, 38, 15, 86, 61], ⟨38, true, (51169/500000)⟩⟩, ⟨.polynomial 7, [7, 80, 87, 81, 63], ⟨138, true, (28857/250000)⟩⟩, ⟨.polynomial 9, [4, 79, 11, 80, 70], ⟨157, true, (198023/1000000)⟩⟩]
def state55 : List Endpoint := [⟨157, true, (198023/1000000)⟩, ⟨138, true, (28857/250000)⟩, ⟨38, true, (51169/500000)⟩, ⟨68, true, (72669/500000)⟩, ⟨36, true, (153767/1000000)⟩, ⟨15, true, (131823/1000000)⟩, ⟨468, true, (322461/1000000)⟩, ⟨129, true, (308021/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 10, [18, 74, 5, 37, 58], ⟨59, true, (25059/200000)⟩⟩, ⟨.polynomial 70, [13, 42, 18, 81, 72], ⟨578, true, (55813/500000)⟩⟩, ⟨.polynomial 14, [18, 76, 9, 79, 63], ⟨149, true, (62621/500000)⟩⟩, ⟨.polynomial 15, [15, 81, 14, 83, 42], ⟨579, true, (33223/250000)⟩⟩, ⟨.polynomial 20, [99, 41, 15, 88, 17, 84, 75], ⟨479, true, (11987/100000)⟩⟩, ⟨.polynomial 62, [96, 46, 37, 23, 8, 85, 61], ⟨78, true, (31203/200000)⟩⟩, ⟨.polynomial 63, [58, 33, 82, 26, 20, 86, 72], ⟨347, true, (2593/25000)⟩⟩, ⟨.polynomial 69, [78, 19, 87], ⟨37, false, (91297/200000)⟩⟩]
def state56 : List Endpoint := [⟨37, false, (91297/200000)⟩, ⟨347, true, (2593/25000)⟩, ⟨78, true, (31203/200000)⟩, ⟨479, true, (11987/100000)⟩, ⟨579, true, (33223/250000)⟩, ⟨149, true, (62621/500000)⟩, ⟨578, true, (55813/500000)⟩, ⟨59, true, (25059/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨37, false, (91297/200000)⟩, ⟨347, true, (2593/25000)⟩, ⟨78, true, (31203/200000)⟩, ⟨479, true, (11987/100000)⟩, ⟨579, true, (33223/250000)⟩, ⟨149, true, (62621/500000)⟩, ⟨578, true, (55813/500000)⟩, ⟨59, true, (25059/200000)⟩, ⟨157, true, (198023/1000000)⟩, ⟨138, true, (28857/250000)⟩, ⟨38, true, (51169/500000)⟩, ⟨36, true, (153767/1000000)⟩, ⟨468, true, (322461/1000000)⟩, ⟨129, true, (308021/1000000)⟩, ⟨246, true, (311217/1000000)⟩, ⟨123, true, (328763/1000000)⟩, ⟨235, true, (169239/500000)⟩, ⟨79, true, (162767/500000)⟩, ⟨57, true, (326807/1000000)⟩, ⟨57, false, (284901/500000)⟩, ⟨124, true, (352583/500000)⟩, ⟨58, true, (702081/1000000)⟩, ⟨35, true, (182157/250000)⟩, ⟨249, true, (80781/200000)⟩, ⟨367, true, (64389/500000)⟩, ⟨237, true, (76239/500000)⟩, ⟨478, true, (12723/100000)⟩, ⟨179, true, (151719/1000000)⟩, ⟨378, true, (47691/500000)⟩, ⟨358, true, (99519/1000000)⟩, ⟨45, true, (75611/200000)⟩, ⟨456, true, (38411/200000)⟩, ⟨146, true, (168569/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨124, false, (437643/500000)⟩, ⟨123, false, (13174367229/20000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 49, 60, 61, 62, 63, 64, 65, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [11, 63, 51], ⟨13, true, (339767/1000000)⟩⟩, ⟨.polynomial 35, [66, 3, 27], ⟨48, true, (75249/200000)⟩⟩, ⟨.polynomial 39, [3, 52, 5], ⟨349, true, (31659/100000)⟩⟩, ⟨.polynomial 40, [55, 53, 7], ⟨359, true, (79723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 60, 64, 71, 26, 20, 0], ⟨356, true, (393899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [51, 61, 65, 72, 23, 63, 9], ⟨567, true, (70409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 57, 69, 17, 8, 34, 53], ⟨678, true, (12779/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 58, 70, 18, 24, 57, 34], ⟨679, true, (8721/62500)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (8721/62500)⟩, ⟨678, true, (12779/125000)⟩, ⟨567, true, (70409/500000)⟩, ⟨356, true, (393899/1000000)⟩, ⟨359, true, (79723/250000)⟩, ⟨349, true, (31659/100000)⟩, ⟨48, true, (75249/200000)⟩, ⟨13, true, (339767/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 39, 72, 74, 6, 29], ⟨68, true, (145339/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [28, 3, 70, 73, 78, 25, 34], ⟨236, true, (142773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [48, 61, 67, 0, 33, 7, 15], ⟨469, true, (191599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 43, 68, 25, 70, 65, 20], ⟨368, true, (50487/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 6, 36, 64, 66, 61, 24], ⟨478, true, (127231/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [48, 60, 19, 21, 29, 28, 72], ⟨237, true, (152487/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 61, 20, 22, 9, 65, 2], ⟨367, true, (64391/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [48, 8, 21, 9, 37, 26, 25], ⟨37, true, (26687/125000)⟩⟩]
def state58 : List Endpoint := [⟨37, true, (26687/125000)⟩, ⟨367, true, (64391/500000)⟩, ⟨237, true, (152487/1000000)⟩, ⟨478, true, (127231/1000000)⟩, ⟨368, true, (50487/500000)⟩, ⟨469, true, (191599/1000000)⟩, ⟨236, true, (142773/1000000)⟩, ⟨68, true, (145339/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [77, 1], ⟨35, true, (91079/125000)⟩⟩, ⟨.polynomial 45, [78, 10], ⟨58, true, (351041/500000)⟩⟩, ⟨.polynomial 0, [63, 2, 70], ⟨57, false, (142449/250000)⟩⟩, ⟨.polynomial 49, [84, 21, 6], ⟨48, true, (188123/500000)⟩⟩, ⟨.polynomial 50, [86, 80, 9], ⟨49, true, (377599/1000000)⟩⟩, ⟨.polynomial 51, [85, 82, 15], ⟨57, true, (163409/500000)⟩⟩, ⟨.polynomial 53, [83, 82, 14], ⟨79, true, (10173/31250)⟩⟩, ⟨.polynomial 54, [9, 81, 75], ⟨235, true, (338487/1000000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (338487/1000000)⟩, ⟨79, true, (10173/31250)⟩, ⟨57, true, (163409/500000)⟩, ⟨49, true, (377599/1000000)⟩, ⟨48, true, (188123/500000)⟩, ⟨57, false, (142449/250000)⟩, ⟨58, true, (351041/500000)⟩, ⟨35, true, (91079/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨235, true, (338487/1000000)⟩, ⟨79, true, (10173/31250)⟩, ⟨57, true, (163409/500000)⟩, ⟨49, true, (377599/1000000)⟩, ⟨48, true, (188123/500000)⟩, ⟨57, false, (142449/250000)⟩, ⟨58, true, (351041/500000)⟩, ⟨35, true, (91079/125000)⟩, ⟨37, true, (26687/125000)⟩, ⟨237, true, (152487/1000000)⟩, ⟨478, true, (127231/1000000)⟩, ⟨368, true, (50487/500000)⟩, ⟨236, true, (142773/1000000)⟩, ⟨68, true, (145339/1000000)⟩, ⟨678, true, (12779/125000)⟩, ⟨359, true, (79723/250000)⟩, ⟨13, true, (339767/1000000)⟩, ⟨37, false, (91297/200000)⟩, ⟨59, true, (25059/200000)⟩, ⟨129, true, (308021/1000000)⟩, ⟨124, true, (352583/500000)⟩, ⟨179, true, (151719/1000000)⟩, ⟨378, true, (47691/500000)⟩, ⟨358, true, (99519/1000000)⟩, ⟨45, true, (75611/200000)⟩, ⟨456, true, (38411/200000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨158, false, (206544004199/250000000000)⟩, ⟨349, false, (81500785961/100000000000)⟩, ⟨235, false, (30103/40000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (83689846241/100000000000)⟩, ⟨13, false, (5146243843/7812500000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133075891109/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7710360287/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 20, 23, 24, 31, 37, 44, 51, 52, 53, 54, 55, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 55, [12, 48, 42], ⟨123, true, (328773/1000000)⟩⟩, ⟨.polynomial 4, [8, 54, 17, 19, 35], ⟨15, true, (32959/250000)⟩⟩, ⟨.polynomial 68, [9, 54, 10, 57, 7], ⟨36, true, (15377/100000)⟩⟩, ⟨.polynomial 6, [63, 26, 10, 53, 33], ⟨38, true, (102339/1000000)⟩⟩, ⟨.polynomial 9, [2, 47, 6, 48, 40], ⟨157, true, (198031/1000000)⟩⟩, ⟨.polynomial 70, [7, 28, 11, 48, 41], ⟨578, true, (111627/1000000)⟩⟩, ⟨.polynomial 15, [8, 47, 7, 49, 23], ⟨579, true, (16613/125000)⟩⟩, ⟨.polynomial 20, [63, 22, 8, 53, 10, 50, 43], ⟨479, true, (59937/500000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (59937/500000)⟩, ⟨579, true, (16613/125000)⟩, ⟨578, true, (111627/1000000)⟩, ⟨157, true, (198031/1000000)⟩, ⟨38, true, (102339/1000000)⟩, ⟨36, true, (15377/100000)⟩, ⟨15, true, (32959/250000)⟩, ⟨123, true, (328773/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 62, [60, 31, 22, 15, 21, 51, 35], ⟨78, true, (156017/1000000)⟩⟩, ⟨.polynomial 63, [33, 31, 49, 17, 13, 52, 40], ⟨347, true, (51861/500000)⟩⟩, ⟨.polynomial 69, [46, 12, 53], ⟨37, false, (228237/500000)⟩⟩, ⟨.polynomial 35, [67, 2, 21], ⟨48, true, (47031/125000)⟩⟩, ⟨.polynomial 40, [55, 53, 5], ⟨359, true, (39863/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 60, 64, 71, 20, 13, 0], ⟨356, true, (393909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [51, 61, 65, 72, 16, 63, 7], ⟨567, true, (70411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 57, 69, 12, 6, 37, 53], ⟨678, true, (102233/1000000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (102233/1000000)⟩, ⟨567, true, (70411/500000)⟩, ⟨356, true, (393909/1000000)⟩, ⟨359, true, (39863/125000)⟩, ⟨48, true, (47031/125000)⟩, ⟨37, false, (228237/500000)⟩, ⟨347, true, (51861/500000)⟩, ⟨78, true, (156017/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 58, 70, 13, 17, 57, 37], ⟨679, true, (139537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 42, 72, 74, 5, 23], ⟨68, true, (7267/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [23, 3, 70, 73, 78, 18, 27], ⟨236, true, (17847/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 11, 60, 9, 18, 39, 38], ⟨127, true, (356391/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 58, 14, 15, 6, 62, 31], ⟨367, true, (128783/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [47, 5, 15, 6, 28, 18, 17], ⟨37, true, (213499/1000000)⟩⟩, ⟨.polynomial 44, [74, 1], ⟨35, true, (728633/1000000)⟩⟩, ⟨.polynomial 45, [75, 7], ⟨58, true, (702083/1000000)⟩⟩]
def state62 : List Endpoint := [⟨58, true, (702083/1000000)⟩, ⟨35, true, (728633/1000000)⟩, ⟨37, true, (213499/1000000)⟩, ⟨367, true, (128783/1000000)⟩, ⟨127, true, (356391/1000000)⟩, ⟨236, true, (17847/125000)⟩, ⟨68, true, (7267/50000)⟩, ⟨679, true, (139537/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨58, true, (702083/1000000)⟩, ⟨35, true, (728633/1000000)⟩, ⟨37, true, (213499/1000000)⟩, ⟨127, true, (356391/1000000)⟩, ⟨236, true, (17847/125000)⟩, ⟨68, true, (7267/50000)⟩, ⟨679, true, (139537/1000000)⟩, ⟨678, true, (102233/1000000)⟩, ⟨567, true, (70411/500000)⟩, ⟨37, false, (228237/500000)⟩, ⟨38, true, (102339/1000000)⟩, ⟨478, true, (127231/1000000)⟩, ⟨129, true, (308021/1000000)⟩, ⟨124, true, (352583/500000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨48, false, (18793/25000)⟩, ⟨35, false, (219073/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 20, 34, 43, 44, 51, 56, 60, 63, 64, 65, 66, 67, 69, 71, 72, 74, 75, 76, 78, 79, 80, 83, 84] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 0, [16, 2, 21], ⟨57, false, (569793/1000000)⟩⟩, ⟨.polynomial 51, [30, 28, 9], ⟨57, true, (163411/500000)⟩⟩, ⟨.polynomial 53, [29, 28, 8], ⟨79, true, (325537/1000000)⟩⟩, ⟨.polynomial 55, [7, 27, 23], ⟨123, true, (41097/125000)⟩⟩, ⟨.polynomial 68, [5, 31, 6, 33, 3], ⟨36, true, (38443/250000)⟩⟩, ⟨.polynomial 15, [3, 24, 2, 26, 14], ⟨579, true, (33227/250000)⟩⟩, ⟨.polynomial 16, [16, 24, 6, 28, 21], ⟨358, true, (311/3125)⟩⟩, ⟨.polynomial 62, [34, 0, 14, 8, 12, 28, 21], ⟨78, true, (78009/500000)⟩⟩]
def state63 : List Endpoint := [⟨78, true, (78009/500000)⟩, ⟨358, true, (311/3125)⟩, ⟨579, true, (33227/250000)⟩, ⟨36, true, (38443/250000)⟩, ⟨123, true, (41097/125000)⟩, ⟨79, true, (325537/1000000)⟩, ⟨57, true, (163411/500000)⟩, ⟨57, false, (569793/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 31, [3, 36, 28], ⟨13, true, (84943/250000)⟩⟩, ⟨.polynomial 35, [39, 1, 20], ⟨48, true, (376249/1000000)⟩⟩, ⟨.polynomial 40, [31, 29, 4], ⟨359, true, (79727/250000)⟩⟩]
def state64 : List Endpoint := [⟨359, true, (79727/250000)⟩, ⟨48, true, (376249/1000000)⟩, ⟨13, true, (84943/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-728633/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-84943/250000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-376249/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-702083/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-41097/125000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-352583/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308021/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-79727/250000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-7267/50000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-78009/500000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-356391/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (728633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((728633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (84943/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((84943/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (376249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((376249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (702083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((702083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (41097/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((41097/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (352583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((352583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (79727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((79727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (7267/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((7267/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (78009/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((78009/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨127, true, (356391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((356391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123697/1000000),(485247/1000000)), ((124109/1000000),(249689/500000)), ((589521/1000000),(875891/1000000)), ((499919/1000000),(218259/250000)), ((499919/1000000),(875891/1000000)), ((268799/500000),(218259/250000)), ((124109/1000000),(88689/200000)), ((269037/1000000),(643161/1000000)), ((433321/1000000),(782917/1000000)), ((55943/200000),(86993/125000)), ((754183/1000000),1), ((123697/1000000),(236133/500000)), ((143429/1000000),(557009/1000000)), ((719489/1000000),1)]

def box0 : Box := [((61787/500000),(121887/250000)), ((123717/1000000),(500671/1000000)), ((2929/5000),(219073/250000)), ((99963/200000),(437643/500000)), ((483023/1000000),(219073/250000)), ((133647/250000),(437643/500000)), ((123717/1000000),(446939/1000000)), ((66467/250000),(645583/1000000)), ((430937/1000000),(195823/250000)), ((1667/6250),(699159/1000000)), ((747637/1000000),1), ((61783/500000),(121129/250000)), ((653/5000),(557507/1000000)), ((28241/40000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(2929/5000)⟩, ⟨1,0,false,(121887/250000)⟩, ⟨2,3,true,(99963/200000)⟩, ⟨2,11,false,(499037/1000000)⟩, ⟨3,10,true,(747637/1000000)⟩, ⟨3,11,false,(121129/250000)⟩, ⟨4,1,false,(500671/1000000)⟩, ⟨5,5,true,(133647/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61787/500000),(121887/250000)), ((123717/1000000),(500671/1000000)), ((2929/5000),(219073/250000)), ((99963/200000),(437643/500000)), ((483023/1000000),(219073/250000)), ((133647/250000),(21841/25000)), ((123989/1000000),(446939/1000000)), ((26891/100000),(321949/500000)), ((430937/1000000),(195823/250000)), ((1667/6250),(699159/1000000)), ((187631/250000),1), ((61783/500000),(121129/250000)), ((1403/10000),(69673/125000)), ((22351/31250),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(1403/10000)⟩, ⟨7,10,true,(187631/250000)⟩, ⟨8,12,false,(69673/125000)⟩, ⟨9,5,false,(21841/25000)⟩, ⟨9,13,true,(22351/31250)⟩, ⟨10,6,true,(123989/1000000)⟩, ⟨11,7,false,(321949/500000)⟩, ⟨12,7,true,(26891/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61787/500000),(121887/250000)), ((123717/1000000),(500671/1000000)), ((2929/5000),(876013/1000000)), ((99963/200000),(873593/1000000)), ((483023/1000000),(876013/1000000)), ((133647/250000),(21841/25000)), ((123989/1000000),(444189/1000000)), ((26891/100000),(321949/500000)), ((216323/500000),(195823/250000)), ((55917/200000),(698261/1000000)), ((187631/250000),1), ((61783/500000),(121129/250000)), ((1403/10000),(69673/125000)), ((22351/31250),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(55917/200000)⟩, ⟨14,6,false,(444189/1000000)⟩, ⟨15,8,true,(216323/500000)⟩, ⟨16,9,false,(698261/1000000)⟩, ⟨17,3,false,(21841/25000)⟩, ⟨18,2,false,(876013/1000000)⟩, ⟨19,4,false,(876013/1000000)⟩, ⟨20,3,false,(873593/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123667/1000000),(121433/250000)), ((31003/250000),(500671/1000000)), ((117683/200000),(876013/1000000)), ((99963/200000),(873593/1000000)), ((99963/200000),(876013/1000000)), ((133647/250000),(873593/1000000)), ((123989/1000000),(444189/1000000)), ((26891/100000),(321949/500000)), ((216323/500000),(195823/250000)), ((55917/200000),(698261/1000000)), ((187631/250000),1), ((61783/500000),(59037/125000)), ((1403/10000),(69673/125000)), ((22351/31250),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(873593/1000000)⟩, ⟨22,1,true,(30999/250000)⟩, ⟨23,4,true,(99963/200000)⟩, ⟨24,0,true,(123667/1000000)⟩, ⟨25,1,true,(31003/250000)⟩, ⟨0,2,true,(117683/200000)⟩, ⟨1,0,false,(121433/250000)⟩, ⟨3,11,false,(59037/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123667/1000000),(121433/250000)), ((31003/250000),(31229/62500)), ((117683/200000),(218997/250000)), ((99963/200000),(873593/1000000)), ((99963/200000),(876013/1000000)), ((107393/200000),(54573/62500)), ((123989/1000000),(444189/1000000)), ((26891/100000),(321949/500000)), ((216323/500000),(195823/250000)), ((55917/200000),(698261/1000000)), ((753137/1000000),1), ((12367/100000),(59037/125000)), ((142763/1000000),(111421/200000)), ((22351/31250),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(12367/100000)⟩, ⟨4,1,false,(31229/62500)⟩, ⟨5,5,true,(107393/200000)⟩, ⟨6,12,true,(142763/1000000)⟩, ⟨7,2,false,(218997/250000)⟩, ⟨7,10,true,(753137/1000000)⟩, ⟨8,12,false,(111421/200000)⟩, ⟨9,5,false,(54573/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123667/1000000),(121433/250000)), ((31003/250000),(31229/62500)), ((117683/200000),(218997/250000)), ((99963/200000),(873593/1000000)), ((99963/200000),(876013/1000000)), ((107393/200000),(54573/62500)), ((62041/500000),(443617/1000000)), ((269007/1000000),(16083/25000)), ((432999/1000000),(391503/500000)), ((139843/500000),(698261/1000000)), ((753137/1000000),1), ((12367/100000),(59037/125000)), ((142763/1000000),(111421/200000)), ((179647/250000),1)]
def cutGroup5 : List Cut := [⟨9,13,true,(179647/250000)⟩, ⟨10,6,true,(62041/500000)⟩, ⟨11,7,false,(16083/25000)⟩, ⟨12,7,true,(269007/1000000)⟩, ⟨13,9,true,(139843/500000)⟩, ⟨14,6,false,(443617/1000000)⟩, ⟨27,8,false,(391503/500000)⟩, ⟨15,8,true,(432999/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123667/1000000),(121433/250000)), ((24817/200000),(31229/62500)), ((117683/200000),(875917/1000000)), ((99963/200000),(873151/1000000)), ((99963/200000),(875917/1000000)), ((107393/200000),(873151/1000000)), ((62041/500000),(443617/1000000)), ((269007/1000000),(16083/25000)), ((432999/1000000),(391503/500000)), ((139843/500000),(69643/100000)), ((753137/1000000),1), ((12367/100000),(59037/125000)), ((142763/1000000),(111421/200000)), ((179647/250000),1)]
def cutGroup6 : List Cut := [⟨16,9,false,(69643/100000)⟩, ⟨17,3,false,(54573/62500)⟩, ⟨28,4,false,(218997/250000)⟩, ⟨18,2,false,(875917/1000000)⟩, ⟨19,4,false,(875917/1000000)⟩, ⟨20,3,false,(873151/1000000)⟩, ⟨21,5,false,(873151/1000000)⟩, ⟨22,1,true,(24817/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123697/1000000),(485247/1000000)), ((24817/200000),(249689/500000)), ((589521/1000000),(875917/1000000)), ((499919/1000000),(873151/1000000)), ((99963/200000),(875917/1000000)), ((268799/500000),(873151/1000000)), ((62041/500000),(443617/1000000)), ((269007/1000000),(16083/25000)), ((432999/1000000),(391503/500000)), ((139843/500000),(69643/100000)), ((753137/1000000),1), ((123697/1000000),(236133/500000)), ((142763/1000000),(111421/200000)), ((179647/250000),1)]
def cutGroup7 : List Cut := [⟨24,0,true,(123697/1000000)⟩, ⟨0,2,true,(589521/1000000)⟩, ⟨1,0,false,(485247/1000000)⟩, ⟨2,3,true,(499919/1000000)⟩, ⟨3,11,false,(236133/500000)⟩, ⟨26,11,true,(123697/1000000)⟩, ⟨4,1,false,(249689/500000)⟩, ⟨5,5,true,(268799/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123697/1000000),(485247/1000000)), ((24817/200000),(249689/500000)), ((589521/1000000),(875917/1000000)), ((499919/1000000),(873151/1000000)), ((99963/200000),(875917/1000000)), ((268799/500000),(218259/250000)), ((124109/1000000),(443617/1000000)), ((269037/1000000),(643161/1000000)), ((432999/1000000),(391503/500000)), ((139843/500000),(69643/100000)), ((754183/1000000),1), ((123697/1000000),(236133/500000)), ((143429/1000000),(557009/1000000)), ((719489/1000000),1)]
def cutGroup8 : List Cut := [⟨6,12,true,(143429/1000000)⟩, ⟨7,10,true,(754183/1000000)⟩, ⟨8,12,false,(557009/1000000)⟩, ⟨9,5,false,(218259/250000)⟩, ⟨9,13,true,(719489/1000000)⟩, ⟨10,6,true,(124109/1000000)⟩, ⟨11,7,false,(643161/1000000)⟩, ⟨12,7,true,(269037/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123697/1000000),(485247/1000000)), ((24817/200000),(249689/500000)), ((589521/1000000),(875891/1000000)), ((499919/1000000),(218259/250000)), ((99963/200000),(875891/1000000)), ((268799/500000),(218259/250000)), ((124109/1000000),(88689/200000)), ((269037/1000000),(643161/1000000)), ((433321/1000000),(782917/1000000)), ((55943/200000),(86993/125000)), ((754183/1000000),1), ((123697/1000000),(236133/500000)), ((143429/1000000),(557009/1000000)), ((719489/1000000),1)]
def cutGroup9 : List Cut := [⟨13,9,true,(55943/200000)⟩, ⟨14,6,false,(88689/200000)⟩, ⟨27,8,false,(782917/1000000)⟩, ⟨15,8,true,(433321/1000000)⟩, ⟨16,9,false,(86993/125000)⟩, ⟨17,3,false,(218259/250000)⟩, ⟨18,2,false,(875891/1000000)⟩, ⟨19,4,false,(875891/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨22,1,true,(124109/1000000)⟩, ⟨23,4,true,(499919/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1209763451/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((60577543991/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((43144737129/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-41006689109/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-9350841681/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-44223744039/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((8164469813/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-30133640353/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((682079803711/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((344111236991/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (824934160791/1000000000000)⟩, ⟨148, false, (749339/1000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨134, false, (218259/250000)⟩, ⟨345, false, (61088096459/125000000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨18, false, (749339/1000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨14, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨34, false, (824907894999/1000000000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (19838401079/200000000000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (16307185219/50000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (172743884831/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (824934160791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((824934160791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (749339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((749339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (366231/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((366231/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875891/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875891/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (49995835957/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((49995835957/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218259/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218259/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (61088096459/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((61088096459/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (137422984429/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((137422984429/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (207021850867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((207021850867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218259/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218259/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (68801644061/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((68801644061/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (82041593769/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((82041593769/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375891/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375891/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (82041593769/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((82041593769/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (749339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((749339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (749339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((749339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (344111236991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((344111236991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (418223126623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((418223126623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (656339286049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((656339286049/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875891/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875891/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (824907894999/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((824907894999/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (527343269857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((527343269857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (682079803711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((682079803711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (339450147621/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((339450147621/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19838401079/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19838401079/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31741/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31741/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (63911903541/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-63911903541/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (504595303011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-504595303011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124109/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124109/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16307185219/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16307185219/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (172743884831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-172743884831/500000000000))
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 72, 42], ⟨37, false, (503891/1000000)⟩⟩, ⟨.polynomial 1, [78, 74, 35], ⟨45, true, (35649/125000)⟩⟩, ⟨.polynomial 2, [17, 75, 66], ⟨568, false, (690303/1000000)⟩⟩, ⟨.polynomial 3, [84, 76, 83, 80, 21], ⟨36, true, (70233/500000)⟩⟩, ⟨.polynomial 4, [84, 70, 83, 74, 23], ⟨15, true, (54091/500000)⟩⟩, ⟨.polynomial 5, [82, 76, 80, 78, 23], ⟨68, true, (65741/500000)⟩⟩, ⟨.polynomial 6, [92, 47, 86, 65, 18], ⟨38, true, (24339/250000)⟩⟩, ⟨.polynomial 7, [67, 51, 66, 53, 20], ⟨138, true, (13879/125000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (13879/125000)⟩, ⟨38, true, (24339/250000)⟩, ⟨68, true, (65741/500000)⟩, ⟨15, true, (54091/500000)⟩, ⟨36, true, (70233/500000)⟩, ⟨568, false, (690303/1000000)⟩, ⟨45, true, (35649/125000)⟩, ⟨37, false, (503891/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 64, 84, 66, 33], ⟨147, true, (133287/1000000)⟩⟩, ⟨.polynomial 9, [4, 51, 81, 52, 30], ⟨157, true, (3487/20000)⟩⟩, ⟨.polynomial 10, [90, 38, 5, 50, 13], ⟨59, true, (54073/500000)⟩⟩, ⟨.polynomial 11, [69, 50, 64, 57, 22], ⟨146, true, (42459/250000)⟩⟩, ⟨.polynomial 12, [67, 51, 65, 55, 23], ⟨156, true, (59331/500000)⟩⟩, ⟨.polynomial 13, [73, 41, 63, 56, 21], ⟨139, true, (203599/1000000)⟩⟩, ⟨.polynomial 14, [72, 42, 64, 49, 22], ⟨149, true, (120717/1000000)⟩⟩, ⟨.polynomial 15, [87, 51, 77, 57, 14], ⟨579, true, (51493/500000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (51493/500000)⟩, ⟨149, true, (120717/1000000)⟩, ⟨139, true, (203599/1000000)⟩, ⟨156, true, (59331/500000)⟩, ⟨146, true, (42459/250000)⟩, ⟨59, true, (54073/500000)⟩, ⟨157, true, (3487/20000)⟩, ⟨147, true, (133287/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 49, 87, 60, 32], ⟨358, true, (49107/500000)⟩⟩, ⟨.polynomial 17, [77, 94, 56, 102, 70, 98, 34], ⟨236, true, (112131/1000000)⟩⟩, ⟨.polynomial 18, [45, 98, 55, 13, 10, 90, 33], ⟨137, true, (30121/250000)⟩⟩, ⟨.polynomial 19, [99, 67, 59, 102, 8, 1, 38], ⟨256, true, (3067/25000)⟩⟩, ⟨.polynomial 20, [96, 60, 82, 67, 94, 62, 41], ⟨479, true, (98779/1000000)⟩⟩, ⟨.polynomial 21, [89, 4, 48, 101, 88, 63, 24], ⟨78, true, (26919/200000)⟩⟩, ⟨.polynomial 22, [20, 61, 95, 68, 99, 65, 42], ⟨456, true, (46089/250000)⟩⟩, ⟨.polynomial 23, [100, 9, 86, 69, 97, 62, 43], ⟨469, true, (3497/25000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (3497/25000)⟩, ⟨456, true, (46089/250000)⟩, ⟨78, true, (26919/200000)⟩, ⟨479, true, (98779/1000000)⟩, ⟨256, true, (3067/25000)⟩, ⟨137, true, (30121/250000)⟩, ⟨236, true, (112131/1000000)⟩, ⟨358, true, (49107/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 5, 89, 67, 96, 63, 44], ⟨567, true, (32263/250000)⟩⟩, ⟨.polynomial 25, [8, 94, 96, 64, 18, 12, 46], ⟨168, true, (12163/125000)⟩⟩, ⟨.polynomial 26, [106, 53, 9, 94, 19, 16, 41], ⟨137, true, (31073/250000)⟩⟩, ⟨.polynomial 27, [112, 54, 83, 94, 103, 78, 28], ⟨27, true, (103879/1000000)⟩⟩, ⟨.polynomial 28, [108, 54, 70, 22, 100, 66, 25], ⟨37, true, (148799/1000000)⟩⟩, ⟨.polynomial 29, [112, 102, 9], ⟨25, true, (7717/25000)⟩⟩, ⟨.polynomial 30, [26, 99, 69], ⟨13, true, (163233/500000)⟩⟩, ⟨.polynomial 31, [108, 104, 8], ⟨45, true, (92589/250000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (92589/250000)⟩, ⟨13, true, (163233/500000)⟩, ⟨25, true, (7717/25000)⟩, ⟨37, true, (148799/1000000)⟩, ⟨27, true, (103879/1000000)⟩, ⟨137, true, (31073/250000)⟩, ⟨168, true, (12163/125000)⟩, ⟨567, true, (32263/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [109, 101, 20], ⟨14, true, (88959/250000)⟩⟩, ⟨.polynomial 33, [110, 96, 9], ⟨49, true, (8147/25000)⟩⟩, ⟨.polynomial 34, [110, 12, 63], ⟨48, true, (64119/200000)⟩⟩, ⟨.polynomial 35, [108, 100, 10], ⟨57, true, (78763/250000)⟩⟩, ⟨.polynomial 36, [18, 89, 75], ⟨123, true, (298131/1000000)⟩⟩, ⟨.polynomial 37, [46, 93, 28], ⟨127, false, (646749/1000000)⟩⟩, ⟨.polynomial 38, [83, 74, 17], ⟨349, true, (284779/1000000)⟩⟩, ⟨.polynomial 39, [81, 75, 23], ⟨359, true, (144493/500000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (144493/500000)⟩, ⟨349, true, (284779/1000000)⟩, ⟨127, false, (646749/1000000)⟩, ⟨123, true, (298131/1000000)⟩, ⟨57, true, (78763/250000)⟩, ⟨48, true, (64119/200000)⟩, ⟨49, true, (8147/25000)⟩, ⟨14, true, (88959/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨359, true, (144493/500000)⟩, ⟨349, true, (284779/1000000)⟩, ⟨127, false, (646749/1000000)⟩, ⟨123, true, (298131/1000000)⟩, ⟨57, true, (78763/250000)⟩, ⟨48, true, (64119/200000)⟩, ⟨49, true, (8147/25000)⟩, ⟨14, true, (88959/250000)⟩, ⟨45, true, (92589/250000)⟩, ⟨13, true, (163233/500000)⟩, ⟨25, true, (7717/25000)⟩, ⟨37, true, (148799/1000000)⟩, ⟨27, true, (103879/1000000)⟩, ⟨137, true, (31073/250000)⟩, ⟨168, true, (12163/125000)⟩, ⟨456, true, (46089/250000)⟩, ⟨78, true, (26919/200000)⟩, ⟨479, true, (98779/1000000)⟩, ⟨256, true, (3067/25000)⟩, ⟨358, true, (49107/500000)⟩, ⟨579, true, (51493/500000)⟩, ⟨149, true, (120717/1000000)⟩, ⟨139, true, (203599/1000000)⟩, ⟨146, true, (42459/250000)⟩, ⟨59, true, (54073/500000)⟩, ⟨138, true, (13879/125000)⟩, ⟨38, true, (24339/250000)⟩, ⟨36, true, (70233/500000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨134, false, (218259/250000)⟩, ⟨345, false, (61088096459/125000000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨18, false, (749339/1000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨34, false, (824907894999/1000000000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 32, 33, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 75, 76, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 105, 106, 109, 111, 113, 116, 117, 120, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [7, 44], ⟨15, true, (116447/1000000)⟩⟩, ⟨.polynomial 41, [4, 3], ⟨237, true, (2193/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [53, 75, 87, 14, 28, 78, 65], ⟨378, true, (23399/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [54, 76, 88, 15, 10, 78], ⟨147, true, (143813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [54, 22, 88, 93, 55, 41], ⟨246, false, (74071/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 23, 89, 94, 86, 74, 58], ⟨169, true, (2959/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 73, 85, 95, 93, 83, 6], ⟨356, true, (88487/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 74, 86, 96, 18, 5, 66], ⟨367, true, (6611/62500)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (6611/62500)⟩, ⟨356, true, (88487/250000)⟩, ⟨169, true, (2959/25000)⟩, ⟨246, false, (74071/125000)⟩, ⟨147, true, (143813/1000000)⟩, ⟨378, true, (23399/250000)⟩, ⟨237, true, (2193/20000)⟩, ⟨15, true, (116447/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 75, 87, 97, 12, 80, 28], ⟨567, true, (133921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [56, 70, 13, 20, 18, 39], ⟨137, false, (54147/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [57, 71, 14, 21, 9, 72], ⟨157, true, (196273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [58, 72, 15, 22, 94, 30], ⟨578, true, (54507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 73, 16, 23, 93, 34, 65], ⟨179, true, (132781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [59, 73, 95, 40, 19, 14, 34], ⟨469, true, (86517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 74, 96, 41, 30, 11, 66], ⟨678, true, (49489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 75, 97, 42, 93, 74, 2], ⟨679, true, (31967/250000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (31967/250000)⟩, ⟨678, true, (49489/500000)⟩, ⟨469, true, (86517/500000)⟩, ⟨179, true, (132781/1000000)⟩, ⟨578, true, (54507/500000)⟩, ⟨157, true, (196273/1000000)⟩, ⟨137, false, (54147/125000)⟩, ⟨567, true, (133921/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [60, 31, 100, 102, 21, 99], ⟨68, true, (68551/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [61, 32, 101, 103, 65, 50], ⟨346, false, (668007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [62, 33, 102, 104, 65, 84], ⟨356, false, (622401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [63, 34, 103, 105, 61, 76], ⟨568, false, (125381/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 34, 3, 102, 111, 23, 96], ⟨236, true, (130531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 44, 92, 95, 97, 84, 46], ⟨368, true, (49381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 18, 92, 95, 98, 85, 47], ⟨378, true, (2373/25000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [18, 78, 91, 96, 92, 44, 17], ⟨179, true, (143941/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (143941/1000000)⟩, ⟨378, true, (2373/25000)⟩, ⟨368, true, (49381/500000)⟩, ⟨236, true, (130531/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨346, false, (668007/1000000)⟩, ⟨68, true, (68551/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 20, 37, 88, 24, 80, 77], ⟨579, true, (31321/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [56, 42, 84, 89, 28, 100, 94], ⟨127, true, (32961/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [57, 43, 85, 90, 5, 100, 93], ⟨267, true, (59629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 44, 86, 91, 87, 50, 21], ⟨167, true, (104881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 19, 20, 89, 91, 85, 82], ⟨478, true, (15099/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 4, 88, 90, 120, 39, 117], ⟨27, true, (18/125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [58, 82, 18, 19, 107, 33, 106], ⟨237, true, (35269/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 83, 19, 20, 24, 91, 9], ⟨367, true, (123789/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (123789/1000000)⟩, ⟨237, true, (35269/250000)⟩, ⟨27, true, (18/125)⟩, ⟨478, true, (15099/125000)⟩, ⟨167, true, (104881/1000000)⟩, ⟨267, true, (59629/500000)⟩, ⟨127, true, (32961/100000)⟩, ⟨579, true, (31321/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (123789/1000000)⟩, ⟨237, true, (35269/250000)⟩, ⟨27, true, (18/125)⟩, ⟨478, true, (15099/125000)⟩, ⟨167, true, (104881/1000000)⟩, ⟨267, true, (59629/500000)⟩, ⟨127, true, (32961/100000)⟩, ⟨579, true, (31321/250000)⟩, ⟨179, true, (143941/1000000)⟩, ⟨378, true, (2373/25000)⟩, ⟨236, true, (130531/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨346, false, (668007/1000000)⟩, ⟨679, true, (31967/250000)⟩, ⟨678, true, (49489/500000)⟩, ⟨469, true, (86517/500000)⟩, ⟨578, true, (54507/500000)⟩, ⟨137, false, (54147/125000)⟩, ⟨567, true, (133921/1000000)⟩, ⟨169, true, (2959/25000)⟩, ⟨45, true, (92589/250000)⟩, ⟨13, true, (163233/500000)⟩, ⟨78, true, (26919/200000)⟩, ⟨358, true, (49107/500000)⟩, ⟨59, true, (54073/500000)⟩, ⟨38, true, (24339/250000)⟩, ⟨36, true, (70233/500000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 26, 40, 41, 48, 51, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 103, 104, 105, 107, 108, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 15, 17, 19, 75, 27, 26], ⟨37, true, (49763/250000)⟩⟩, ⟨.polynomial 42, [67, 33], ⟨249, true, (398387/1000000)⟩⟩, ⟨.polynomial 43, [71, 2], ⟨35, true, (723639/1000000)⟩⟩, ⟨.polynomial 44, [72, 18], ⟨58, true, (174707/250000)⟩⟩, ⟨.polynomial 45, [54, 8], ⟨124, true, (704731/1000000)⟩⟩, ⟨.polynomial 46, [4, 78, 64], ⟨34, true, (96263/250000)⟩⟩, ⟨.polynomial 0, [50, 5, 62], ⟨57, false, (583839/1000000)⟩⟩, ⟨.polynomial 47, [80, 30, 10], ⟨48, true, (348387/1000000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (348387/1000000)⟩, ⟨57, false, (583839/1000000)⟩, ⟨34, true, (96263/250000)⟩, ⟨124, true, (704731/1000000)⟩, ⟨58, true, (174707/250000)⟩, ⟨35, true, (723639/1000000)⟩, ⟨249, true, (398387/1000000)⟩, ⟨37, true, (49763/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [82, 76, 24], ⟨49, true, (179517/500000)⟩⟩, ⟨.polynomial 49, [81, 78, 28], ⟨57, true, (319921/1000000)⟩⟩, ⟨.polynomial 50, [81, 79, 14], ⟨17, true, (290881/1000000)⟩⟩, ⟨.polynomial 51, [80, 79, 25], ⟨79, true, (78467/250000)⟩⟩, ⟨.polynomial 52, [13, 76, 68], ⟨235, true, (81769/250000)⟩⟩, ⟨.polynomial 53, [23, 76, 68], ⟨123, true, (316531/1000000)⟩⟩, ⟨.polynomial 54, [79, 19, 64], ⟨246, true, (152629/500000)⟩⟩, ⟨.polynomial 55, [78, 77, 35], ⟨129, true, (7609/25000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (7609/25000)⟩, ⟨246, true, (152629/500000)⟩, ⟨123, true, (316531/1000000)⟩, ⟨235, true, (81769/250000)⟩, ⟨79, true, (78467/250000)⟩, ⟨17, true, (290881/1000000)⟩, ⟨57, true, (319921/1000000)⟩, ⟨49, true, (179517/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [72, 70, 23], ⟨359, true, (77821/250000)⟩⟩, ⟨.polynomial 57, [67, 20, 32], ⟨468, true, (31277/100000)⟩⟩, ⟨.polynomial 3, [12, 90, 15, 92, 59], ⟨36, true, (74909/500000)⟩⟩, ⟨.polynomial 4, [16, 89, 41, 44, 61], ⟨15, true, (122667/1000000)⟩⟩, ⟨.polynomial 5, [94, 16, 12, 92, 61], ⟨68, true, (14151/100000)⟩⟩, ⟨.polynomial 6, [100, 45, 18, 88, 58], ⟨38, true, (25417/250000)⟩⟩, ⟨.polynomial 7, [8, 80, 89, 82, 60], ⟨138, true, (2327/20000)⟩⟩, ⟨.polynomial 10, [20, 72, 3, 6, 53], ⟨59, true, (120429/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (120429/1000000)⟩, ⟨138, true, (2327/20000)⟩, ⟨38, true, (25417/250000)⟩, ⟨68, true, (14151/100000)⟩, ⟨15, true, (122667/1000000)⟩, ⟨36, true, (74909/500000)⟩, ⟨468, true, (31277/100000)⟩, ⟨359, true, (77821/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [14, 7, 0, 80, 68], ⟨579, true, (126483/1000000)⟩⟩, ⟨.polynomial 11, [20, 80, 88, 85, 61], ⟨146, true, (171357/1000000)⟩⟩, ⟨.polynomial 14, [21, 75, 10, 79, 59], ⟨149, true, (125811/1000000)⟩⟩, ⟨.polynomial 16, [5, 79, 23, 85, 67], ⟨358, true, (99349/1000000)⟩⟩, ⟨.polynomial 18, [76, 25, 37, 8, 5, 18, 67], ⟨137, true, (66281/500000)⟩⟩, ⟨.polynomial 59, [26, 13, 12, 107, 5, 15, 71], ⟨125, true, (68699/200000)⟩⟩, ⟨.polynomial 19, [27, 92, 13, 107, 6, 40, 72], ⟨256, true, (133861/1000000)⟩⟩, ⟨.polynomial 20, [104, 14, 19, 92, 22, 87, 75], ⟨479, true, (57823/500000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (57823/500000)⟩, ⟨256, true, (133861/1000000)⟩, ⟨125, true, (68699/200000)⟩, ⟨137, true, (66281/500000)⟩, ⟨358, true, (99349/1000000)⟩, ⟨149, true, (125811/1000000)⟩, ⟨146, true, (171357/1000000)⟩, ⟨579, true, (126483/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [101, 4, 47, 29, 11, 88, 44], ⟨78, true, (75533/500000)⟩⟩, ⟨.polynomial 22, [54, 88, 105, 93, 107, 90, 76], ⟨456, true, (24553/125000)⟩⟩, ⟨.polynomial 24, [106, 5, 103, 91, 24, 89, 77], ⟨567, true, (68281/500000)⟩⟩, ⟨.polynomial 61, [56, 44, 87, 34, 27, 91, 74], ⟨347, true, (49107/500000)⟩⟩, ⟨.polynomial 62, [6, 90, 85, 37, 20, 92, 54], ⟨259, true, (84689/500000)⟩⟩, ⟨.polynomial 63, [34, 57, 20, 108, 13, 92, 79], ⟨156, true, (150397/1000000)⟩⟩, ⟨.polynomial 29, [115, 110, 7], ⟨25, true, (319861/1000000)⟩⟩, ⟨.polynomial 64, [38, 112, 3], ⟨34, true, (195133/500000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (195133/500000)⟩, ⟨25, true, (319861/1000000)⟩, ⟨156, true, (150397/1000000)⟩, ⟨259, true, (84689/500000)⟩, ⟨347, true, (49107/500000)⟩, ⟨567, true, (68281/500000)⟩, ⟨456, true, (24553/125000)⟩, ⟨78, true, (75533/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [21, 111, 95], ⟨13, true, (167909/500000)⟩⟩, ⟨.polynomial 31, [115, 113, 7], ⟨45, true, (47803/125000)⟩⟩, ⟨.polynomial 32, [116, 113, 16], ⟨14, true, (357357/1000000)⟩⟩, ⟨.polynomial 35, [115, 112, 8], ⟨57, true, (161281/500000)⟩⟩, ⟨.polynomial 65, [13, 107, 6], ⟨125, true, (188629/500000)⟩⟩, ⟨.polynomial 38, [9, 99, 13], ⟨349, true, (15343/50000)⟩⟩, ⟨.polynomial 39, [102, 100, 21], ⟨359, true, (312483/1000000)⟩⟩, ⟨.polynomial 66, [36, 40], ⟨15, true, (124871/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (124871/1000000)⟩, ⟨359, true, (312483/1000000)⟩, ⟨349, true, (15343/50000)⟩, ⟨125, true, (188629/500000)⟩, ⟨57, true, (161281/500000)⟩, ⟨14, true, (357357/1000000)⟩, ⟨45, true, (47803/125000)⟩, ⟨13, true, (167909/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨15, true, (124871/1000000)⟩, ⟨359, true, (312483/1000000)⟩, ⟨349, true, (15343/50000)⟩, ⟨125, true, (188629/500000)⟩, ⟨57, true, (161281/500000)⟩, ⟨14, true, (357357/1000000)⟩, ⟨45, true, (47803/125000)⟩, ⟨13, true, (167909/500000)⟩, ⟨34, true, (195133/500000)⟩, ⟨25, true, (319861/1000000)⟩, ⟨259, true, (84689/500000)⟩, ⟨347, true, (49107/500000)⟩, ⟨456, true, (24553/125000)⟩, ⟨78, true, (75533/500000)⟩, ⟨479, true, (57823/500000)⟩, ⟨256, true, (133861/1000000)⟩, ⟨358, true, (99349/1000000)⟩, ⟨149, true, (125811/1000000)⟩, ⟨146, true, (171357/1000000)⟩, ⟨579, true, (126483/1000000)⟩, ⟨59, true, (120429/1000000)⟩, ⟨138, true, (2327/20000)⟩, ⟨38, true, (25417/250000)⟩, ⟨36, true, (74909/500000)⟩, ⟨468, true, (31277/100000)⟩, ⟨129, true, (7609/25000)⟩, ⟨246, true, (152629/500000)⟩, ⟨123, true, (316531/1000000)⟩, ⟨235, true, (81769/250000)⟩, ⟨79, true, (78467/250000)⟩, ⟨57, false, (583839/1000000)⟩, ⟨124, true, (704731/1000000)⟩, ⟨58, true, (174707/250000)⟩, ⟨35, true, (723639/1000000)⟩, ⟨249, true, (398387/1000000)⟩, ⟨37, true, (49763/250000)⟩, ⟨367, true, (123789/1000000)⟩, ⟨237, true, (35269/250000)⟩, ⟨27, true, (18/125)⟩, ⟨267, true, (59629/500000)⟩, ⟨127, true, (32961/100000)⟩, ⟨179, true, (143941/1000000)⟩, ⟨378, true, (2373/25000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨346, false, (668007/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 41, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 57, 59, 60, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 82, 89, 38, 5, 31], ⟨147, true, (145491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [65, 16, 89, 93, 66, 54], ⟨246, false, (296209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 17, 90, 94, 88, 27, 69], ⟨169, true, (60909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 82, 87, 95, 36, 31, 4], ⟨356, true, (193783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 83, 88, 96, 8, 85, 23], ⟨567, true, (139389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 79, 9, 40, 67], ⟨37, false, (460329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [68, 80, 10, 41, 13, 54], ⟨137, false, (424673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 81, 11, 42, 7, 82], ⟨157, true, (201551/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (201551/1000000)⟩, ⟨137, false, (424673/1000000)⟩, ⟨37, false, (460329/1000000)⟩, ⟨567, true, (139389/1000000)⟩, ⟨356, true, (193783/500000)⟩, ⟨169, true, (60909/500000)⟩, ⟨246, false, (296209/500000)⟩, ⟨147, true, (145491/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [70, 82, 12, 43, 40, 24], ⟨578, true, (55393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 82, 96, 32, 22, 51, 75], ⟨678, true, (101499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 83, 97, 33, 39, 82, 51], ⟨679, true, (135923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 23, 99, 101, 19, 44], ⟨36, true, (75261/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [42, 7, 97, 100, 105, 40, 49], ⟨236, true, (17243/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 86, 93, 0, 47, 15, 30], ⟨469, true, (23761/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [68, 87, 94, 1, 24, 15, 81], ⟨569, true, (67461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 33, 95, 41, 98, 91, 36], ⟨368, true, (25291/250000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (25291/250000)⟩, ⟨569, true, (67461/500000)⟩, ⟨469, true, (23761/125000)⟩, ⟨236, true, (17243/125000)⟩, ⟨36, true, (75261/500000)⟩, ⟨679, true, (135923/1000000)⟩, ⟨678, true, (101499/1000000)⟩, ⟨578, true, (55393/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 15, 56, 98, 99, 92, 37], ⟨378, true, (95487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [15, 85, 56, 99, 42, 34, 14], ⟨179, true, (151277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [63, 86, 54, 29, 19, 87, 3], ⟨579, true, (3243/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 33, 91, 30, 46, 50, 44], ⟨127, true, (176333/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [69, 34, 92, 31, 7, 46, 99], ⟨267, true, (62087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 35, 93, 32, 94, 39, 18], ⟨167, true, (105647/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 17, 58, 96, 98, 92, 46], ⟨478, true, (62919/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [70, 4, 95, 97, 116, 32, 114], ⟨27, true, (7271/50000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (7271/50000)⟩, ⟨478, true, (62919/500000)⟩, ⟨167, true, (105647/1000000)⟩, ⟨267, true, (62087/500000)⟩, ⟨127, true, (176333/500000)⟩, ⟨579, true, (3243/25000)⟩, ⟨179, true, (151277/1000000)⟩, ⟨378, true, (95487/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (7271/50000)⟩, ⟨478, true, (62919/500000)⟩, ⟨167, true, (105647/1000000)⟩, ⟨267, true, (62087/500000)⟩, ⟨127, true, (176333/500000)⟩, ⟨579, true, (3243/25000)⟩, ⟨179, true, (151277/1000000)⟩, ⟨378, true, (95487/1000000)⟩, ⟨368, true, (25291/250000)⟩, ⟨469, true, (23761/125000)⟩, ⟨236, true, (17243/125000)⟩, ⟨36, true, (75261/500000)⟩, ⟨679, true, (135923/1000000)⟩, ⟨678, true, (101499/1000000)⟩, ⟨578, true, (55393/500000)⟩, ⟨157, true, (201551/1000000)⟩, ⟨137, false, (424673/1000000)⟩, ⟨37, false, (460329/1000000)⟩, ⟨567, true, (139389/1000000)⟩, ⟨356, true, (193783/500000)⟩, ⟨169, true, (60909/500000)⟩, ⟨125, true, (188629/500000)⟩, ⟨45, true, (47803/125000)⟩, ⟨347, true, (49107/500000)⟩, ⟨78, true, (75533/500000)⟩, ⟨358, true, (99349/1000000)⟩, ⟨59, true, (120429/1000000)⟩, ⟨38, true, (25417/250000)⟩, ⟨123, true, (316531/1000000)⟩, ⟨235, true, (81769/250000)⟩, ⟨124, true, (704731/1000000)⟩, ⟨35, true, (723639/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨346, false, (668007/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 30, 35, 37, 40, 44, 46, 51, 52, 55, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [35, 55, 14, 15, 29, 28, 72], ⟨237, true, (4669/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 56, 15, 16, 20, 63, 9], ⟨367, true, (64101/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 15, 16, 20, 33, 13, 29], ⟨37, true, (211001/1000000)⟩⟩, ⟨.polynomial 42, [33, 42], ⟨249, true, (101137/250000)⟩⟩, ⟨.polynomial 43, [78, 2], ⟨35, true, (182013/250000)⟩⟩, ⟨.polynomial 44, [79, 18], ⟨58, true, (701349/1000000)⟩⟩, ⟨.polynomial 45, [63, 8], ⟨124, true, (705497/1000000)⟩⟩, ⟨.polynomial 46, [4, 85, 30], ⟨34, true, (80443/200000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (80443/200000)⟩, ⟨124, true, (705497/1000000)⟩, ⟨58, true, (701349/1000000)⟩, ⟨35, true, (182013/250000)⟩, ⟨249, true, (101137/250000)⟩, ⟨37, true, (211001/1000000)⟩, ⟨367, true, (64101/500000)⟩, ⟨237, true, (4669/31250)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [59, 5, 71], ⟨57, false, (57189/100000)⟩⟩, ⟨.polynomial 67, [20, 85, 71], ⟨13, true, (168261/500000)⟩⟩, ⟨.polynomial 47, [88, 34, 11], ⟨48, true, (23119/62500)⟩⟩, ⟨.polynomial 48, [90, 84, 20], ⟨49, true, (47011/125000)⟩⟩, ⟨.polynomial 49, [89, 86, 30], ⟨57, true, (325389/1000000)⟩⟩, ⟨.polynomial 51, [87, 86, 25], ⟨79, true, (321923/1000000)⟩⟩, ⟨.polynomial 52, [13, 84, 77], ⟨235, true, (20963/62500)⟩⟩, ⟨.polynomial 53, [25, 84, 77], ⟨123, true, (40493/125000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (40493/125000)⟩, ⟨235, true, (20963/62500)⟩, ⟨79, true, (321923/1000000)⟩, ⟨57, true, (325389/1000000)⟩, ⟨49, true, (47011/125000)⟩, ⟨48, true, (23119/62500)⟩, ⟨13, true, (168261/500000)⟩, ⟨57, false, (57189/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [87, 19, 73], ⟨246, true, (155087/500000)⟩⟩, ⟨.polynomial 55, [86, 85, 37], ⟨129, true, (153909/500000)⟩⟩, ⟨.polynomial 56, [81, 79, 23], ⟨359, true, (7893/25000)⟩⟩, ⟨.polynomial 57, [76, 20, 32], ⟨468, true, (320337/1000000)⟩⟩, ⟨.polynomial 3, [12, 97, 15, 99, 68], ⟨36, true, (152733/1000000)⟩⟩, ⟨.polynomial 4, [16, 96, 11, 47, 70], ⟨15, true, (129399/1000000)⟩⟩, ⟨.polynomial 5, [101, 16, 11, 99, 70], ⟨68, true, (144759/1000000)⟩⟩, ⟨.polynomial 6, [105, 48, 18, 95, 67], ⟨38, true, (51177/500000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (51177/500000)⟩, ⟨68, true, (144759/1000000)⟩, ⟨15, true, (129399/1000000)⟩, ⟨36, true, (152733/1000000)⟩, ⟨468, true, (320337/1000000)⟩, ⟨359, true, (7893/25000)⟩, ⟨129, true, (153909/500000)⟩, ⟨246, true, (155087/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [8, 89, 96, 90, 69], ⟨138, true, (117401/1000000)⟩⟩, ⟨.polynomial 9, [3, 88, 12, 89, 76], ⟨157, true, (101841/500000)⟩⟩, ⟨.polynomial 10, [21, 82, 4, 7, 63], ⟨59, true, (24789/200000)⟩⟩, ⟨.polynomial 11, [20, 89, 96, 93, 70], ⟨146, true, (34293/200000)⟩⟩, ⟨.polynomial 14, [21, 84, 10, 88, 68], ⟨149, true, (126427/1000000)⟩⟩, ⟨.polynomial 15, [16, 90, 15, 92, 46], ⟨579, true, (16347/125000)⟩⟩, ⟨.polynomial 16, [6, 89, 24, 95, 77], ⟨358, true, (99747/1000000)⟩⟩, ⟨.polynomial 19, [26, 99, 12, 112, 4, 41, 80], ⟨256, true, (34123/250000)⟩⟩]
def state21 : List Endpoint := [⟨256, true, (34123/250000)⟩, ⟨358, true, (99747/1000000)⟩, ⟨579, true, (16347/125000)⟩, ⟨149, true, (126427/1000000)⟩, ⟨146, true, (34293/200000)⟩, ⟨59, true, (24789/200000)⟩, ⟨157, true, (101841/500000)⟩, ⟨138, true, (117401/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [110, 13, 18, 99, 20, 95, 83], ⟨479, true, (119069/1000000)⟩⟩, ⟨.polynomial 60, [107, 2, 46, 28, 10, 96, 66], ⟨78, true, (77631/500000)⟩⟩, ⟨.polynomial 22, [56, 96, 111, 100, 113, 98, 84], ⟨456, true, (99067/500000)⟩⟩, ⟨.polynomial 61, [57, 42, 94, 32, 24, 98, 81], ⟨347, true, (103321/1000000)⟩⟩, ⟨.polynomial 62, [57, 97, 92, 35, 18, 99, 52], ⟨259, true, (36549/200000)⟩⟩, ⟨.polynomial 29, [118, 114, 5], ⟨25, true, (80623/250000)⟩⟩, ⟨.polynomial 64, [35, 116, 2], ⟨34, true, (203661/500000)⟩⟩, ⟨.polynomial 68, [90, 26, 102], ⟨37, false, (228751/500000)⟩⟩]
def state22 : List Endpoint := [⟨37, false, (228751/500000)⟩, ⟨34, true, (203661/500000)⟩, ⟨25, true, (80623/250000)⟩, ⟨259, true, (36549/200000)⟩, ⟨347, true, (103321/1000000)⟩, ⟨456, true, (99067/500000)⟩, ⟨78, true, (77631/500000)⟩, ⟨479, true, (119069/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨37, false, (228751/500000)⟩, ⟨34, true, (203661/500000)⟩, ⟨25, true, (80623/250000)⟩, ⟨259, true, (36549/200000)⟩, ⟨347, true, (103321/1000000)⟩, ⟨456, true, (99067/500000)⟩, ⟨78, true, (77631/500000)⟩, ⟨479, true, (119069/1000000)⟩, ⟨256, true, (34123/250000)⟩, ⟨358, true, (99747/1000000)⟩, ⟨579, true, (16347/125000)⟩, ⟨149, true, (126427/1000000)⟩, ⟨146, true, (34293/200000)⟩, ⟨59, true, (24789/200000)⟩, ⟨157, true, (101841/500000)⟩, ⟨138, true, (117401/1000000)⟩, ⟨38, true, (51177/500000)⟩, ⟨36, true, (152733/1000000)⟩, ⟨468, true, (320337/1000000)⟩, ⟨129, true, (153909/500000)⟩, ⟨246, true, (155087/500000)⟩, ⟨123, true, (40493/125000)⟩, ⟨235, true, (20963/62500)⟩, ⟨79, true, (321923/1000000)⟩, ⟨57, true, (325389/1000000)⟩, ⟨57, false, (57189/100000)⟩, ⟨124, true, (705497/1000000)⟩, ⟨58, true, (701349/1000000)⟩, ⟨35, true, (182013/250000)⟩, ⟨249, true, (101137/250000)⟩, ⟨37, true, (211001/1000000)⟩, ⟨367, true, (64101/500000)⟩, ⟨237, true, (4669/31250)⟩, ⟨27, true, (7271/50000)⟩, ⟨267, true, (62087/500000)⟩, ⟨127, true, (176333/500000)⟩, ⟨179, true, (151277/1000000)⟩, ⟨378, true, (95487/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨346, false, (668007/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [85, 83, 5], ⟨45, true, (192067/500000)⟩⟩, ⟨.polynomial 32, [86, 83, 13], ⟨14, true, (71493/200000)⟩⟩, ⟨.polynomial 38, [6, 69, 9], ⟨349, true, (31539/100000)⟩⟩, ⟨.polynomial 39, [72, 70, 13], ⟨359, true, (39597/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 81, 88, 37, 2, 30], ⟨147, true, (145611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [64, 13, 88, 92, 65, 53], ⟨246, false, (592383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [65, 14, 89, 93, 87, 25, 68], ⟨169, true, (122289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 81, 86, 94, 35, 29, 3], ⟨356, true, (24537/62500)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (24537/62500)⟩, ⟨169, true, (122289/1000000)⟩, ⟨246, false, (592383/1000000)⟩, ⟨147, true, (145611/1000000)⟩, ⟨359, true, (39597/125000)⟩, ⟨349, true, (31539/100000)⟩, ⟨14, true, (71493/200000)⟩, ⟨45, true, (192067/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 82, 87, 95, 32, 84, 18], ⟨567, true, (28129/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 78, 33, 39, 36, 18], ⟨578, true, (111523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 78, 92, 27, 16, 47, 71], ⟨678, true, (51087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 79, 93, 28, 34, 78, 47], ⟨679, true, (69499/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 17, 95, 97, 13, 40], ⟨36, true, (153423/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 4, 93, 96, 101, 35, 45], ⟨236, true, (141593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 82, 89, 0, 43, 11, 25], ⟨469, true, (192611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 90, 1, 18, 11, 77], ⟨569, true, (8589/62500)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (8589/62500)⟩, ⟨469, true, (192611/1000000)⟩, ⟨236, true, (141593/1000000)⟩, ⟨36, true, (153423/1000000)⟩, ⟨679, true, (69499/500000)⟩, ⟨678, true, (51087/500000)⟩, ⟨578, true, (111523/1000000)⟩, ⟨567, true, (28129/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 28, 91, 36, 94, 87, 31], ⟨368, true, (101669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 12, 52, 94, 95, 88, 32], ⟨378, true, (95599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [12, 81, 52, 95, 37, 29, 11], ⟨179, true, (152283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [59, 82, 50, 23, 15, 83, 3], ⟨579, true, (5241/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 27, 87, 24, 41, 46, 39], ⟨127, true, (89113/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 28, 88, 25, 7, 41, 95], ⟨267, true, (125481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 29, 89, 26, 90, 34, 15], ⟨167, true, (21181/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [62, 14, 54, 92, 94, 88, 41], ⟨478, true, (126969/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (126969/1000000)⟩, ⟨167, true, (21181/200000)⟩, ⟨267, true, (125481/1000000)⟩, ⟨127, true, (89113/250000)⟩, ⟨579, true, (5241/40000)⟩, ⟨179, true, (152283/1000000)⟩, ⟨378, true, (95599/1000000)⟩, ⟨368, true, (101669/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (126969/1000000)⟩, ⟨167, true, (21181/200000)⟩, ⟨267, true, (125481/1000000)⟩, ⟨127, true, (89113/250000)⟩, ⟨579, true, (5241/40000)⟩, ⟨179, true, (152283/1000000)⟩, ⟨378, true, (95599/1000000)⟩, ⟨368, true, (101669/1000000)⟩, ⟨469, true, (192611/1000000)⟩, ⟨236, true, (141593/1000000)⟩, ⟨36, true, (153423/1000000)⟩, ⟨679, true, (69499/500000)⟩, ⟨678, true, (51087/500000)⟩, ⟨578, true, (111523/1000000)⟩, ⟨567, true, (28129/200000)⟩, ⟨356, true, (24537/62500)⟩, ⟨169, true, (122289/1000000)⟩, ⟨45, true, (192067/500000)⟩, ⟨37, false, (228751/500000)⟩, ⟨25, true, (80623/250000)⟩, ⟨78, true, (77631/500000)⟩, ⟨358, true, (99747/1000000)⟩, ⟨59, true, (24789/200000)⟩, ⟨157, true, (101841/500000)⟩, ⟨38, true, (51177/500000)⟩, ⟨123, true, (40493/125000)⟩, ⟨235, true, (20963/62500)⟩, ⟨124, true, (705497/1000000)⟩, ⟨35, true, (182013/250000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 26, 30, 33, 37, 38, 40, 45, 46, 50, 52, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [32, 4, 56, 58, 77, 19, 75], ⟨27, true, (72877/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [32, 52, 14, 24, 27, 26, 68], ⟨237, true, (151549/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 53, 15, 25, 17, 59, 9], ⟨367, true, (25783/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 15, 16, 17, 31, 13, 27], ⟨37, true, (26677/125000)⟩⟩, ⟨.polynomial 42, [31, 39], ⟨249, true, (404987/1000000)⟩⟩, ⟨.polynomial 43, [74, 2], ⟨35, true, (145753/200000)⟩⟩, ⟨.polynomial 44, [75, 18], ⟨58, true, (87753/125000)⟩⟩, ⟨.polynomial 45, [60, 8], ⟨124, true, (141151/200000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (141151/200000)⟩, ⟨58, true, (87753/125000)⟩, ⟨35, true, (145753/200000)⟩, ⟨249, true, (404987/1000000)⟩, ⟨37, true, (26677/125000)⟩, ⟨367, true, (25783/200000)⟩, ⟨237, true, (151549/1000000)⟩, ⟨27, true, (72877/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [55, 4, 66], ⟨57, false, (22779/40000)⟩⟩, ⟨.polynomial 67, [19, 80, 66], ⟨13, true, (339423/1000000)⟩⟩, ⟨.polynomial 47, [83, 30, 10], ⟨48, true, (375231/1000000)⟩⟩, ⟨.polynomial 48, [85, 79, 19], ⟨49, true, (378611/1000000)⟩⟩, ⟨.polynomial 49, [84, 81, 26], ⟨57, true, (65329/200000)⟩⟩, ⟨.polynomial 51, [82, 81, 24], ⟨79, true, (162499/500000)⟩⟩, ⟨.polynomial 52, [12, 79, 72], ⟨235, true, (337549/1000000)⟩⟩, ⟨.polynomial 53, [24, 79, 72], ⟨123, true, (327593/1000000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (327593/1000000)⟩, ⟨235, true, (337549/1000000)⟩, ⟨79, true, (162499/500000)⟩, ⟨57, true, (65329/200000)⟩, ⟨49, true, (378611/1000000)⟩, ⟨48, true, (375231/1000000)⟩, ⟨13, true, (339423/1000000)⟩, ⟨57, false, (22779/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [82, 18, 69], ⟨246, true, (311481/1000000)⟩⟩, ⟨.polynomial 55, [81, 80, 33], ⟨129, true, (308289/1000000)⟩⟩, ⟨.polynomial 56, [76, 74, 22], ⟨359, true, (12681/40000)⟩⟩, ⟨.polynomial 57, [72, 19, 31], ⟨468, true, (322143/1000000)⟩⟩, ⟨.polynomial 4, [14, 90, 10, 42, 65], ⟨15, true, (131323/1000000)⟩⟩, ⟨.polynomial 69, [15, 90, 17, 93, 12], ⟨36, true, (30773/200000)⟩⟩, ⟨.polynomial 5, [96, 15, 11, 94, 66], ⟨68, true, (14557/100000)⟩⟩, ⟨.polynomial 6, [100, 44, 17, 90, 63], ⟨38, true, (102491/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (102491/1000000)⟩, ⟨68, true, (14557/100000)⟩, ⟨36, true, (30773/200000)⟩, ⟨15, true, (131323/1000000)⟩, ⟨468, true, (322143/1000000)⟩, ⟨359, true, (12681/40000)⟩, ⟨129, true, (308289/1000000)⟩, ⟨246, true, (311481/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 7, [8, 84, 91, 85, 65], ⟨138, true, (58959/500000)⟩⟩, ⟨.polynomial 9, [4, 83, 12, 84, 72], ⟨157, true, (10231/50000)⟩⟩, ⟨.polynomial 10, [20, 78, 5, 7, 59], ⟨59, true, (12491/100000)⟩⟩, ⟨.polynomial 11, [19, 84, 91, 88, 66], ⟨146, true, (85751/500000)⟩⟩, ⟨.polynomial 14, [20, 80, 10, 83, 64], ⟨149, true, (1977/15625)⟩⟩, ⟨.polynomial 15, [16, 85, 15, 87, 47], ⟨579, true, (8279/62500)⟩⟩, ⟨.polynomial 16, [6, 84, 23, 90, 73], ⟨358, true, (99847/1000000)⟩⟩, ⟨.polynomial 19, [25, 94, 12, 107, 4, 40, 76], ⟨256, true, (6871/50000)⟩⟩]
def state29 : List Endpoint := [⟨256, true, (6871/50000)⟩, ⟨358, true, (99847/1000000)⟩, ⟨579, true, (8279/62500)⟩, ⟨149, true, (1977/15625)⟩, ⟨146, true, (85751/500000)⟩, ⟨59, true, (12491/100000)⟩, ⟨157, true, (10231/50000)⟩, ⟨138, true, (58959/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [105, 13, 18, 94, 20, 90, 79], ⟨479, true, (119911/1000000)⟩⟩, ⟨.polynomial 60, [102, 2, 45, 27, 10, 91, 63], ⟨78, true, (31261/200000)⟩⟩, ⟨.polynomial 22, [51, 91, 106, 95, 108, 93, 80], ⟨456, true, (24797/125000)⟩⟩, ⟨.polynomial 61, [52, 41, 89, 31, 24, 93, 77], ⟨347, true, (52189/500000)⟩⟩, ⟨.polynomial 29, [112, 108, 4], ⟨25, true, (16171/50000)⟩⟩, ⟨.polynomial 64, [33, 110, 1], ⟨34, true, (205397/500000)⟩⟩, ⟨.polynomial 68, [85, 25, 96], ⟨37, false, (228123/500000)⟩⟩, ⟨.polynomial 31, [113, 111, 4], ⟨45, true, (48047/125000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (48047/125000)⟩, ⟨37, false, (228123/500000)⟩, ⟨34, true, (205397/500000)⟩, ⟨25, true, (16171/50000)⟩, ⟨347, true, (52189/500000)⟩, ⟨456, true, (24797/125000)⟩, ⟨78, true, (31261/200000)⟩, ⟨479, true, (119911/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [114, 111, 12], ⟨14, true, (178751/500000)⟩⟩, ⟨.polynomial 38, [5, 97, 8], ⟨349, true, (317289/1000000)⟩⟩, ⟨.polynomial 39, [100, 98, 12], ⟨359, true, (4976/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [93, 109, 116, 42, 2, 35], ⟨147, true, (145651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [93, 12, 116, 120, 94, 82], ⟨246, false, (592371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [94, 13, 117, 121, 115, 27, 97], ⟨169, true, (61177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [94, 109, 114, 122, 40, 31, 3], ⟨356, true, (98547/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [95, 110, 115, 123, 34, 112, 17], ⟨567, true, (35291/250000)⟩⟩]
def state31 : List Endpoint := [⟨567, true, (35291/250000)⟩, ⟨356, true, (98547/250000)⟩, ⟨169, true, (61177/500000)⟩, ⟨246, false, (592371/1000000)⟩, ⟨147, true, (145651/1000000)⟩, ⟨359, true, (4976/15625)⟩, ⟨349, true, (317289/1000000)⟩, ⟨14, true, (178751/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨567, true, (35291/250000)⟩, ⟨356, true, (98547/250000)⟩, ⟨169, true, (61177/500000)⟩, ⟨246, false, (592371/1000000)⟩, ⟨147, true, (145651/1000000)⟩, ⟨359, true, (4976/15625)⟩, ⟨349, true, (317289/1000000)⟩, ⟨45, true, (48047/125000)⟩, ⟨37, false, (228123/500000)⟩, ⟨34, true, (205397/500000)⟩, ⟨25, true, (16171/50000)⟩, ⟨347, true, (52189/500000)⟩, ⟨456, true, (24797/125000)⟩, ⟨78, true, (31261/200000)⟩, ⟨479, true, (119911/1000000)⟩, ⟨358, true, (99847/1000000)⟩, ⟨579, true, (8279/62500)⟩, ⟨149, true, (1977/15625)⟩, ⟨146, true, (85751/500000)⟩, ⟨59, true, (12491/100000)⟩, ⟨157, true, (10231/50000)⟩, ⟨138, true, (58959/500000)⟩, ⟨38, true, (102491/1000000)⟩, ⟨36, true, (30773/200000)⟩, ⟨468, true, (322143/1000000)⟩, ⟨129, true, (308289/1000000)⟩, ⟨246, true, (311481/1000000)⟩, ⟨123, true, (327593/1000000)⟩, ⟨235, true, (337549/1000000)⟩, ⟨79, true, (162499/500000)⟩, ⟨57, true, (65329/200000)⟩, ⟨57, false, (22779/40000)⟩, ⟨124, true, (141151/200000)⟩, ⟨58, true, (87753/125000)⟩, ⟨35, true, (145753/200000)⟩, ⟨249, true, (404987/1000000)⟩, ⟨37, true, (26677/125000)⟩, ⟨367, true, (25783/200000)⟩, ⟨237, true, (151549/1000000)⟩, ⟨267, true, (125481/1000000)⟩, ⟨127, true, (89113/250000)⟩, ⟨179, true, (152283/1000000)⟩, ⟨378, true, (95599/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨359, false, (366231/500000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 53, 54, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [61, 72, 30, 36, 33, 15], ⟨578, true, (4471/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 72, 86, 24, 14, 43, 66], ⟨678, true, (51169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 73, 87, 25, 31, 72, 43], ⟨679, true, (13977/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [61, 15, 89, 91, 12, 37], ⟨36, true, (153989/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [35, 4, 87, 90, 95, 32, 42], ⟨236, true, (71249/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [58, 76, 83, 0, 40, 11, 22], ⟨469, true, (96507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 24, 84, 32, 87, 80, 27], ⟨368, true, (10189/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 11, 47, 87, 88, 81, 28], ⟨378, true, (47827/500000)⟩⟩]
def state32 : List Endpoint := [⟨378, true, (47827/500000)⟩, ⟨368, true, (10189/100000)⟩, ⟨469, true, (96507/500000)⟩, ⟨236, true, (71249/500000)⟩, ⟨36, true, (153989/1000000)⟩, ⟨679, true, (13977/100000)⟩, ⟨678, true, (51169/500000)⟩, ⟨578, true, (4471/40000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [11, 75, 47, 88, 33, 25, 10], ⟨179, true, (152429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 23, 79, 20, 36, 41, 34], ⟨127, true, (357391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 24, 80, 21, 5, 36, 87], ⟨267, true, (6291/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 25, 81, 22, 82, 29, 13], ⟨167, true, (26489/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 12, 49, 84, 86, 80, 36], ⟨478, true, (63619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [59, 29, 83, 85, 104, 23, 102], ⟨27, true, (9117/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [59, 79, 13, 34, 42, 41, 95], ⟨237, true, (30471/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 80, 14, 35, 16, 86, 8], ⟨367, true, (129159/1000000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (129159/1000000)⟩, ⟨237, true, (30471/200000)⟩, ⟨27, true, (9117/62500)⟩, ⟨478, true, (63619/500000)⟩, ⟨167, true, (26489/250000)⟩, ⟨267, true, (6291/50000)⟩, ⟨127, true, (357391/1000000)⟩, ⟨179, true, (152429/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨367, true, (129159/1000000)⟩, ⟨237, true, (30471/200000)⟩, ⟨27, true, (9117/62500)⟩, ⟨478, true, (63619/500000)⟩, ⟨167, true, (26489/250000)⟩, ⟨267, true, (6291/50000)⟩, ⟨127, true, (357391/1000000)⟩, ⟨179, true, (152429/1000000)⟩, ⟨378, true, (47827/500000)⟩, ⟨469, true, (96507/500000)⟩, ⟨236, true, (71249/500000)⟩, ⟨36, true, (153989/1000000)⟩, ⟨679, true, (13977/100000)⟩, ⟨678, true, (51169/500000)⟩, ⟨578, true, (4471/40000)⟩, ⟨567, true, (35291/250000)⟩, ⟨169, true, (61177/500000)⟩, ⟨359, true, (4976/15625)⟩, ⟨45, true, (48047/125000)⟩, ⟨37, false, (228123/500000)⟩, ⟨78, true, (31261/200000)⟩, ⟨358, true, (99847/1000000)⟩, ⟨59, true, (12491/100000)⟩, ⟨38, true, (102491/1000000)⟩, ⟨124, true, (141151/200000)⟩, ⟨35, true, (145753/200000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 29, 31, 35, 38, 48, 50, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [26, 13, 14, 15, 25, 11, 23], ⟨37, true, (213907/1000000)⟩⟩, ⟨.polynomial 42, [25, 32], ⟨249, true, (81027/200000)⟩⟩, ⟨.polynomial 43, [67, 2], ⟨35, true, (729009/1000000)⟩⟩, ⟨.polynomial 44, [68, 16], ⟨58, true, (175547/250000)⟩⟩, ⟨.polynomial 45, [53, 8], ⟨124, true, (352903/500000)⟩⟩, ⟨.polynomial 0, [48, 4, 59], ⟨57, false, (71123/125000)⟩⟩, ⟨.polynomial 67, [17, 73, 59], ⟨13, true, (339989/1000000)⟩⟩, ⟨.polynomial 47, [76, 27, 10], ⟨48, true, (376543/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (376543/1000000)⟩, ⟨13, true, (339989/1000000)⟩, ⟨57, false, (71123/125000)⟩, ⟨124, true, (352903/500000)⟩, ⟨58, true, (175547/250000)⟩, ⟨35, true, (729009/1000000)⟩, ⟨249, true, (81027/200000)⟩, ⟨37, true, (213907/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [78, 72, 17], ⟨49, true, (189507/500000)⟩⟩, ⟨.polynomial 49, [77, 74, 24], ⟨57, true, (81791/250000)⟩⟩, ⟨.polynomial 51, [75, 74, 22], ⟨79, true, (32577/100000)⟩⟩, ⟨.polynomial 52, [12, 72, 65], ⟨235, true, (67671/200000)⟩⟩, ⟨.polynomial 53, [22, 72, 65], ⟨123, true, (164249/500000)⟩⟩, ⟨.polynomial 54, [75, 18, 62], ⟨246, true, (15591/50000)⟩⟩, ⟨.polynomial 55, [74, 73, 30], ⟨129, true, (154177/500000)⟩⟩, ⟨.polynomial 57, [64, 18, 28], ⟨468, true, (20161/62500)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (20161/62500)⟩, ⟨129, true, (154177/500000)⟩, ⟨246, true, (15591/50000)⟩, ⟨123, true, (164249/500000)⟩, ⟨235, true, (67671/200000)⟩, ⟨79, true, (32577/100000)⟩, ⟨57, true, (81791/250000)⟩, ⟨49, true, (189507/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [13, 82, 9, 38, 57], ⟨15, true, (65913/500000)⟩⟩, ⟨.polynomial 69, [14, 82, 16, 85, 11], ⟨36, true, (77059/500000)⟩⟩, ⟨.polynomial 5, [88, 14, 10, 86, 58], ⟨68, true, (145769/1000000)⟩⟩, ⟨.polynomial 6, [91, 40, 16, 82, 55], ⟨38, true, (51267/500000)⟩⟩, ⟨.polynomial 7, [7, 76, 83, 77, 57], ⟨138, true, (59023/500000)⟩⟩, ⟨.polynomial 9, [4, 75, 11, 76, 64], ⟨157, true, (12811/62500)⟩⟩, ⟨.polynomial 10, [19, 70, 5, 39, 51], ⟨59, true, (62667/500000)⟩⟩, ⟨.polynomial 11, [18, 76, 83, 80, 58], ⟨146, true, (171509/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (171509/1000000)⟩, ⟨59, true, (62667/500000)⟩, ⟨157, true, (12811/62500)⟩, ⟨138, true, (59023/500000)⟩, ⟨38, true, (51267/500000)⟩, ⟨68, true, (145769/1000000)⟩, ⟨36, true, (77059/500000)⟩, ⟨15, true, (65913/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [19, 72, 9, 75, 56], ⟨149, true, (7909/62500)⟩⟩, ⟨.polynomial 15, [15, 77, 14, 79, 44], ⟨579, true, (33273/250000)⟩⟩, ⟨.polynomial 16, [6, 76, 22, 82, 65], ⟨358, true, (99873/1000000)⟩⟩, ⟨.polynomial 19, [24, 86, 44, 98, 4, 37, 68], ⟨256, true, (68907/500000)⟩⟩, ⟨.polynomial 20, [97, 45, 17, 86, 19, 82, 71], ⟨479, true, (15027/125000)⟩⟩, ⟨.polynomial 60, [94, 2, 42, 26, 10, 83, 56], ⟨78, true, (156571/1000000)⟩⟩, ⟨.polynomial 22, [48, 83, 98, 87, 100, 85, 72], ⟨456, true, (19841/100000)⟩⟩, ⟨.polynomial 61, [49, 39, 81, 30, 23, 85, 69], ⟨347, true, (5231/50000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (5231/50000)⟩, ⟨456, true, (19841/100000)⟩, ⟨78, true, (156571/1000000)⟩, ⟨479, true, (15027/125000)⟩, ⟨256, true, (68907/500000)⟩, ⟨358, true, (99873/1000000)⟩, ⟨579, true, (33273/250000)⟩, ⟨149, true, (7909/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [31, 101, 0], ⟨34, true, (411527/1000000)⟩⟩, ⟨.polynomial 68, [76, 23, 87], ⟨37, false, (455727/1000000)⟩⟩, ⟨.polynomial 31, [104, 102, 3], ⟨45, true, (38441/100000)⟩⟩, ⟨.polynomial 32, [105, 102, 11], ⟨14, true, (357509/1000000)⟩⟩, ⟨.polynomial 38, [4, 88, 7], ⟨349, true, (79459/250000)⟩⟩, ⟨.polynomial 39, [91, 89, 11], ⟨359, true, (79773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 100, 107, 40, 2, 33], ⟨147, true, (145659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [84, 11, 107, 110, 85, 73], ⟨246, false, (296183/500000)⟩⟩]
def state38 : List Endpoint := [⟨246, false, (296183/500000)⟩, ⟨147, true, (145659/1000000)⟩, ⟨359, true, (79773/250000)⟩, ⟨349, true, (79459/250000)⟩, ⟨14, true, (357509/1000000)⟩, ⟨45, true, (38441/100000)⟩, ⟨37, false, (455727/1000000)⟩, ⟨34, true, (411527/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [85, 12, 108, 111, 106, 25, 88], ⟨169, true, (122363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 100, 105, 112, 38, 29, 3], ⟨356, true, (19739/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 101, 106, 113, 32, 103, 16], ⟨567, true, (70683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [86, 97, 33, 42, 39, 16], ⟨578, true, (111861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 97, 111, 26, 14, 52, 91], ⟨678, true, (102383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 98, 112, 27, 34, 97, 52], ⟨679, true, (139937/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [86, 15, 114, 116, 13, 43], ⟨36, true, (154121/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [41, 4, 112, 115, 119, 35, 48], ⟨236, true, (35701/250000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (35701/250000)⟩, ⟨36, true, (154121/1000000)⟩, ⟨679, true, (139937/1000000)⟩, ⟨678, true, (102383/1000000)⟩, ⟨578, true, (111861/1000000)⟩, ⟨567, true, (70683/500000)⟩, ⟨356, true, (19739/50000)⟩, ⟨169, true, (122363/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨236, true, (35701/250000)⟩, ⟨36, true, (154121/1000000)⟩, ⟨679, true, (139937/1000000)⟩, ⟨678, true, (102383/1000000)⟩, ⟨578, true, (111861/1000000)⟩, ⟨567, true, (70683/500000)⟩, ⟨356, true, (19739/50000)⟩, ⟨169, true, (122363/1000000)⟩, ⟨246, false, (296183/500000)⟩, ⟨147, true, (145659/1000000)⟩, ⟨359, true, (79773/250000)⟩, ⟨349, true, (79459/250000)⟩, ⟨14, true, (357509/1000000)⟩, ⟨45, true, (38441/100000)⟩, ⟨37, false, (455727/1000000)⟩, ⟨347, true, (5231/50000)⟩, ⟨78, true, (156571/1000000)⟩, ⟨479, true, (15027/125000)⟩, ⟨358, true, (99873/1000000)⟩, ⟨149, true, (7909/62500)⟩, ⟨146, true, (171509/1000000)⟩, ⟨59, true, (62667/500000)⟩, ⟨157, true, (12811/62500)⟩, ⟨138, true, (59023/500000)⟩, ⟨38, true, (51267/500000)⟩, ⟨468, true, (20161/62500)⟩, ⟨129, true, (154177/500000)⟩, ⟨246, true, (15591/50000)⟩, ⟨123, true, (164249/500000)⟩, ⟨235, true, (67671/200000)⟩, ⟨124, true, (352903/500000)⟩, ⟨35, true, (729009/1000000)⟩, ⟨249, true, (81027/200000)⟩, ⟨367, true, (129159/1000000)⟩, ⟨267, true, (6291/50000)⟩, ⟨127, true, (357391/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 43, 45, 46, 48, 53, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 63, 70, 0, 32, 11, 19], ⟨469, true, (48281/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 21, 71, 28, 74, 67, 24], ⟨368, true, (20389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [45, 11, 37, 74, 75, 68, 25], ⟨378, true, (23917/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [11, 62, 37, 75, 29, 22, 10], ⟨179, true, (152451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 21, 66, 19, 32, 34, 30], ⟨127, true, (89397/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [45, 22, 67, 20, 5, 32, 74], ⟨267, true, (31481/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 23, 68, 21, 69, 26, 13], ⟨167, true, (105967/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [44, 12, 40, 71, 73, 67, 32], ⟨478, true, (127303/1000000)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (127303/1000000)⟩, ⟨167, true, (105967/1000000)⟩, ⟨267, true, (31481/250000)⟩, ⟨127, true, (89397/250000)⟩, ⟨179, true, (152451/1000000)⟩, ⟨378, true, (23917/250000)⟩, ⟨368, true, (20389/200000)⟩, ⟨469, true, (48281/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [46, 65, 12, 30, 37, 36, 81], ⟨237, true, (152593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 66, 13, 31, 15, 72, 7], ⟨367, true, (32311/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 13, 14, 15, 41, 11, 34], ⟨37, true, (214051/1000000)⟩⟩, ⟨.polynomial 42, [41, 52], ⟨249, true, (81033/200000)⟩⟩, ⟨.polynomial 43, [87, 2], ⟨35, true, (364547/500000)⟩⟩, ⟨.polynomial 44, [88, 16], ⟨58, true, (702233/1000000)⟩⟩, ⟨.polynomial 45, [73, 7], ⟨124, true, (705817/1000000)⟩⟩, ⟨.polynomial 0, [68, 4, 79], ⟨57, false, (14221/25000)⟩⟩]
def state41 : List Endpoint := [⟨57, false, (14221/25000)⟩, ⟨124, true, (705817/1000000)⟩, ⟨58, true, (702233/1000000)⟩, ⟨35, true, (364547/500000)⟩, ⟨249, true, (81033/200000)⟩, ⟨37, true, (214051/1000000)⟩, ⟨367, true, (32311/250000)⟩, ⟨237, true, (152593/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [17, 93, 79], ⟨13, true, (340121/1000000)⟩⟩, ⟨.polynomial 47, [96, 33, 9], ⟨48, true, (188437/500000)⟩⟩, ⟨.polynomial 48, [98, 92, 17], ⟨49, true, (94781/250000)⟩⟩, ⟨.polynomial 49, [97, 94, 24], ⟨57, true, (163683/500000)⟩⟩, ⟨.polynomial 51, [95, 94, 22], ⟨79, true, (325937/1000000)⟩⟩, ⟨.polynomial 52, [12, 92, 85], ⟨235, true, (338593/1000000)⟩⟩, ⟨.polynomial 53, [22, 92, 85], ⟨123, true, (82201/250000)⟩⟩, ⟨.polynomial 54, [95, 17, 82], ⟨246, true, (77981/250000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (77981/250000)⟩, ⟨123, true, (82201/250000)⟩, ⟨235, true, (338593/1000000)⟩, ⟨79, true, (325937/1000000)⟩, ⟨57, true, (163683/500000)⟩, ⟨49, true, (94781/250000)⟩, ⟨48, true, (188437/500000)⟩, ⟨13, true, (340121/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [94, 93, 31], ⟨129, true, (308363/1000000)⟩⟩, ⟨.polynomial 57, [84, 17, 28], ⟨468, true, (161343/500000)⟩⟩, ⟨.polynomial 4, [13, 102, 9, 47, 77], ⟨15, true, (33007/250000)⟩⟩, ⟨.polynomial 69, [14, 102, 16, 105, 11], ⟨36, true, (30839/200000)⟩⟩, ⟨.polynomial 5, [108, 14, 10, 106, 78], ⟨68, true, (7291/50000)⟩⟩, ⟨.polynomial 6, [111, 47, 16, 102, 75], ⟨38, true, (25637/250000)⟩⟩, ⟨.polynomial 7, [7, 96, 103, 97, 77], ⟨138, true, (118089/1000000)⟩⟩, ⟨.polynomial 8, [43, 103, 110, 16, 87], ⟨147, true, (145661/1000000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (145661/1000000)⟩, ⟨138, true, (118089/1000000)⟩, ⟨38, true, (25637/250000)⟩, ⟨68, true, (7291/50000)⟩, ⟨36, true, (30839/200000)⟩, ⟨15, true, (33007/250000)⟩, ⟨468, true, (161343/500000)⟩, ⟨129, true, (308363/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨147, true, (145661/1000000)⟩, ⟨138, true, (118089/1000000)⟩, ⟨38, true, (25637/250000)⟩, ⟨68, true, (7291/50000)⟩, ⟨36, true, (30839/200000)⟩, ⟨15, true, (33007/250000)⟩, ⟨468, true, (161343/500000)⟩, ⟨129, true, (308363/1000000)⟩, ⟨246, true, (77981/250000)⟩, ⟨123, true, (82201/250000)⟩, ⟨235, true, (338593/1000000)⟩, ⟨79, true, (325937/1000000)⟩, ⟨57, true, (163683/500000)⟩, ⟨49, true, (94781/250000)⟩, ⟨48, true, (188437/500000)⟩, ⟨57, false, (14221/25000)⟩, ⟨124, true, (705817/1000000)⟩, ⟨58, true, (702233/1000000)⟩, ⟨35, true, (364547/500000)⟩, ⟨249, true, (81033/200000)⟩, ⟨37, true, (214051/1000000)⟩, ⟨367, true, (32311/250000)⟩, ⟨237, true, (152593/1000000)⟩, ⟨267, true, (31481/250000)⟩, ⟨127, true, (89397/250000)⟩, ⟨179, true, (152451/1000000)⟩, ⟨378, true, (23917/250000)⟩, ⟨236, true, (35701/250000)⟩, ⟨678, true, (102383/1000000)⟩, ⟨359, true, (79773/250000)⟩, ⟨45, true, (38441/100000)⟩, ⟨37, false, (455727/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨125, false, (207021850867/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨245, false, (68801644061/100000000000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨25, false, (682079803711/1000000000000)⟩, ⟨24, false, (339450147621/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31741/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 35, 42, 45, 46, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 9, [5, 60, 12, 61, 49], ⟨157, true, (51279/250000)⟩⟩, ⟨.polynomial 10, [19, 55, 6, 30, 36], ⟨59, true, (125511/1000000)⟩⟩, ⟨.polynomial 11, [18, 61, 68, 65, 43], ⟨146, true, (171511/1000000)⟩⟩, ⟨.polynomial 14, [19, 57, 10, 60, 41], ⟨149, true, (126547/1000000)⟩⟩, ⟨.polynomial 15, [16, 62, 15, 64, 35], ⟨579, true, (133319/1000000)⟩⟩, ⟨.polynomial 16, [7, 61, 22, 67, 50], ⟨358, true, (2497/25000)⟩⟩, ⟨.polynomial 19, [24, 71, 35, 83, 4, 33, 53], ⟨256, true, (13797/100000)⟩⟩, ⟨.polynomial 20, [82, 36, 18, 71, 20, 67, 56], ⟨479, true, (60159/500000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (60159/500000)⟩, ⟨256, true, (13797/100000)⟩, ⟨358, true, (2497/25000)⟩, ⟨579, true, (133319/1000000)⟩, ⟨149, true, (126547/1000000)⟩, ⟨146, true, (171511/1000000)⟩, ⟨59, true, (125511/1000000)⟩, ⟨157, true, (51279/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [79, 2, 36, 26, 11, 68, 41], ⟨78, true, (78323/500000)⟩⟩, ⟨.polynomial 22, [39, 68, 83, 72, 85, 70, 57], ⟨456, true, (39683/200000)⟩⟩, ⟨.polynomial 61, [40, 36, 66, 30, 24, 70, 54], ⟨347, true, (2617/25000)⟩⟩, ⟨.polynomial 68, [60, 23, 71], ⟨37, false, (18221/40000)⟩⟩, ⟨.polynomial 30, [16, 85, 71], ⟨13, true, (68039/200000)⟩⟩, ⟨.polynomial 31, [89, 87, 3], ⟨45, true, (76883/200000)⟩⟩, ⟨.polynomial 38, [3, 72, 6], ⟨349, true, (158999/500000)⟩⟩, ⟨.polynomial 39, [75, 73, 10], ⟨359, true, (319319/1000000)⟩⟩]
def state45 : List Endpoint := [⟨359, true, (319319/1000000)⟩, ⟨349, true, (158999/500000)⟩, ⟨45, true, (76883/200000)⟩, ⟨13, true, (68039/200000)⟩, ⟨37, false, (18221/40000)⟩, ⟨347, true, (2617/25000)⟩, ⟨456, true, (39683/200000)⟩, ⟨78, true, (78323/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [67, 9, 90, 93, 68, 56], ⟨246, false, (592363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [68, 10, 91, 94, 89, 24, 71], ⟨169, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 83, 88, 95, 36, 28, 2], ⟨356, true, (49373/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 84, 89, 96, 31, 86, 14], ⟨567, true, (70721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 80, 32, 40, 37, 14], ⟨578, true, (111891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 80, 94, 25, 12, 47, 74], ⟨678, true, (25599/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 81, 95, 26, 33, 80, 47], ⟨679, true, (34993/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 3, 94, 97, 101, 33, 45], ⟨236, true, (28579/200000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (28579/200000)⟩, ⟨679, true, (34993/250000)⟩, ⟨678, true, (25599/250000)⟩, ⟨578, true, (111891/1000000)⟩, ⟨567, true, (70721/500000)⟩, ⟨356, true, (49373/125000)⟩, ⟨169, true, (30591/250000)⟩, ⟨246, false, (592363/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 83, 90, 0, 43, 9, 20], ⟨469, true, (96577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 22, 91, 33, 94, 87, 26], ⟨368, true, (101963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 26, 50, 94, 95, 88, 27], ⟨378, true, (11959/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [10, 82, 50, 95, 34, 23, 9], ⟨179, true, (76227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 20, 86, 17, 37, 44, 35], ⟨127, true, (71529/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 21, 87, 18, 5, 37, 94], ⟨267, true, (31489/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 22, 88, 19, 89, 27, 12], ⟨167, true, (10597/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 11, 52, 91, 93, 87, 37], ⟨478, true, (127319/1000000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (127319/1000000)⟩, ⟨167, true, (10597/100000)⟩, ⟨267, true, (31489/250000)⟩, ⟨127, true, (71529/200000)⟩, ⟨179, true, (76227/500000)⟩, ⟨378, true, (11959/125000)⟩, ⟨368, true, (101963/1000000)⟩, ⟨469, true, (96577/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨478, true, (127319/1000000)⟩, ⟨167, true, (10597/100000)⟩, ⟨267, true, (31489/250000)⟩, ⟨127, true, (71529/200000)⟩, ⟨179, true, (76227/500000)⟩, ⟨378, true, (11959/125000)⟩, ⟨368, true, (101963/1000000)⟩, ⟨469, true, (96577/500000)⟩, ⟨236, true, (28579/200000)⟩, ⟨679, true, (34993/250000)⟩, ⟨678, true, (25599/250000)⟩, ⟨578, true, (111891/1000000)⟩, ⟨567, true, (70721/500000)⟩, ⟨356, true, (49373/125000)⟩, ⟨169, true, (30591/250000)⟩, ⟨246, false, (592363/1000000)⟩, ⟨359, true, (319319/1000000)⟩, ⟨45, true, (76883/200000)⟩, ⟨13, true, (68039/200000)⟩, ⟨37, false, (18221/40000)⟩, ⟨78, true, (78323/500000)⟩, ⟨358, true, (2497/25000)⟩, ⟨149, true, (126547/1000000)⟩, ⟨146, true, (171511/1000000)⟩, ⟨59, true, (125511/1000000)⟩, ⟨157, true, (51279/250000)⟩, ⟨147, true, (145661/1000000)⟩, ⟨38, true, (25637/250000)⟩, ⟨36, true, (30839/200000)⟩, ⟨123, true, (82201/250000)⟩, ⟨235, true, (338593/1000000)⟩, ⟨124, true, (705817/1000000)⟩, ⟨35, true, (364547/500000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 26, 28, 29, 30, 31, 32, 34, 36, 41, 42, 48, 50, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [35, 50, 11, 25, 30, 29, 65], ⟨237, true, (15267/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 51, 12, 26, 14, 56, 7], ⟨367, true, (129273/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 12, 13, 14, 34, 30, 29], ⟨37, true, (214103/1000000)⟩⟩, ⟨.polynomial 42, [34, 41], ⟨249, true, (405171/1000000)⟩⟩, ⟨.polynomial 43, [71, 2], ⟨35, true, (729123/1000000)⟩⟩, ⟨.polynomial 44, [72, 15], ⟨58, true, (351123/500000)⟩⟩, ⟨.polynomial 45, [58, 7], ⟨124, true, (35291/50000)⟩⟩, ⟨.polynomial 0, [55, 4, 63], ⟨57, false, (142197/250000)⟩⟩]
def state48 : List Endpoint := [⟨57, false, (142197/250000)⟩, ⟨124, true, (35291/50000)⟩, ⟨58, true, (351123/500000)⟩, ⟨35, true, (729123/1000000)⟩, ⟨249, true, (405171/1000000)⟩, ⟨37, true, (214103/1000000)⟩, ⟨367, true, (129273/1000000)⟩, ⟨237, true, (15267/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [79, 28, 8], ⟨48, true, (75393/200000)⟩⟩, ⟨.polynomial 48, [81, 75, 16], ⟨49, true, (189577/500000)⟩⟩, ⟨.polynomial 49, [80, 77, 22], ⟨57, true, (163721/500000)⟩⟩, ⟨.polynomial 51, [78, 77, 20], ⟨79, true, (81493/250000)⟩⟩, ⟨.polynomial 52, [11, 75, 68], ⟨235, true, (33867/100000)⟩⟩, ⟨.polynomial 53, [21, 75, 68], ⟨123, true, (65779/200000)⟩⟩, ⟨.polynomial 54, [78, 16, 66], ⟨246, true, (77989/250000)⟩⟩, ⟨.polynomial 55, [77, 76, 29], ⟨129, true, (77091/250000)⟩⟩]
def state49 : List Endpoint := [⟨129, true, (77091/250000)⟩, ⟨246, true, (77989/250000)⟩, ⟨123, true, (65779/200000)⟩, ⟨235, true, (33867/100000)⟩, ⟨79, true, (81493/250000)⟩, ⟨57, true, (163721/500000)⟩, ⟨49, true, (189577/500000)⟩, ⟨48, true, (75393/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [68, 16, 26], ⟨468, true, (64543/200000)⟩⟩, ⟨.polynomial 4, [12, 85, 35, 41, 63], ⟨15, true, (66057/500000)⟩⟩, ⟨.polynomial 69, [13, 85, 15, 88, 10], ⟨36, true, (77111/500000)⟩⟩, ⟨.polynomial 5, [91, 13, 10, 89, 64], ⟨68, true, (72917/500000)⟩⟩, ⟨.polynomial 6, [94, 41, 15, 85, 61], ⟨38, true, (12819/125000)⟩⟩, ⟨.polynomial 7, [7, 79, 86, 80, 63], ⟨138, true, (59051/500000)⟩⟩, ⟨.polynomial 9, [4, 78, 11, 79, 70], ⟨157, true, (205169/1000000)⟩⟩, ⟨.polynomial 10, [18, 74, 5, 39, 59], ⟨59, true, (6279/50000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (6279/50000)⟩, ⟨157, true, (205169/1000000)⟩, ⟨138, true, (59051/500000)⟩, ⟨38, true, (12819/125000)⟩, ⟨68, true, (72917/500000)⟩, ⟨36, true, (77111/500000)⟩, ⟨15, true, (66057/500000)⟩, ⟨468, true, (64543/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [13, 78, 12, 80, 43], ⟨579, true, (133401/1000000)⟩⟩, ⟨.polynomial 16, [4, 78, 19, 83, 69], ⟨358, true, (49941/500000)⟩⟩, ⟨.polynomial 20, [97, 42, 14, 86, 16, 82, 74], ⟨479, true, (2407/20000)⟩⟩, ⟨.polynomial 60, [94, 1, 37, 22, 7, 83, 61], ⟨78, true, (39167/250000)⟩⟩, ⟨.polynomial 22, [45, 83, 98, 87, 100, 85, 75], ⟨456, true, (12401/62500)⟩⟩, ⟨.polynomial 61, [46, 34, 82, 26, 20, 85, 72], ⟨347, true, (104697/1000000)⟩⟩, ⟨.polynomial 68, [78, 19, 86], ⟨37, false, (455449/1000000)⟩⟩, ⟨.polynomial 30, [12, 100, 86], ⟨13, true, (170111/500000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (170111/500000)⟩, ⟨37, false, (455449/1000000)⟩, ⟨347, true, (104697/1000000)⟩, ⟨456, true, (12401/62500)⟩, ⟨78, true, (39167/250000)⟩, ⟨479, true, (2407/20000)⟩, ⟨358, true, (49941/500000)⟩, ⟨579, true, (133401/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [104, 102, 3], ⟨45, true, (12013/31250)⟩⟩, ⟨.polynomial 38, [3, 87, 6], ⟨349, true, (318047/1000000)⟩⟩, ⟨.polynomial 39, [90, 88, 9], ⟨359, true, (319401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 96, 101, 108, 30, 22, 0], ⟨356, true, (24691/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [85, 97, 102, 109, 25, 99, 11], ⟨567, true, (14147/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 93, 26, 34, 31, 11], ⟨578, true, (55951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [85, 93, 107, 19, 10, 43, 88], ⟨678, true, (64/625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 94, 108, 20, 27, 93, 43], ⟨679, true, (139981/1000000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (139981/1000000)⟩, ⟨678, true, (64/625)⟩, ⟨578, true, (55951/500000)⟩, ⟨567, true, (14147/100000)⟩, ⟨356, true, (24691/62500)⟩, ⟨359, true, (319401/1000000)⟩, ⟨349, true, (318047/1000000)⟩, ⟨45, true, (12013/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨679, true, (139981/1000000)⟩, ⟨678, true, (64/625)⟩, ⟨578, true, (55951/500000)⟩, ⟨567, true, (14147/100000)⟩, ⟨356, true, (24691/62500)⟩, ⟨359, true, (319401/1000000)⟩, ⟨349, true, (318047/1000000)⟩, ⟨45, true, (12013/31250)⟩, ⟨13, true, (170111/500000)⟩, ⟨37, false, (455449/1000000)⟩, ⟨347, true, (104697/1000000)⟩, ⟨456, true, (12401/62500)⟩, ⟨78, true, (39167/250000)⟩, ⟨479, true, (2407/20000)⟩, ⟨358, true, (49941/500000)⟩, ⟨59, true, (6279/50000)⟩, ⟨157, true, (205169/1000000)⟩, ⟨138, true, (59051/500000)⟩, ⟨38, true, (12819/125000)⟩, ⟨36, true, (77111/500000)⟩, ⟨468, true, (64543/200000)⟩, ⟨129, true, (77091/250000)⟩, ⟨246, true, (77989/250000)⟩, ⟨123, true, (65779/200000)⟩, ⟨235, true, (33867/100000)⟩, ⟨57, false, (142197/250000)⟩, ⟨124, true, (35291/50000)⟩, ⟨35, true, (729123/1000000)⟩, ⟨249, true, (405171/1000000)⟩, ⟨367, true, (129273/1000000)⟩, ⟨237, true, (15267/100000)⟩, ⟨267, true, (31489/250000)⟩, ⟨127, true, (71529/200000)⟩, ⟨169, true, (30591/250000)⟩, ⟨246, false, (592363/1000000)⟩, ⟨149, true, (126547/1000000)⟩, ⟨146, true, (171511/1000000)⟩, ⟨147, true, (145661/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨129, false, (137422984429/250000000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 32, 33, 35, 36, 38, 39, 42, 43, 54, 55, 62, 63, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [25, 3, 72, 75, 79, 24, 30], ⟨236, true, (35731/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 61, 68, 0, 29, 7, 36], ⟨469, true, (193161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 38, 69, 24, 72, 65, 19], ⟨368, true, (101969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 40, 35, 72, 73, 66, 20], ⟨378, true, (95673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [38, 61, 35, 73, 25, 39, 37], ⟨179, true, (30491/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 18, 64, 15, 28, 31, 26], ⟨127, true, (17883/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [48, 19, 65, 16, 5, 28, 72], ⟨267, true, (62983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 10, 36, 68, 70, 65, 27], ⟨478, true, (31831/250000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (31831/250000)⟩, ⟨267, true, (62983/500000)⟩, ⟨127, true, (17883/50000)⟩, ⟨179, true, (30491/200000)⟩, ⟨378, true, (95673/1000000)⟩, ⟨368, true, (101969/1000000)⟩, ⟨469, true, (193161/1000000)⟩, ⟨236, true, (35731/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [48, 63, 10, 24, 32, 31, 78], ⟨237, true, (76347/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 64, 11, 25, 13, 69, 6], ⟨367, true, (129283/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [48, 11, 12, 13, 37, 29, 28], ⟨37, true, (5353/25000)⟩⟩, ⟨.polynomial 42, [37, 54], ⟨249, true, (405173/1000000)⟩⟩, ⟨.polynomial 43, [84, 2], ⟨35, true, (729133/1000000)⟩⟩, ⟨.polynomial 44, [85, 14], ⟨58, true, (2809/4000)⟩⟩, ⟨.polynomial 0, [67, 3, 75], ⟨57, false, (568771/1000000)⟩⟩, ⟨.polynomial 47, [91, 27, 7], ⟨48, true, (11781/31250)⟩⟩]
def state54 : List Endpoint := [⟨48, true, (11781/31250)⟩, ⟨57, false, (568771/1000000)⟩, ⟨58, true, (2809/4000)⟩, ⟨35, true, (729133/1000000)⟩, ⟨249, true, (405173/1000000)⟩, ⟨37, true, (5353/25000)⟩, ⟨367, true, (129283/1000000)⟩, ⟨237, true, (76347/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [93, 87, 14], ⟨49, true, (379161/1000000)⟩⟩, ⟨.polynomial 49, [92, 89, 20], ⟨57, true, (32747/100000)⟩⟩, ⟨.polynomial 51, [90, 89, 18], ⟨79, true, (325981/1000000)⟩⟩, ⟨.polynomial 52, [10, 87, 80], ⟨235, true, (169347/500000)⟩⟩, ⟨.polynomial 53, [19, 87, 80], ⟨123, true, (82231/250000)⟩⟩, ⟨.polynomial 54, [90, 14, 78], ⟨246, true, (155983/500000)⟩⟩, ⟨.polynomial 57, [79, 14, 23], ⟨468, true, (80681/250000)⟩⟩, ⟨.polynomial 4, [10, 96, 31, 38, 74], ⟨15, true, (132147/1000000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (132147/1000000)⟩, ⟨468, true, (80681/250000)⟩, ⟨246, true, (155983/500000)⟩, ⟨123, true, (82231/250000)⟩, ⟨235, true, (169347/500000)⟩, ⟨79, true, (325981/1000000)⟩, ⟨57, true, (32747/100000)⟩, ⟨49, true, (379161/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨15, true, (132147/1000000)⟩, ⟨468, true, (80681/250000)⟩, ⟨246, true, (155983/500000)⟩, ⟨123, true, (82231/250000)⟩, ⟨235, true, (169347/500000)⟩, ⟨79, true, (325981/1000000)⟩, ⟨57, true, (32747/100000)⟩, ⟨49, true, (379161/1000000)⟩, ⟨48, true, (11781/31250)⟩, ⟨57, false, (568771/1000000)⟩, ⟨58, true, (2809/4000)⟩, ⟨35, true, (729133/1000000)⟩, ⟨249, true, (405173/1000000)⟩, ⟨37, true, (5353/25000)⟩, ⟨367, true, (129283/1000000)⟩, ⟨237, true, (76347/500000)⟩, ⟨478, true, (31831/250000)⟩, ⟨127, true, (17883/50000)⟩, ⟨179, true, (30491/200000)⟩, ⟨378, true, (95673/1000000)⟩, ⟨678, true, (64/625)⟩, ⟨359, true, (319401/1000000)⟩, ⟨45, true, (12013/31250)⟩, ⟨37, false, (455449/1000000)⟩, ⟨456, true, (12401/62500)⟩, ⟨358, true, (49941/500000)⟩, ⟨129, true, (77091/250000)⟩, ⟨169, true, (30591/250000)⟩, ⟨149, true, (126547/1000000)⟩, ⟨146, true, (171511/1000000)⟩, ⟨147, true, (145661/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨135, false, (875891/1000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨123, false, (82041593769/125000000000)⟩, ⟨235, false, (375891/500000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨48, false, (749339/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨13, false, (656339286049/1000000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 25, 29, 31, 33, 35, 38, 45, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 69, [11, 64, 13, 67, 9], ⟨36, true, (154231/1000000)⟩⟩, ⟨.polynomial 5, [70, 11, 9, 68, 43], ⟨68, true, (72919/500000)⟩⟩, ⟨.polynomial 6, [73, 27, 13, 64, 40], ⟨38, true, (51277/500000)⟩⟩, ⟨.polynomial 7, [6, 58, 65, 59, 42], ⟨138, true, (59053/500000)⟩⟩, ⟨.polynomial 9, [4, 57, 10, 58, 49], ⟨157, true, (205189/1000000)⟩⟩, ⟨.polynomial 10, [16, 53, 5, 26, 39], ⟨59, true, (62803/500000)⟩⟩, ⟨.polynomial 70, [12, 31, 16, 59, 51], ⟨578, true, (55953/500000)⟩⟩, ⟨.polynomial 15, [13, 58, 12, 60, 30], ⟨579, true, (13343/100000)⟩⟩]
def state56 : List Endpoint := [⟨579, true, (13343/100000)⟩, ⟨578, true, (55953/500000)⟩, ⟨59, true, (62803/500000)⟩, ⟨157, true, (205189/1000000)⟩, ⟨138, true, (59053/500000)⟩, ⟨38, true, (51277/500000)⟩, ⟨68, true, (72919/500000)⟩, ⟨36, true, (154231/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 16, [5, 58, 18, 63, 49], ⟨358, true, (99883/1000000)⟩⟩, ⟨.polynomial 20, [77, 30, 14, 66, 16, 62, 54], ⟨479, true, (120361/1000000)⟩⟩, ⟨.polynomial 60, [74, 1, 30, 21, 8, 63, 42], ⟨78, true, (6267/40000)⟩⟩, ⟨.polynomial 61, [33, 30, 61, 24, 19, 64, 51], ⟨347, true, (104703/1000000)⟩⟩, ⟨.polynomial 68, [57, 18, 65], ⟨37, false, (455421/1000000)⟩⟩, ⟨.polynomial 30, [12, 79, 65], ⟨13, true, (340231/1000000)⟩⟩, ⟨.polynomial 34, [82, 3, 30], ⟨48, true, (376999/1000000)⟩⟩, ⟨.polynomial 38, [3, 66, 5], ⟨349, true, (19879/62500)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (19879/62500)⟩, ⟨48, true, (376999/1000000)⟩, ⟨13, true, (340231/1000000)⟩, ⟨37, false, (455421/1000000)⟩, ⟨347, true, (104703/1000000)⟩, ⟨78, true, (6267/40000)⟩, ⟨479, true, (120361/1000000)⟩, ⟨358, true, (99883/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 39, [69, 67, 8], ⟨359, true, (31943/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 75, 80, 87, 28, 21, 0], ⟨356, true, (9877/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 76, 81, 88, 24, 78, 10], ⟨567, true, (3537/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 71, 85, 18, 8, 38, 66], ⟨678, true, (102401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 72, 86, 19, 25, 71, 38], ⟨679, true, (139983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 45, 88, 90, 6, 31], ⟨68, true, (145839/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [31, 3, 86, 89, 93, 26, 37], ⟨236, true, (71467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 75, 82, 0, 35, 7, 51], ⟨469, true, (48291/250000)⟩⟩]
def state58 : List Endpoint := [⟨469, true, (48291/250000)⟩, ⟨236, true, (71467/500000)⟩, ⟨68, true, (145839/1000000)⟩, ⟨679, true, (139983/1000000)⟩, ⟨678, true, (102401/1000000)⟩, ⟨567, true, (3537/25000)⟩, ⟨356, true, (9877/25000)⟩, ⟨359, true, (31943/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 53, 83, 26, 86, 79, 20], ⟨368, true, (101971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 55, 42, 86, 87, 80, 21], ⟨378, true, (47837/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [61, 16, 77, 14, 3, 28, 84], ⟨267, true, (12597/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 17, 78, 15, 79, 56, 54], ⟨167, true, (105971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 9, 42, 81, 83, 78, 29], ⟨478, true, (5093/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 76, 22, 24, 33, 32, 91], ⟨237, true, (76351/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 77, 23, 25, 12, 82, 5], ⟨367, true, (64643/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [62, 11, 24, 12, 42, 30, 28], ⟨37, true, (107063/500000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (107063/500000)⟩, ⟨367, true, (64643/500000)⟩, ⟨237, true, (76351/500000)⟩, ⟨478, true, (5093/40000)⟩, ⟨167, true, (105971/1000000)⟩, ⟨267, true, (12597/100000)⟩, ⟨378, true, (47837/500000)⟩, ⟨368, true, (101971/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨37, true, (107063/500000)⟩, ⟨367, true, (64643/500000)⟩, ⟨237, true, (76351/500000)⟩, ⟨478, true, (5093/40000)⟩, ⟨167, true, (105971/1000000)⟩, ⟨267, true, (12597/100000)⟩, ⟨378, true, (47837/500000)⟩, ⟨469, true, (48291/250000)⟩, ⟨236, true, (71467/500000)⟩, ⟨68, true, (145839/1000000)⟩, ⟨679, true, (139983/1000000)⟩, ⟨678, true, (102401/1000000)⟩, ⟨567, true, (3537/25000)⟩, ⟨359, true, (31943/100000)⟩, ⟨13, true, (340231/1000000)⟩, ⟨37, false, (455421/1000000)⟩, ⟨78, true, (6267/40000)⟩, ⟨358, true, (99883/1000000)⟩, ⟨59, true, (62803/500000)⟩, ⟨38, true, (51277/500000)⟩, ⟨45, true, (12013/31250)⟩, ⟨456, true, (12401/62500)⟩, ⟨129, true, (77091/250000)⟩, ⟨146, true, (171511/1000000)⟩, ⟨568, false, (125381/200000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨158, false, (824934160791/1000000000000)⟩, ⟨349, false, (49995835957/62500000000)⟩, ⟨124, false, (218259/250000)⟩, ⟨234, false, (82041593769/125000000000)⟩, ⟨58, false, (876303/1000000)⟩, ⟨45, false, (344111236991/500000000000)⟩, ⟨39, false, (418223126623/500000000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨29, false, (527343269857/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (63911903541/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (504595303011/1000000000000)⟩, ⟨345, true, (124109/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 23, 26, 29, 54, 56, 58, 61, 63, 64, 65, 67, 68, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [52, 1], ⟨35, true, (45571/62500)⟩⟩, ⟨.polynomial 44, [53, 12], ⟨58, true, (702251/1000000)⟩⟩, ⟨.polynomial 45, [39, 6], ⟨124, true, (705821/1000000)⟩⟩, ⟨.polynomial 0, [36, 3, 44], ⟨57, false, (113753/200000)⟩⟩, ⟨.polynomial 47, [60, 20, 7], ⟨48, true, (377/1000)⟩⟩, ⟨.polynomial 48, [62, 56, 12], ⟨49, true, (94791/250000)⟩⟩, ⟨.polynomial 49, [61, 58, 18], ⟨57, true, (8187/25000)⟩⟩, ⟨.polynomial 51, [59, 58, 17], ⟨79, true, (325983/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (325983/1000000)⟩, ⟨57, true, (8187/25000)⟩, ⟨49, true, (94791/250000)⟩, ⟨48, true, (377/1000)⟩, ⟨57, false, (113753/200000)⟩, ⟨124, true, (705821/1000000)⟩, ⟨58, true, (702251/1000000)⟩, ⟨35, true, (45571/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 52, [10, 56, 49], ⟨235, true, (169351/500000)⟩⟩, ⟨.polynomial 53, [17, 56, 49], ⟨123, true, (164467/500000)⟩⟩, ⟨.polynomial 54, [59, 15, 47], ⟨246, true, (31197/100000)⟩⟩, ⟨.polynomial 4, [10, 64, 25, 29, 43], ⟨15, true, (132159/1000000)⟩⟩, ⟨.polynomial 69, [11, 64, 12, 67, 8], ⟨36, true, (77117/500000)⟩⟩, ⟨.polynomial 7, [3, 56, 63, 57, 42], ⟨138, true, (29527/250000)⟩⟩, ⟨.polynomial 9, [2, 55, 7, 56, 47], ⟨157, true, (51299/250000)⟩⟩, ⟨.polynomial 70, [8, 32, 13, 56, 48], ⟨578, true, (111907/1000000)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (111907/1000000)⟩, ⟨157, true, (51299/250000)⟩, ⟨138, true, (29527/250000)⟩, ⟨36, true, (77117/500000)⟩, ⟨15, true, (132159/1000000)⟩, ⟨246, true, (31197/100000)⟩, ⟨123, true, (164467/500000)⟩, ⟨235, true, (169351/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 15, [9, 55, 8, 57, 31], ⟨579, true, (133441/1000000)⟩⟩, ⟨.polynomial 20, [73, 30, 9, 62, 11, 58, 50], ⟨479, true, (24073/200000)⟩⟩, ⟨.polynomial 60, [70, 35, 29, 17, 27, 59, 43], ⟨78, true, (156677/1000000)⟩⟩, ⟨.polynomial 61, [39, 25, 57, 19, 14, 60, 49], ⟨347, true, (20941/200000)⟩⟩, ⟨.polynomial 68, [53, 13, 61], ⟨37, false, (455411/1000000)⟩⟩, ⟨.polynomial 34, [77, 2, 24], ⟨48, true, (188501/500000)⟩⟩, ⟨.polynomial 39, [63, 61, 5], ⟨359, true, (319441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 69, 74, 81, 22, 14, 0], ⟨356, true, (395089/1000000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (395089/1000000)⟩, ⟨359, true, (319441/1000000)⟩, ⟨48, true, (188501/500000)⟩, ⟨37, false, (455411/1000000)⟩, ⟨347, true, (20941/200000)⟩, ⟨78, true, (156677/1000000)⟩, ⟨479, true, (24073/200000)⟩, ⟨579, true, (133441/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [58, 70, 75, 82, 17, 72, 7], ⟨567, true, (141483/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 46, 80, 82, 3, 23], ⟨68, true, (1823/12500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [22, 1, 78, 81, 85, 17, 28], ⟨236, true, (142937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 50, 74, 16, 77, 70, 13], ⟨368, true, (25493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 10, 67, 8, 18, 25, 50], ⟨127, true, (357667/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 64, 13, 14, 5, 69, 1], ⟨367, true, (16161/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [54, 41, 14, 5, 29, 17, 49], ⟨37, true, (214127/1000000)⟩⟩, ⟨.polynomial 43, [83, 1], ⟨35, true, (364569/500000)⟩⟩]
def state63 : List Endpoint := [⟨35, true, (364569/500000)⟩, ⟨37, true, (214127/1000000)⟩, ⟨367, true, (16161/125000)⟩, ⟨127, true, (357667/1000000)⟩, ⟨368, true, (25493/250000)⟩, ⟨236, true, (142937/1000000)⟩, ⟨68, true, (1823/12500)⟩, ⟨567, true, (141483/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨35, true, (364569/500000)⟩, ⟨37, true, (214127/1000000)⟩, ⟨127, true, (357667/1000000)⟩, ⟨236, true, (142937/1000000)⟩, ⟨68, true, (1823/12500)⟩, ⟨567, true, (141483/1000000)⟩, ⟨37, false, (455411/1000000)⟩, ⟨79, true, (325983/1000000)⟩, ⟨124, true, (705821/1000000)⟩, ⟨58, true, (702251/1000000)⟩, ⟨478, true, (5093/40000)⟩, ⟨678, true, (102401/1000000)⟩, ⟨358, true, (99883/1000000)⟩, ⟨129, true, (77091/250000)⟩, ⟨356, false, (622401/1000000)⟩, ⟨35, false, (875891/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 5, 6, 7, 11, 24, 29, 30, 35, 43, 49, 54, 57, 65, 68, 71, 72, 73, 75, 78, 79, 82, 84, 86, 87, 88, 91] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [15, 1, 19], ⟨57, false, (142191/250000)⟩⟩, ⟨.polynomial 49, [27, 25, 6], ⟨57, true, (327483/1000000)⟩⟩, ⟨.polynomial 53, [5, 24, 20], ⟨123, true, (328937/1000000)⟩⟩, ⟨.polynomial 69, [3, 27, 4, 29, 2], ⟨36, true, (30847/200000)⟩⟩, ⟨.polynomial 15, [2, 21, 11, 23, 10], ⟨579, true, (26689/200000)⟩⟩, ⟨.polynomial 60, [29, 17, 16, 5, 9, 24, 19], ⟨78, true, (78339/500000)⟩⟩, ⟨.polynomial 30, [2, 31, 24], ⟨13, true, (68047/200000)⟩⟩, ⟨.polynomial 34, [34, 1, 17], ⟨48, true, (377003/1000000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (377003/1000000)⟩, ⟨13, true, (68047/200000)⟩, ⟨78, true, (78339/500000)⟩, ⟨579, true, (26689/200000)⟩, ⟨36, true, (30847/200000)⟩, ⟨123, true, (328937/1000000)⟩, ⟨57, true, (327483/1000000)⟩, ⟨57, false, (142191/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [27, 25, 3], ⟨359, true, (63889/200000)⟩⟩]
def state65 : List Endpoint := [⟨359, true, (63889/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-364569/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-68047/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-377003/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-702251/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-328937/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-705821/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-77091/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-63889/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-1823/12500),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-78339/500000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-357667/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (364569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((364569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (68047/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((68047/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (377003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((377003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (702251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((702251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (328937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((328937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (705821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((705821/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (77091/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((77091/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (63889/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((63889/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (1823/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((1823/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (78339/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((78339/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨127, true, (357667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((357667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((30931/250000),(3873/8000)), ((24837/200000),(99771/200000)), ((147859/250000),(175163/200000)), ((500727/1000000),(872577/1000000)), ((500727/1000000),(175163/200000)), ((539801/1000000),(872577/1000000)), ((24837/200000),(221409/500000)), ((67391/250000),(128533/200000)), ((435123/1000000),(156563/200000)), ((140201/500000),(10863/15625)), ((377971/500000),1), ((30931/250000),(58911/125000)), ((145963/1000000),(55637/100000)), ((180671/250000),1)]

def box0 : Box := [((123697/1000000),(30287/62500)), ((124109/1000000),(249559/500000)), ((147699/250000),(875891/1000000)), ((5007/10000),(218259/250000)), ((499919/1000000),(875891/1000000)), ((269597/500000),(218259/250000)), ((124109/1000000),(88689/200000)), ((269037/1000000),(643161/1000000)), ((433321/1000000),(782917/1000000)), ((55943/200000),(86993/125000)), ((755299/1000000),1), ((123697/1000000),(235929/500000)), ((145341/1000000),(557009/1000000)), ((719489/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(147699/250000)⟩, ⟨1,0,false,(30287/62500)⟩, ⟨2,3,true,(5007/10000)⟩, ⟨3,11,false,(235929/500000)⟩, ⟨4,1,false,(249559/500000)⟩, ⟨5,5,true,(269597/500000)⟩, ⟨6,12,true,(145341/1000000)⟩, ⟨7,10,true,(755299/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123697/1000000),(30287/62500)), ((124109/1000000),(249559/500000)), ((147699/250000),(875891/1000000)), ((5007/10000),(218259/250000)), ((499919/1000000),(875891/1000000)), ((269597/500000),(872699/1000000)), ((24833/200000),(442969/1000000)), ((269537/1000000),(642809/1000000)), ((433321/1000000),(782917/1000000)), ((2243/8000),(86993/125000)), ((755299/1000000),1), ((123697/1000000),(235929/500000)), ((145341/1000000),(278223/500000)), ((144367/200000),1)]
def cutGroup1 : List Cut := [⟨8,12,false,(278223/500000)⟩, ⟨9,5,false,(872699/1000000)⟩, ⟨9,13,true,(144367/200000)⟩, ⟨10,6,true,(24833/200000)⟩, ⟨11,7,false,(642809/1000000)⟩, ⟨12,7,true,(269537/1000000)⟩, ⟨13,9,true,(2243/8000)⟩, ⟨14,6,false,(442969/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123697/1000000),(30287/62500)), ((124109/1000000),(249559/500000)), ((147699/250000),(175167/200000)), ((5007/10000),(872689/1000000)), ((499919/1000000),(175167/200000)), ((269597/500000),(872689/1000000)), ((24833/200000),(442969/1000000)), ((269537/1000000),(642809/1000000)), ((13593/31250),(782891/1000000)), ((2243/8000),(347851/500000)), ((755299/1000000),1), ((123697/1000000),(235929/500000)), ((145341/1000000),(278223/500000)), ((144367/200000),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(782891/1000000)⟩, ⟨16,8,true,(13593/31250)⟩, ⟨17,9,false,(347851/500000)⟩, ⟨18,3,false,(872699/1000000)⟩, ⟨19,2,false,(175167/200000)⟩, ⟨20,4,false,(175167/200000)⟩, ⟨21,3,false,(872689/1000000)⟩, ⟨22,5,false,(872689/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((30931/250000),(24211/50000)), ((62083/500000),(15591/31250)), ((591211/1000000),(175167/200000)), ((5007/10000),(872689/1000000)), ((5007/10000),(175167/200000)), ((269597/500000),(872689/1000000)), ((24833/200000),(442969/1000000)), ((269537/1000000),(642809/1000000)), ((13593/31250),(782891/1000000)), ((2243/8000),(347851/500000)), ((755299/1000000),1), ((30931/250000),(58911/125000)), ((145341/1000000),(278223/500000)), ((144367/200000),1)]
def cutGroup3 : List Cut := [⟨23,1,true,(62083/500000)⟩, ⟨24,4,true,(5007/10000)⟩, ⟨25,0,true,(30931/250000)⟩, ⟨0,2,true,(591211/1000000)⟩, ⟨1,0,false,(24211/50000)⟩, ⟨3,11,false,(58911/125000)⟩, ⟨26,11,true,(30931/250000)⟩, ⟨4,1,false,(15591/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30931/250000),(24211/50000)), ((62083/500000),(15591/31250)), ((591211/1000000),(175167/200000)), ((5007/10000),(872689/1000000)), ((5007/10000),(175167/200000)), ((539677/1000000),(872603/1000000)), ((24837/200000),(442969/1000000)), ((269537/1000000),(160673/250000)), ((13593/31250),(782891/1000000)), ((2243/8000),(347851/500000)), ((755733/1000000),1), ((30931/250000),(58911/125000)), ((72917/500000),(55639/100000)), ((722509/1000000),1)]
def cutGroup4 : List Cut := [⟨5,5,true,(539677/1000000)⟩, ⟨6,12,true,(72917/500000)⟩, ⟨7,10,true,(755733/1000000)⟩, ⟨8,12,false,(55639/100000)⟩, ⟨9,5,false,(872603/1000000)⟩, ⟨9,13,true,(722509/1000000)⟩, ⟨10,6,true,(24837/200000)⟩, ⟨11,7,false,(160673/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30931/250000),(24211/50000)), ((62083/500000),(15591/31250)), ((591211/1000000),(175163/200000)), ((5007/10000),(872603/1000000)), ((5007/10000),(175167/200000)), ((539677/1000000),(872603/1000000)), ((24837/200000),(442853/1000000)), ((67391/250000),(160673/250000)), ((435057/1000000),(156567/200000)), ((140201/500000),(21729/31250)), ((755733/1000000),1), ((30931/250000),(58911/125000)), ((72917/500000),(55639/100000)), ((722509/1000000),1)]
def cutGroup5 : List Cut := [⟨12,7,true,(67391/250000)⟩, ⟨13,9,true,(140201/500000)⟩, ⟨14,6,false,(442853/1000000)⟩, ⟨15,8,false,(156567/200000)⟩, ⟨16,8,true,(435057/1000000)⟩, ⟨17,9,false,(21729/31250)⟩, ⟨18,3,false,(872603/1000000)⟩, ⟨19,2,false,(175163/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((30931/250000),(3873/8000)), ((24837/200000),(99771/200000)), ((147859/250000),(175163/200000)), ((500727/1000000),(872603/1000000)), ((5007/10000),(175163/200000)), ((539801/1000000),(872603/1000000)), ((24837/200000),(442853/1000000)), ((67391/250000),(160673/250000)), ((435057/1000000),(156567/200000)), ((140201/500000),(21729/31250)), ((755733/1000000),1), ((30931/250000),(58911/125000)), ((145963/1000000),(55639/100000)), ((722509/1000000),1)]
def cutGroup6 : List Cut := [⟨20,4,false,(175163/200000)⟩, ⟨23,1,true,(24837/200000)⟩, ⟨0,2,true,(147859/250000)⟩, ⟨1,0,false,(3873/8000)⟩, ⟨2,3,true,(500727/1000000)⟩, ⟨4,1,false,(99771/200000)⟩, ⟨5,5,true,(539801/1000000)⟩, ⟨6,12,true,(145963/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((30931/250000),(3873/8000)), ((24837/200000),(99771/200000)), ((147859/250000),(175163/200000)), ((500727/1000000),(872603/1000000)), ((5007/10000),(175163/200000)), ((539801/1000000),(872577/1000000)), ((24837/200000),(221409/500000)), ((67391/250000),(128533/200000)), ((435123/1000000),(156563/200000)), ((140201/500000),(21729/31250)), ((377971/500000),1), ((30931/250000),(58911/125000)), ((145963/1000000),(55637/100000)), ((180671/250000),1)]
def cutGroup7 : List Cut := [⟨7,10,true,(377971/500000)⟩, ⟨8,12,false,(55637/100000)⟩, ⟨9,5,false,(872577/1000000)⟩, ⟨9,13,true,(180671/250000)⟩, ⟨11,7,false,(128533/200000)⟩, ⟨14,6,false,(221409/500000)⟩, ⟨15,8,false,(156563/200000)⟩, ⟨16,8,true,(435123/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨17,9,false,(10863/15625)⟩, ⟨18,3,false,(872577/1000000)⟩, ⟨24,4,true,(500727/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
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
  exact coordinate_bounds p hbox hs hstate65


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppmmpp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppm
