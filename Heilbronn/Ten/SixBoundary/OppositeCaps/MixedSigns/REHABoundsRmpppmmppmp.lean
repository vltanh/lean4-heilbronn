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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmppm

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppmp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3223026313/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1433715847/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((41943632581/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-42134431173/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5032758661/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-18064500103/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((5856535447/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-121814435233/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht8 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((17033769/25000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((687500418819/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨148, false, (748853/1000000)⟩, ⟨389, false, (77313759903/125000000000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨345, false, (487714587093/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨14, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (49774711853/500000000000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (86674286577/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (164921095551/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((164921095551/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (748853/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((748853/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (77313759903/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((77313759903/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (175163/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((175163/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (797273493921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((797273493921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (872577/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((872577/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (487714587093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((487714587093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (109140067341/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((109140067341/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (109808253231/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((109808253231/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (164548585107/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((164548585107/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2586817581/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2586817581/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (432455083697/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((432455083697/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (872577/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((872577/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (65585505051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65585505051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (219069/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((219069/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (748853/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((748853/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (219069/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((219069/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (748853/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((748853/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (748853/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((748853/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (687500418819/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((687500418819/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41814599341/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41814599341/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (131171338039/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((131171338039/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (175163/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((175163/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41216854419/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41216854419/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (842719119/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((842719119/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (17033769/25000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((17033769/25000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33895311123/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33895311123/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (49774711853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-49774711853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (127423/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-127423/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (512285412907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-512285412907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (50557940469/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-50557940469/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (24837/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-24837/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (86674286577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86674286577/250000000000))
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
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 72, 47], ⟨37, false, (100763/200000)⟩⟩, ⟨.polynomial 1, [78, 74, 39], ⟨45, true, (285549/1000000)⟩⟩, ⟨.polynomial 2, [89, 64, 85, 81, 23], ⟨28, true, (54101/500000)⟩⟩, ⟨.polynomial 3, [85, 76, 84, 80, 23], ⟨36, true, (140777/1000000)⟩⟩, ⟨.polynomial 4, [85, 70, 84, 74, 25], ⟨15, true, (54101/500000)⟩⟩, ⟨.polynomial 5, [82, 76, 80, 78, 25], ⟨68, true, (6581/50000)⟩⟩, ⟨.polynomial 6, [84, 63, 82, 64, 33], ⟨147, true, (133483/1000000)⟩⟩, ⟨.polynomial 7, [88, 39, 2, 52, 11], ⟨59, true, (54081/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (54081/500000)⟩, ⟨147, true, (133483/1000000)⟩, ⟨68, true, (6581/50000)⟩, ⟨15, true, (54101/500000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨28, true, (54101/500000)⟩, ⟨45, true, (285549/1000000)⟩, ⟨37, false, (100763/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 54, 79, 55, 31], ⟨578, true, (103319/1000000)⟩⟩, ⟨.polynomial 9, [80, 45, 1, 46, 29], ⟨589, true, (10851/100000)⟩⟩, ⟨.polynomial 10, [68, 54, 65, 61, 24], ⟨146, true, (170099/1000000)⟩⟩, ⟨.polynomial 11, [71, 43, 65, 59, 22], ⟨139, true, (25501/125000)⟩⟩, ⟨.polynomial 12, [84, 53, 75, 59, 11], ⟨579, true, (51501/500000)⟩⟩, ⟨.polynomial 13, [10, 53, 75, 72, 21], ⟨38, true, (6781/62500)⟩⟩, ⟨.polynomial 14, [0, 51, 85, 63, 32], ⟨358, true, (99661/1000000)⟩⟩, ⟨.polynomial 15, [1, 44, 82, 55, 30], ⟨138, true, (987/8000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (987/8000)⟩, ⟨358, true, (99661/1000000)⟩, ⟨38, true, (6781/62500)⟩, ⟨579, true, (51501/500000)⟩, ⟨139, true, (25501/125000)⟩, ⟨146, true, (170099/1000000)⟩, ⟨589, true, (10851/100000)⟩, ⟨578, true, (103319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 6, 78, 48, 16], ⟨59, true, (27041/250000)⟩⟩, ⟨.polynomial 17, [77, 94, 61, 103, 72, 99, 36], ⟨236, true, (56177/500000)⟩⟩, ⟨.polynomial 18, [48, 99, 60, 13, 2, 90, 35], ⟨137, true, (6221/50000)⟩⟩, ⟨.polynomial 19, [49, 2, 47, 14, 48, 91, 36], ⟨179, true, (55897/500000)⟩⟩, ⟨.polynomial 20, [6, 74, 60, 105, 82, 80, 30], ⟨39, true, (303671/1000000)⟩⟩, ⟨.polynomial 20, [7, 75, 61, 106, 83, 81, 42], ⟨128, true, (298751/1000000)⟩⟩, ⟨.polynomial 21, [103, 75, 67, 106, 5, 4, 43], ⟨256, true, (61367/500000)⟩⟩, ⟨.polynomial 22, [99, 68, 86, 75, 97, 70, 46], ⟨479, true, (24703/250000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (24703/250000)⟩, ⟨256, true, (61367/500000)⟩, ⟨128, true, (298751/1000000)⟩, ⟨39, true, (303671/1000000)⟩, ⟨179, true, (55897/500000)⟩, ⟨137, true, (6221/50000)⟩, ⟨236, true, (56177/500000)⟩, ⟨59, true, (27041/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [92, 9, 54, 105, 91, 71, 28], ⟨78, true, (135067/1000000)⟩⟩, ⟨.polynomial 24, [23, 69, 98, 76, 102, 73, 47], ⟨456, true, (184823/1000000)⟩⟩, ⟨.polynomial 25, [99, 7, 91, 74, 98, 70, 48], ⟨567, true, (64923/500000)⟩⟩, ⟨.polynomial 26, [56, 23, 89, 71, 93, 70, 43], ⟨369, true, (75093/500000)⟩⟩, ⟨.polynomial 27, [14, 59, 68, 97, 90, 72, 49], ⟨168, true, (120267/1000000)⟩⟩, ⟨.polynomial 28, [15, 9, 69, 97, 8, 59, 44], ⟨137, true, (67451/500000)⟩⟩, ⟨.polynomial 29, [116, 60, 87, 97, 106, 8, 32], ⟨27, true, (106399/1000000)⟩⟩, ⟨.polynomial 30, [112, 61, 78, 98, 103, 15, 32], ⟨37, true, (151479/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (151479/1000000)⟩, ⟨27, true, (106399/1000000)⟩, ⟨137, true, (67451/500000)⟩, ⟨168, true, (120267/1000000)⟩, ⟨369, true, (75093/500000)⟩, ⟨567, true, (64923/500000)⟩, ⟨456, true, (184823/1000000)⟩, ⟨78, true, (135067/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [104, 61, 23, 98, 7, 64, 49], ⟨179, true, (114131/1000000)⟩⟩, ⟨.polynomial 32, [117, 106, 10], ⟨25, true, (154367/500000)⟩⟩, ⟨.polynomial 33, [30, 103, 78], ⟨13, true, (326777/1000000)⟩⟩, ⟨.polynomial 34, [31, 99, 7], ⟨39, true, (383963/1000000)⟩⟩, ⟨.polynomial 35, [113, 109, 10], ⟨45, true, (370823/1000000)⟩⟩, ⟨.polynomial 36, [114, 106, 26], ⟨14, true, (356099/1000000)⟩⟩, ⟨.polynomial 37, [114, 13, 71], ⟨48, true, (321067/1000000)⟩⟩, ⟨.polynomial 38, [112, 104, 12], ⟨57, true, (157923/500000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (157923/500000)⟩, ⟨48, true, (321067/1000000)⟩, ⟨14, true, (356099/1000000)⟩, ⟨45, true, (370823/1000000)⟩, ⟨39, true, (383963/1000000)⟩, ⟨13, true, (326777/1000000)⟩, ⟨25, true, (154367/500000)⟩, ⟨179, true, (114131/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨57, true, (157923/500000)⟩, ⟨48, true, (321067/1000000)⟩, ⟨14, true, (356099/1000000)⟩, ⟨45, true, (370823/1000000)⟩, ⟨39, true, (383963/1000000)⟩, ⟨13, true, (326777/1000000)⟩, ⟨25, true, (154367/500000)⟩, ⟨179, true, (114131/1000000)⟩, ⟨37, true, (151479/1000000)⟩, ⟨27, true, (106399/1000000)⟩, ⟨137, true, (67451/500000)⟩, ⟨168, true, (120267/1000000)⟩, ⟨456, true, (184823/1000000)⟩, ⟨78, true, (135067/1000000)⟩, ⟨479, true, (24703/250000)⟩, ⟨256, true, (61367/500000)⟩, ⟨236, true, (56177/500000)⟩, ⟨59, true, (27041/250000)⟩, ⟨138, true, (987/8000)⟩, ⟨358, true, (99661/1000000)⟩, ⟨38, true, (6781/62500)⟩, ⟨579, true, (51501/500000)⟩, ⟨139, true, (25501/125000)⟩, ⟨146, true, (170099/1000000)⟩, ⟨147, true, (133483/1000000)⟩, ⟨68, true, (6581/50000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨389, false, (77313759903/125000000000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨345, false, (487714587093/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 36, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 74, 75, 76, 77, 79, 80, 81, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 109, 111, 113, 116, 117, 121, 123, 124, 125, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [82, 25, 11], ⟨18, true, (344887/1000000)⟩⟩, ⟨.polynomial 40, [17, 72, 63], ⟨123, true, (149177/500000)⟩⟩, ⟨.polynomial 41, [40, 75, 26], ⟨127, false, (323047/500000)⟩⟩, ⟨.polynomial 42, [66, 64, 24], ⟨359, true, (144501/500000)⟩⟩, ⟨.polynomial 43, [57, 11, 56], ⟨189, true, (300131/1000000)⟩⟩, ⟨.polynomial 44, [83, 54], ⟨279, true, (67677/500000)⟩⟩, ⟨.polynomial 45, [8, 50], ⟨15, true, (23357/200000)⟩⟩, ⟨.polynomial 46, [5, 4], ⟨237, true, (109923/1000000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (109923/1000000)⟩, ⟨15, true, (23357/200000)⟩, ⟨279, true, (67677/500000)⟩, ⟨189, true, (300131/1000000)⟩, ⟨359, true, (144501/500000)⟩, ⟨127, false, (323047/500000)⟩, ⟨123, true, (149177/500000)⟩, ⟨18, true, (344887/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [4, 37], ⟨589, true, (11427/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [60, 82, 94, 18, 29, 84, 74], ⟨378, true, (761/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [61, 83, 95, 19, 12, 84], ⟨147, true, (7203/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 26, 95, 100, 92, 81, 65], ⟨169, true, (118387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 81, 91, 101, 99, 88, 8], ⟨356, true, (354043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 82, 92, 102, 21, 5, 74], ⟨367, true, (106313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 83, 93, 103, 14, 86, 35], ⟨567, true, (67057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [62, 78, 15, 23, 20, 45], ⟨137, false, (43227/100000)⟩⟩]
def state6 : List Endpoint := [⟨137, false, (43227/100000)⟩, ⟨567, true, (67057/500000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨356, true, (354043/1000000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨147, true, (7203/50000)⟩, ⟨378, true, (761/8000)⟩, ⟨589, true, (11427/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [63, 79, 16, 24, 9, 80], ⟨157, true, (197147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 80, 17, 25, 100, 36], ⟨578, true, (54817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 81, 18, 26, 99, 40, 72], ⟨179, true, (16629/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 81, 101, 45, 32, 9, 72], ⟨678, true, (49633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 82, 102, 46, 98, 81, 1], ⟨679, true, (127967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 83, 103, 47, 98, 81, 16], ⟨689, true, (171191/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 34, 106, 108, 23, 105], ⟨68, true, (13731/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [67, 35, 107, 109, 71, 56], ⟨346, false, (166823/250000)⟩⟩]
def state7 : List Endpoint := [⟨346, false, (166823/250000)⟩, ⟨68, true, (13731/100000)⟩, ⟨689, true, (171191/500000)⟩, ⟨679, true, (127967/1000000)⟩, ⟨678, true, (49633/500000)⟩, ⟨179, true, (16629/125000)⟩, ⟨578, true, (54817/500000)⟩, ⟨157, true, (197147/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [68, 36, 108, 110, 71, 92], ⟨356, false, (622069/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [69, 37, 109, 111, 67, 83], ⟨568, false, (9791/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 8, 39, 26, 107, 80, 21], ⟨179, true, (83829/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 38, 4, 109, 118, 25, 102], ⟨236, true, (130653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 6, 107, 5, 31, 86, 85], ⟨456, true, (12597/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [69, 81, 107, 42, 32, 87, 86], ⟨457, true, (24497/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 44, 24, 103, 105, 95, 90], ⟨378, true, (112999/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [66, 19, 100, 102, 106, 49, 91], ⟨368, true, (2593/20000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (2593/20000)⟩, ⟨378, true, (112999/1000000)⟩, ⟨457, true, (24497/200000)⟩, ⟨456, true, (12597/62500)⟩, ⟨236, true, (130653/1000000)⟩, ⟨179, true, (83829/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨356, false, (622069/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (2593/20000)⟩, ⟨378, true, (112999/1000000)⟩, ⟨457, true, (24497/200000)⟩, ⟨456, true, (12597/62500)⟩, ⟨236, true, (130653/1000000)⟩, ⟨179, true, (83829/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨356, false, (622069/1000000)⟩, ⟨346, false, (166823/250000)⟩, ⟨68, true, (13731/100000)⟩, ⟨679, true, (127967/1000000)⟩, ⟨678, true, (49633/500000)⟩, ⟨578, true, (54817/500000)⟩, ⟨157, true, (197147/1000000)⟩, ⟨137, false, (43227/100000)⟩, ⟨567, true, (67057/500000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨356, true, (354043/1000000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨147, true, (7203/50000)⟩, ⟨589, true, (11427/100000)⟩, ⟨359, true, (144501/500000)⟩, ⟨123, true, (149177/500000)⟩, ⟨18, true, (344887/1000000)⟩, ⟨39, true, (383963/1000000)⟩, ⟨13, true, (326777/1000000)⟩, ⟨25, true, (154367/500000)⟩, ⟨137, true, (67451/500000)⟩, ⟨168, true, (120267/1000000)⟩, ⟨479, true, (24703/250000)⟩, ⟨59, true, (27041/250000)⟩, ⟨358, true, (99661/1000000)⟩, ⟨38, true, (6781/62500)⟩, ⟨146, true, (170099/1000000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 28, 30, 31, 36, 37, 38, 42, 43, 46, 49, 51, 52, 55, 58, 59, 60, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 19, 27, 68, 21, 60, 57], ⟨579, true, (125359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 30, 64, 69, 65, 34, 19], ⟨167, true, (52477/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 17, 18, 67, 69, 63, 60], ⟨478, true, (120807/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [39, 59, 15, 16, 78, 25, 77], ⟨237, true, (141279/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 60, 16, 17, 21, 68, 4], ⟨367, true, (131203/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 16, 17, 20, 89, 39, 37], ⟨37, true, (41379/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [41, 61, 11, 62, 29, 82], ⟨78, true, (140023/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [42, 62, 12, 63, 86, 52], ⟨79, false, (78441/125000)⟩⟩]
def state9 : List Endpoint := [⟨79, false, (78441/125000)⟩, ⟨78, true, (140023/1000000)⟩, ⟨37, true, (41379/200000)⟩, ⟨367, true, (131203/1000000)⟩, ⟨237, true, (141279/1000000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨167, true, (52477/500000)⟩, ⟨579, true, (125359/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [86, 3], ⟨35, true, (731053/1000000)⟩⟩, ⟨.polynomial 49, [87, 20], ⟨58, true, (174779/250000)⟩⟩, ⟨.polynomial 50, [88, 21], ⟨89, true, (174779/250000)⟩⟩, ⟨.polynomial 51, [70, 9], ⟨124, true, (176201/250000)⟩⟩, ⟨.polynomial 52, [6, 94, 80], ⟨34, true, (78579/200000)⟩⟩, ⟨.polynomial 0, [65, 7, 78], ⟨57, false, (7199/12500)⟩⟩, ⟨.polynomial 1, [97, 95, 17], ⟨45, true, (12111/31250)⟩⟩, ⟨.polynomial 53, [97, 8, 12], ⟨48, true, (35383/100000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (35383/100000)⟩, ⟨45, true, (12111/31250)⟩, ⟨57, false, (7199/12500)⟩, ⟨34, true, (78579/200000)⟩, ⟨124, true, (176201/250000)⟩, ⟨89, true, (174779/250000)⟩, ⟨58, true, (174779/250000)⟩, ⟨35, true, (731053/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [97, 94, 31], ⟨57, true, (160057/500000)⟩⟩, ⟨.polynomial 55, [97, 95, 15], ⟨17, true, (145477/500000)⟩⟩, ⟨.polynomial 56, [98, 27, 46], ⟨18, true, (350577/1000000)⟩⟩, ⟨.polynomial 57, [97, 96, 29], ⟨79, true, (313967/1000000)⟩⟩, ⟨.polynomial 58, [16, 92, 85], ⟨235, true, (327279/1000000)⟩⟩, ⟨.polynomial 59, [25, 92, 85], ⟨123, true, (316653/1000000)⟩⟩, ⟨.polynomial 60, [93, 92, 40], ⟨129, true, (304387/1000000)⟩⟩, ⟨.polynomial 61, [88, 86, 22], ⟨359, true, (311359/1000000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (311359/1000000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨123, true, (316653/1000000)⟩, ⟨235, true, (327279/1000000)⟩, ⟨79, true, (313967/1000000)⟩, ⟨18, true, (350577/1000000)⟩, ⟨17, true, (145477/500000)⟩, ⟨57, true, (160057/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [25, 87, 79], ⟨389, true, (298999/1000000)⟩⟩, ⟨.polynomial 63, [84, 22, 36], ⟨468, true, (313073/1000000)⟩⟩, ⟨.polynomial 64, [82, 31, 81], ⟨189, true, (176829/500000)⟩⟩, ⟨.polynomial 2, [115, 16, 112, 59, 77], ⟨28, true, (113941/1000000)⟩⟩, ⟨.polynomial 3, [15, 109, 19, 111, 77], ⟨36, true, (152039/1000000)⟩⟩, ⟨.polynomial 4, [20, 108, 54, 59, 79], ⟨15, true, (123561/1000000)⟩⟩, ⟨.polynomial 5, [113, 20, 14, 111, 79], ⟨68, true, (71217/500000)⟩⟩, ⟨.polynomial 7, [22, 88, 1, 7, 68], ⟨59, true, (24311/200000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (24311/200000)⟩, ⟨68, true, (71217/500000)⟩, ⟨15, true, (123561/1000000)⟩, ⟨36, true, (152039/1000000)⟩, ⟨28, true, (113941/1000000)⟩, ⟨189, true, (176829/500000)⟩, ⟨468, true, (313073/1000000)⟩, ⟨389, true, (298999/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [15, 63, 22, 97, 84], ⟨578, true, (110663/1000000)⟩⟩, ⟨.polynomial 65, [16, 9, 1, 98, 85], ⟨579, true, (12671/100000)⟩⟩, ⟨.polynomial 10, [22, 98, 105, 103, 78], ⟨146, true, (171631/1000000)⟩⟩, ⟨.polynomial 13, [7, 10, 24, 109, 75], ⟨38, true, (28371/250000)⟩⟩, ⟨.polynomial 14, [0, 97, 26, 103, 84], ⟨358, true, (25229/250000)⟩⟩, ⟨.polynomial 15, [1, 10, 18, 12, 82], ⟨138, true, (165423/1000000)⟩⟩, ⟨.polynomial 18, [94, 29, 39, 8, 0, 21, 85], ⟨137, true, (153951/1000000)⟩⟩, ⟨.polynomial 66, [30, 16, 15, 126, 7, 17, 89], ⟨125, true, (346733/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (346733/1000000)⟩, ⟨137, true, (153951/1000000)⟩, ⟨138, true, (165423/1000000)⟩, ⟨358, true, (25229/250000)⟩, ⟨38, true, (28371/250000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨579, true, (12671/100000)⟩, ⟨578, true, (110663/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨125, true, (346733/1000000)⟩, ⟨137, true, (153951/1000000)⟩, ⟨358, true, (25229/250000)⟩, ⟨38, true, (28371/250000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨579, true, (12671/100000)⟩, ⟨578, true, (110663/1000000)⟩, ⟨59, true, (24311/200000)⟩, ⟨68, true, (71217/500000)⟩, ⟨36, true, (152039/1000000)⟩, ⟨189, true, (176829/500000)⟩, ⟨468, true, (313073/1000000)⟩, ⟨389, true, (298999/1000000)⟩, ⟨359, true, (311359/1000000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨123, true, (316653/1000000)⟩, ⟨235, true, (327279/1000000)⟩, ⟨79, true, (313967/1000000)⟩, ⟨17, true, (145477/500000)⟩, ⟨57, true, (160057/500000)⟩, ⟨48, true, (35383/100000)⟩, ⟨45, true, (12111/31250)⟩, ⟨57, false, (7199/12500)⟩, ⟨89, true, (174779/250000)⟩, ⟨58, true, (174779/250000)⟩, ⟨35, true, (731053/1000000)⟩, ⟨79, false, (78441/125000)⟩, ⟨37, true, (41379/200000)⟩, ⟨367, true, (131203/1000000)⟩, ⟨237, true, (141279/1000000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨368, true, (2593/20000)⟩, ⟨378, true, (112999/1000000)⟩, ⟨457, true, (24497/200000)⟩, ⟨456, true, (12597/62500)⟩, ⟨236, true, (130653/1000000)⟩, ⟨179, true, (83829/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨356, false, (622069/1000000)⟩, ⟨346, false, (166823/250000)⟩, ⟨678, true, (49633/500000)⟩, ⟨137, false, (43227/100000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨589, true, (11427/100000)⟩, ⟨39, true, (383963/1000000)⟩, ⟨25, true, (154367/500000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 54, 58, 60, 64, 66, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [25, 77, 13, 89, 7, 35, 59], ⟨256, true, (2108/15625)⟩⟩, ⟨.polynomial 67, [84, 3, 41, 26, 9, 74, 39], ⟨78, true, (76519/500000)⟩⟩, ⟨.polynomial 25, [88, 3, 85, 76, 21, 74, 62], ⟨567, true, (139863/1000000)⟩⟩, ⟨.polynomial 26, [13, 12, 26, 75, 87, 34, 58], ⟨369, true, (174727/1000000)⟩⟩, ⟨.polynomial 68, [25, 36, 73, 31, 24, 77, 60], ⟨347, true, (54743/500000)⟩⟩, ⟨.polynomial 69, [5, 76, 71, 34, 19, 78, 46], ⟨259, true, (170479/1000000)⟩⟩, ⟨.polynomial 70, [49, 93, 29, 39, 13, 36, 62], ⟨479, true, (126607/1000000)⟩⟩, ⟨.polynomial 27, [10, 49, 19, 92, 30, 79, 66], ⟨168, true, (6353/50000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (6353/50000)⟩, ⟨479, true, (126607/1000000)⟩, ⟨259, true, (170479/1000000)⟩, ⟨347, true, (54743/500000)⟩, ⟨369, true, (174727/1000000)⟩, ⟨567, true, (139863/1000000)⟩, ⟨78, true, (76519/500000)⟩, ⟨256, true, (2108/15625)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [11, 44, 20, 26, 52, 73, 62], ⟨137, true, (161741/1000000)⟩⟩, ⟨.polynomial 71, [100, 14, 25, 26, 54, 80, 70], ⟨279, true, (163563/1000000)⟩⟩, ⟨.polynomial 32, [99, 96, 9], ⟨25, true, (20057/62500)⟩⟩, ⟨.polynomial 72, [38, 98, 6], ⟨34, true, (409381/1000000)⟩⟩, ⟨.polynomial 37, [99, 10, 42], ⟨48, true, (73369/200000)⟩⟩, ⟨.polynomial 38, [99, 96, 10], ⟨57, true, (325863/1000000)⟩⟩, ⟨.polynomial 42, [87, 85, 19], ⟨359, true, (31271/100000)⟩⟩, ⟨.polynomial 73, [12, 21, 55], ⟨568, true, (10931/31250)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (10931/31250)⟩, ⟨359, true, (31271/100000)⟩, ⟨57, true, (325863/1000000)⟩, ⟨48, true, (73369/200000)⟩, ⟨34, true, (409381/1000000)⟩, ⟨25, true, (20057/62500)⟩, ⟨279, true, (163563/1000000)⟩, ⟨137, true, (161741/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [34, 38], ⟨15, true, (25431/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [80, 16, 103, 106, 101, 31, 83], ⟨169, true, (30463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 95, 100, 107, 43, 34, 3], ⟨356, true, (389149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 96, 101, 108, 5, 98, 24], ⟨567, true, (140069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [81, 93, 6, 47, 81], ⟨37, false, (57119/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 94, 7, 48, 4, 95], ⟨157, true, (204107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 95, 8, 49, 46, 24], ⟨578, true, (13973/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 95, 108, 32, 21, 55, 88], ⟨678, true, (104349/1000000)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (104349/1000000)⟩, ⟨578, true, (13973/125000)⟩, ⟨157, true, (204107/1000000)⟩, ⟨37, false, (57119/125000)⟩, ⟨567, true, (140069/1000000)⟩, ⟨356, true, (389149/1000000)⟩, ⟨169, true, (30463/250000)⟩, ⟨15, true, (25431/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 96, 109, 33, 41, 95, 60], ⟨679, true, (141639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 97, 110, 34, 48, 37, 35], ⟨689, true, (184203/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [84, 60, 112, 114, 14, 51], ⟨36, true, (154269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [85, 61, 113, 115, 14, 51], ⟨68, true, (28839/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [50, 8, 111, 114, 119, 44, 57], ⟨236, true, (138627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [85, 13, 1, 115, 36, 52], ⟨69, true, (471/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 7, 28, 16, 114, 96, 40], ⟨179, true, (189931/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [57, 6, 1, 114, 34, 63, 43], ⟨368, true, (140673/1000000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (140673/1000000)⟩, ⟨179, true, (189931/1000000)⟩, ⟨69, true, (471/5000)⟩, ⟨236, true, (138627/1000000)⟩, ⟨68, true, (28839/200000)⟩, ⟨36, true, (154269/1000000)⟩, ⟨689, true, (184203/500000)⟩, ⟨679, true, (141639/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨368, true, (140673/1000000)⟩, ⟨179, true, (189931/1000000)⟩, ⟨69, true, (471/5000)⟩, ⟨236, true, (138627/1000000)⟩, ⟨68, true, (28839/200000)⟩, ⟨36, true, (154269/1000000)⟩, ⟨689, true, (184203/500000)⟩, ⟨679, true, (141639/1000000)⟩, ⟨678, true, (104349/1000000)⟩, ⟨578, true, (13973/125000)⟩, ⟨157, true, (204107/1000000)⟩, ⟨37, false, (57119/125000)⟩, ⟨567, true, (140069/1000000)⟩, ⟨356, true, (389149/1000000)⟩, ⟨169, true, (30463/250000)⟩, ⟨359, true, (31271/100000)⟩, ⟨25, true, (20057/62500)⟩, ⟨279, true, (163563/1000000)⟩, ⟨137, true, (161741/1000000)⟩, ⟨168, true, (6353/50000)⟩, ⟨479, true, (126607/1000000)⟩, ⟨259, true, (170479/1000000)⟩, ⟨347, true, (54743/500000)⟩, ⟨369, true, (174727/1000000)⟩, ⟨78, true, (76519/500000)⟩, ⟨358, true, (25229/250000)⟩, ⟨38, true, (28371/250000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨59, true, (24311/200000)⟩, ⟨468, true, (313073/1000000)⟩, ⟨389, true, (298999/1000000)⟩, ⟨123, true, (316653/1000000)⟩, ⟨235, true, (327279/1000000)⟩, ⟨45, true, (12111/31250)⟩, ⟨35, true, (731053/1000000)⟩, ⟨367, true, (131203/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨356, false, (622069/1000000)⟩, ⟨346, false, (166823/250000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 39, 43, 44, 47, 48, 53, 57, 60, 69, 70, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [47, 6, 2, 4, 33, 61, 60], ⟨456, true, (54209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [47, 65, 71, 4, 22, 16, 59], ⟨569, true, (135141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 22, 19, 74, 75, 69, 32], ⟨378, true, (2303/20000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [41, 62, 38, 25, 18, 63, 1], ⟨579, true, (26107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 24, 67, 26, 68, 31, 18], ⟨167, true, (53067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [42, 17, 40, 70, 72, 66, 34], ⟨478, true, (125901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 63, 15, 16, 38, 37, 79], ⟨237, true, (7487/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 64, 16, 17, 20, 71, 7], ⟨367, true, (691/5000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (691/5000)⟩, ⟨237, true, (7487/50000)⟩, ⟨478, true, (125901/1000000)⟩, ⟨167, true, (53067/500000)⟩, ⟨579, true, (26107/200000)⟩, ⟨378, true, (2303/20000)⟩, ⟨569, true, (135141/1000000)⟩, ⟨456, true, (54209/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 16, 17, 20, 42, 13, 34], ⟨37, true, (559/2500)⟩⟩, ⟨.polynomial 48, [83, 1], ⟨35, true, (14761/20000)⟩⟩, ⟨.polynomial 49, [84, 18], ⟨58, true, (704199/1000000)⟩⟩, ⟨.polynomial 50, [85, 19], ⟨89, true, (704199/1000000)⟩⟩, ⟨.polynomial 51, [71, 7], ⟨124, true, (11031/15625)⟩⟩, ⟨.polynomial 0, [67, 4, 78], ⟨57, false, (111843/200000)⟩⟩, ⟨.polynomial 75, [19, 90, 78], ⟨13, true, (340269/1000000)⟩⟩, ⟨.polynomial 76, [20, 17, 38], ⟨39, true, (105799/250000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (105799/250000)⟩, ⟨13, true, (340269/1000000)⟩, ⟨57, false, (111843/200000)⟩, ⟨124, true, (11031/15625)⟩, ⟨89, true, (704199/1000000)⟩, ⟨58, true, (704199/1000000)⟩, ⟨35, true, (14761/20000)⟩, ⟨37, true, (559/2500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [95, 93, 15], ⟨45, true, (100709/250000)⟩⟩, ⟨.polynomial 53, [95, 41, 11], ⟨48, true, (371939/1000000)⟩⟩, ⟨.polynomial 54, [95, 92, 30], ⟨57, true, (326069/1000000)⟩⟩, ⟨.polynomial 55, [95, 93, 14], ⟨17, true, (146067/500000)⟩⟩, ⟨.polynomial 56, [96, 24, 39], ⟨18, true, (72851/200000)⟩⟩, ⟨.polynomial 57, [95, 23, 28], ⟨79, true, (328839/1000000)⟩⟩, ⟨.polynomial 58, [15, 93, 87], ⟨235, true, (16787/50000)⟩⟩, ⟨.polynomial 59, [26, 93, 87], ⟨123, true, (324627/1000000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (324627/1000000)⟩, ⟨235, true, (16787/50000)⟩, ⟨79, true, (328839/1000000)⟩, ⟨18, true, (72851/200000)⟩, ⟨17, true, (146067/500000)⟩, ⟨57, true, (326069/1000000)⟩, ⟨48, true, (371939/1000000)⟩, ⟨45, true, (100709/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [89, 87, 20], ⟨359, true, (63307/200000)⟩⟩, ⟨.polynomial 62, [22, 88, 81], ⟨389, true, (6023/20000)⟩⟩, ⟨.polynomial 63, [85, 20, 34], ⟨468, true, (1293/4000)⟩⟩, ⟨.polynomial 64, [84, 28, 83], ⟨189, true, (375931/1000000)⟩⟩, ⟨.polynomial 77, [110, 17, 44, 54, 82], ⟨28, true, (58179/500000)⟩⟩, ⟨.polynomial 4, [19, 104, 14, 57, 81], ⟨15, true, (131533/1000000)⟩⟩, ⟨.polynomial 78, [20, 104, 21, 107, 16], ⟨36, true, (79963/500000)⟩⟩, ⟨.polynomial 5, [110, 20, 13, 108, 82], ⟨68, true, (36393/250000)⟩⟩]
def state21 : List Endpoint := [⟨68, true, (36393/250000)⟩, ⟨36, true, (79963/500000)⟩, ⟨15, true, (131533/1000000)⟩, ⟨28, true, (58179/500000)⟩, ⟨189, true, (375931/1000000)⟩, ⟨468, true, (1293/4000)⟩, ⟨389, true, (6023/20000)⟩, ⟨359, true, (63307/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 79, [109, 20, 60, 0, 81], ⟨69, true, (9493/100000)⟩⟩, ⟨.polynomial 80, [23, 94, 16, 58, 82], ⟨345, true, (62361/500000)⟩⟩, ⟨.polynomial 7, [24, 92, 4, 9, 74], ⟨59, true, (125909/1000000)⟩⟩, ⟨.polynomial 10, [22, 99, 105, 103, 81], ⟨146, true, (171799/1000000)⟩⟩, ⟨.polynomial 81, [17, 33, 60, 101, 47], ⟨578, true, (56657/500000)⟩⟩, ⟨.polynomial 12, [18, 100, 15, 102, 48], ⟨579, true, (16661/125000)⟩⟩, ⟨.polynomial 13, [9, 12, 26, 111, 80], ⟨38, true, (5757/50000)⟩⟩, ⟨.polynomial 14, [0, 100, 28, 106, 89], ⟨358, true, (101753/1000000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (101753/1000000)⟩, ⟨38, true, (5757/50000)⟩, ⟨579, true, (16661/125000)⟩, ⟨578, true, (56657/500000)⟩, ⟨146, true, (171799/1000000)⟩, ⟨59, true, (125909/1000000)⟩, ⟨345, true, (62361/500000)⟩, ⟨69, true, (9493/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨358, true, (101753/1000000)⟩, ⟨38, true, (5757/50000)⟩, ⟨579, true, (16661/125000)⟩, ⟨578, true, (56657/500000)⟩, ⟨146, true, (171799/1000000)⟩, ⟨59, true, (125909/1000000)⟩, ⟨345, true, (62361/500000)⟩, ⟨69, true, (9493/100000)⟩, ⟨68, true, (36393/250000)⟩, ⟨36, true, (79963/500000)⟩, ⟨189, true, (375931/1000000)⟩, ⟨468, true, (1293/4000)⟩, ⟨389, true, (6023/20000)⟩, ⟨359, true, (63307/200000)⟩, ⟨123, true, (324627/1000000)⟩, ⟨235, true, (16787/50000)⟩, ⟨79, true, (328839/1000000)⟩, ⟨18, true, (72851/200000)⟩, ⟨17, true, (146067/500000)⟩, ⟨57, true, (326069/1000000)⟩, ⟨48, true, (371939/1000000)⟩, ⟨45, true, (100709/250000)⟩, ⟨39, true, (105799/250000)⟩, ⟨57, false, (111843/200000)⟩, ⟨89, true, (704199/1000000)⟩, ⟨58, true, (704199/1000000)⟩, ⟨35, true, (14761/20000)⟩, ⟨37, true, (559/2500)⟩, ⟨367, true, (691/5000)⟩, ⟨237, true, (7487/50000)⟩, ⟨478, true, (125901/1000000)⟩, ⟨378, true, (2303/20000)⟩, ⟨456, true, (54209/250000)⟩, ⟨368, true, (140673/1000000)⟩, ⟨179, true, (189931/1000000)⟩, ⟨236, true, (138627/1000000)⟩, ⟨679, true, (141639/1000000)⟩, ⟨678, true, (104349/1000000)⟩, ⟨169, true, (30463/250000)⟩, ⟨25, true, (20057/62500)⟩, ⟨137, true, (161741/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨356, false, (622069/1000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 41, 43, 47, 48, 54, 56, 58, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [26, 72, 13, 83, 5, 35, 55], ⟨256, true, (69073/500000)⟩⟩, ⟨.polynomial 67, [78, 1, 38, 27, 9, 69, 43], ⟨78, true, (160779/1000000)⟩⟩, ⟨.polynomial 25, [82, 42, 79, 71, 21, 69, 58], ⟨567, true, (35453/250000)⟩⟩, ⟨.polynomial 26, [13, 12, 27, 70, 81, 36, 54], ⟨369, true, (23151/125000)⟩⟩, ⟨.polynomial 68, [25, 35, 68, 31, 24, 72, 56], ⟨347, true, (116141/1000000)⟩⟩, ⟨.polynomial 82, [22, 7, 15, 24, 83, 8, 55], ⟨157, true, (103659/500000)⟩⟩, ⟨.polynomial 27, [7, 44, 18, 85, 30, 73, 61], ⟨168, true, (2009/15625)⟩⟩, ⟨.polynomial 28, [8, 41, 19, 25, 29, 67, 57], ⟨137, true, (42567/250000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (42567/250000)⟩, ⟨168, true, (2009/15625)⟩, ⟨157, true, (103659/500000)⟩, ⟨347, true, (116141/1000000)⟩, ⟨369, true, (23151/125000)⟩, ⟨567, true, (35453/250000)⟩, ⟨78, true, (160779/1000000)⟩, ⟨256, true, (69073/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [93, 10, 23, 24, 47, 74, 65], ⟨279, true, (174289/1000000)⟩⟩, ⟨.polynomial 83, [30, 68, 73, 25, 29, 11, 61], ⟨479, true, (33557/250000)⟩⟩, ⟨.polynomial 32, [93, 90, 9], ⟨25, true, (162073/500000)⟩⟩, ⟨.polynomial 33, [20, 90, 78], ⟨13, true, (172963/500000)⟩⟩, ⟨.polynomial 37, [93, 10, 42], ⟨48, true, (2373/6250)⟩⟩, ⟨.polynomial 38, [93, 90, 10], ⟨57, true, (81953/250000)⟩⟩, ⟨.polynomial 84, [91, 21, 50], ⟨79, true, (329569/1000000)⟩⟩, ⟨.polynomial 85, [13, 65, 74], ⟨79, false, (622497/1000000)⟩⟩]
def state24 : List Endpoint := [⟨79, false, (622497/1000000)⟩, ⟨79, true, (329569/1000000)⟩, ⟨57, true, (81953/250000)⟩, ⟨48, true, (2373/6250)⟩, ⟨13, true, (172963/500000)⟩, ⟨25, true, (162073/500000)⟩, ⟨479, true, (33557/250000)⟩, ⟨279, true, (174289/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [84, 82, 18], ⟨359, true, (39911/125000)⟩⟩, ⟨.polynomial 73, [14, 20, 54], ⟨568, true, (14379/40000)⟩⟩, ⟨.polynomial 86, [24], ⟨135, false, (437639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 91, 26, 102, 45, 34, 2], ⟨356, true, (198097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [77, 88, 6, 47, 77], ⟨37, false, (455003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 88, 100, 30, 19, 52, 81], ⟨678, true, (105751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 89, 101, 31, 7, 88, 56], ⟨679, true, (150181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [79, 90, 102, 32, 47, 35, 33], ⟨689, true, (47067/125000)⟩⟩]
def state25 : List Endpoint := [⟨689, true, (47067/125000)⟩, ⟨679, true, (150181/1000000)⟩, ⟨678, true, (105751/1000000)⟩, ⟨37, false, (455003/1000000)⟩, ⟨356, true, (198097/500000)⟩, ⟨135, false, (437639/500000)⟩, ⟨568, true, (14379/40000)⟩, ⟨359, true, (39911/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 56, 104, 106, 11, 49], ⟨68, true, (146619/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [79, 57, 105, 107, 82, 31], ⟨356, false, (155499/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [49, 23, 103, 106, 111, 41, 55], ⟨236, true, (35701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [79, 9, 2, 107, 32, 51], ⟨69, true, (23951/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [80, 10, 3, 108, 106, 89, 38], ⟨169, true, (123027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 32, 27, 15, 107, 90, 39], ⟨179, true, (198843/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [14, 7, 2, 107, 31, 61, 42], ⟨368, true, (142931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [81, 7, 3, 6, 52, 95, 94], ⟨456, true, (28267/125000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (28267/125000)⟩, ⟨368, true, (142931/1000000)⟩, ⟨179, true, (198843/1000000)⟩, ⟨169, true, (123027/1000000)⟩, ⟨69, true, (23951/250000)⟩, ⟨236, true, (35701/250000)⟩, ⟨356, false, (155499/250000)⟩, ⟨68, true, (146619/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨456, true, (28267/125000)⟩, ⟨368, true, (142931/1000000)⟩, ⟨179, true, (198843/1000000)⟩, ⟨169, true, (123027/1000000)⟩, ⟨69, true, (23951/250000)⟩, ⟨236, true, (35701/250000)⟩, ⟨356, false, (155499/250000)⟩, ⟨68, true, (146619/1000000)⟩, ⟨679, true, (150181/1000000)⟩, ⟨678, true, (105751/1000000)⟩, ⟨37, false, (455003/1000000)⟩, ⟨356, true, (198097/500000)⟩, ⟨135, false, (437639/500000)⟩, ⟨359, true, (39911/125000)⟩, ⟨57, true, (81953/250000)⟩, ⟨13, true, (172963/500000)⟩, ⟨25, true, (162073/500000)⟩, ⟨479, true, (33557/250000)⟩, ⟨279, true, (174289/1000000)⟩, ⟨137, true, (42567/250000)⟩, ⟨168, true, (2009/15625)⟩, ⟨157, true, (103659/500000)⟩, ⟨347, true, (116141/1000000)⟩, ⟨369, true, (23151/125000)⟩, ⟨567, true, (35453/250000)⟩, ⟨78, true, (160779/1000000)⟩, ⟨358, true, (101753/1000000)⟩, ⟨38, true, (5757/50000)⟩, ⟨578, true, (56657/500000)⟩, ⟨146, true, (171799/1000000)⟩, ⟨59, true, (125909/1000000)⟩, ⟨36, true, (79963/500000)⟩, ⟨468, true, (1293/4000)⟩, ⟨389, true, (6023/20000)⟩, ⟨123, true, (324627/1000000)⟩, ⟨235, true, (16787/50000)⟩, ⟨35, true, (14761/20000)⟩, ⟨367, true, (691/5000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 41, 43, 44, 46, 47, 58, 60, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [43, 17, 18, 71, 72, 66, 33], ⟨378, true, (115381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 18, 63, 23, 64, 30, 4], ⟨167, true, (21313/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 26, 39, 66, 68, 62, 34], ⟨478, true, (63713/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [42, 59, 31, 24, 38, 37, 75], ⟨237, true, (30441/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 60, 32, 25, 15, 67, 5], ⟨367, true, (139747/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 14, 33, 29, 41, 36, 32], ⟨37, true, (114181/500000)⟩⟩, ⟨.polynomial 48, [79, 1], ⟨35, true, (739597/1000000)⟩⟩, ⟨.polynomial 49, [80, 16], ⟨58, true, (705601/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (705601/1000000)⟩, ⟨35, true, (739597/1000000)⟩, ⟨37, true, (114181/500000)⟩, ⟨367, true, (139747/1000000)⟩, ⟨237, true, (30441/200000)⟩, ⟨478, true, (63713/500000)⟩, ⟨167, true, (21313/200000)⟩, ⟨378, true, (115381/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [81, 17], ⟨89, true, (705601/1000000)⟩⟩, ⟨.polynomial 51, [67, 7], ⟨124, true, (141283/200000)⟩⟩, ⟨.polynomial 0, [63, 4, 74], ⟨57, false, (554453/1000000)⟩⟩, ⟨.polynomial 76, [42, 15, 34], ⟨39, true, (220469/500000)⟩⟩, ⟨.polynomial 1, [90, 88, 12], ⟨45, true, (51517/125000)⟩⟩, ⟨.polynomial 53, [90, 38, 10], ⟨48, true, (76241/200000)⟩⟩, ⟨.polynomial 55, [89, 87, 12], ⟨17, true, (58513/200000)⟩⟩, ⟨.polynomial 56, [90, 22, 35], ⟨18, true, (73639/200000)⟩⟩]
def state28 : List Endpoint := [⟨18, true, (73639/200000)⟩, ⟨17, true, (58513/200000)⟩, ⟨48, true, (76241/200000)⟩, ⟨45, true, (51517/125000)⟩, ⟨39, true, (220469/500000)⟩, ⟨57, false, (554453/1000000)⟩, ⟨124, true, (141283/200000)⟩, ⟨89, true, (705601/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [89, 20, 24], ⟨79, true, (67797/200000)⟩⟩, ⟨.polynomial 58, [13, 87, 81], ⟨235, true, (67641/200000)⟩⟩, ⟨.polynomial 59, [23, 87, 81], ⟨123, true, (82201/250000)⟩⟩, ⟨.polynomial 62, [18, 81, 74], ⟨389, true, (301381/1000000)⟩⟩, ⟨.polynomial 63, [78, 17, 29], ⟨468, true, (326177/1000000)⟩⟩, ⟨.polynomial 64, [77, 23, 76], ⟨189, true, (384843/1000000)⟩⟩, ⟨.polynomial 77, [103, 14, 38, 49, 75], ⟨28, true, (117539/1000000)⟩⟩, ⟨.polynomial 4, [16, 97, 38, 53, 74], ⟨15, true, (16791/125000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (16791/125000)⟩, ⟨28, true, (117539/1000000)⟩, ⟨189, true, (384843/1000000)⟩, ⟨468, true, (326177/1000000)⟩, ⟨389, true, (301381/1000000)⟩, ⟨123, true, (82201/250000)⟩, ⟨235, true, (67641/200000)⟩, ⟨79, true, (67797/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [17, 97, 18, 100, 13], ⟨36, true, (81179/500000)⟩⟩, ⟨.polynomial 5, [103, 17, 11, 101, 75], ⟨68, true, (29403/200000)⟩⟩, ⟨.polynomial 79, [102, 17, 56, 0, 74], ⟨69, true, (9601/100000)⟩⟩, ⟨.polynomial 80, [20, 87, 14, 53, 75], ⟨345, true, (126351/1000000)⟩⟩, ⟨.polynomial 7, [21, 85, 4, 41, 40], ⟨59, true, (3987/31250)⟩⟩, ⟨.polynomial 10, [19, 92, 98, 96, 74], ⟨146, true, (8593/50000)⟩⟩, ⟨.polynomial 81, [44, 29, 55, 94, 40], ⟨578, true, (115989/1000000)⟩⟩, ⟨.polynomial 12, [45, 93, 14, 95, 41], ⟨579, true, (136289/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (136289/1000000)⟩, ⟨578, true, (115989/1000000)⟩, ⟨146, true, (8593/50000)⟩, ⟨59, true, (3987/31250)⟩, ⟨345, true, (126351/1000000)⟩, ⟨69, true, (9601/100000)⟩, ⟨68, true, (29403/200000)⟩, ⟨36, true, (81179/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [9, 12, 23, 104, 73], ⟨38, true, (7233/62500)⟩⟩, ⟨.polynomial 14, [0, 93, 25, 99, 82], ⟨358, true, (51/500)⟩⟩, ⟨.polynomial 21, [27, 102, 47, 113, 5, 39, 85], ⟨256, true, (139539/1000000)⟩⟩, ⟨.polynomial 67, [108, 1, 44, 28, 9, 99, 41], ⟨78, true, (162977/1000000)⟩⟩, ⟨.polynomial 25, [112, 55, 109, 101, 50, 99, 88], ⟨567, true, (143269/1000000)⟩⟩, ⟨.polynomial 26, [15, 12, 28, 100, 111, 38, 84], ⟨369, true, (11801/62500)⟩⟩, ⟨.polynomial 68, [25, 37, 98, 32, 24, 102, 86], ⟨347, true, (1487/12500)⟩⟩, ⟨.polynomial 82, [23, 7, 17, 53, 113, 8, 85], ⟨157, true, (26693/125000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (26693/125000)⟩, ⟨347, true, (1487/12500)⟩, ⟨369, true, (11801/62500)⟩, ⟨567, true, (143269/1000000)⟩, ⟨78, true, (162977/1000000)⟩, ⟨256, true, (139539/1000000)⟩, ⟨358, true, (51/500)⟩, ⟨38, true, (7233/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨157, true, (26693/125000)⟩, ⟨347, true, (1487/12500)⟩, ⟨369, true, (11801/62500)⟩, ⟨567, true, (143269/1000000)⟩, ⟨78, true, (162977/1000000)⟩, ⟨256, true, (139539/1000000)⟩, ⟨358, true, (51/500)⟩, ⟨38, true, (7233/62500)⟩, ⟨579, true, (136289/1000000)⟩, ⟨578, true, (115989/1000000)⟩, ⟨146, true, (8593/50000)⟩, ⟨59, true, (3987/31250)⟩, ⟨345, true, (126351/1000000)⟩, ⟨69, true, (9601/100000)⟩, ⟨36, true, (81179/500000)⟩, ⟨189, true, (384843/1000000)⟩, ⟨468, true, (326177/1000000)⟩, ⟨389, true, (301381/1000000)⟩, ⟨123, true, (82201/250000)⟩, ⟨235, true, (67641/200000)⟩, ⟨79, true, (67797/200000)⟩, ⟨17, true, (58513/200000)⟩, ⟨48, true, (76241/200000)⟩, ⟨45, true, (51517/125000)⟩, ⟨39, true, (220469/500000)⟩, ⟨57, false, (554453/1000000)⟩, ⟨89, true, (705601/1000000)⟩, ⟨58, true, (705601/1000000)⟩, ⟨35, true, (739597/1000000)⟩, ⟨37, true, (114181/500000)⟩, ⟨367, true, (139747/1000000)⟩, ⟨237, true, (30441/200000)⟩, ⟨478, true, (63713/500000)⟩, ⟨378, true, (115381/1000000)⟩, ⟨456, true, (28267/125000)⟩, ⟨179, true, (198843/1000000)⟩, ⟨169, true, (123027/1000000)⟩, ⟨679, true, (150181/1000000)⟩, ⟨678, true, (105751/1000000)⟩, ⟨25, true, (162073/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 48, 49, 56, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 27, [7, 36, 17, 77, 26, 65, 53], ⟨168, true, (64503/500000)⟩⟩, ⟨.polynomial 28, [8, 36, 18, 22, 25, 59, 49], ⟨137, true, (2171/12500)⟩⟩, ⟨.polynomial 71, [85, 10, 21, 22, 41, 66, 57], ⟨279, true, (89897/500000)⟩⟩, ⟨.polynomial 83, [26, 60, 65, 23, 25, 11, 53], ⟨479, true, (69503/500000)⟩⟩, ⟨.polynomial 32, [85, 82, 9], ⟨25, true, (325539/1000000)⟩⟩, ⟨.polynomial 87, [60, 19, 83], ⟨356, false, (620457/1000000)⟩⟩, ⟨.polynomial 33, [20, 83, 71], ⟨13, true, (174179/500000)⟩⟩, ⟨.polynomial 37, [86, 11, 39], ⟨48, true, (383403/1000000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (383403/1000000)⟩, ⟨13, true, (174179/500000)⟩, ⟨356, false, (620457/1000000)⟩, ⟨25, true, (325539/1000000)⟩, ⟨479, true, (69503/500000)⟩, ⟨279, true, (89897/500000)⟩, ⟨137, true, (2171/12500)⟩, ⟨168, true, (64503/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [86, 83, 11], ⟨57, true, (329269/1000000)⟩⟩, ⟨.polynomial 84, [84, 22, 46], ⟨79, true, (339191/1000000)⟩⟩, ⟨.polynomial 85, [14, 58, 67], ⟨79, false, (620299/1000000)⟩⟩, ⟨.polynomial 42, [77, 75, 19], ⟨359, true, (322289/1000000)⟩⟩, ⟨.polynomial 73, [15, 21, 50], ⟨568, true, (365009/1000000)⟩⟩, ⟨.polynomial 86, [25], ⟨135, false, (873649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 84, 27, 95, 42, 33, 2], ⟨356, true, (199437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 81, 6, 44, 70], ⟨37, false, (226773/500000)⟩⟩]
def state33 : List Endpoint := [⟨37, false, (226773/500000)⟩, ⟨356, true, (199437/500000)⟩, ⟨135, false, (873649/1000000)⟩, ⟨568, true, (365009/1000000)⟩, ⟨359, true, (322289/1000000)⟩, ⟨79, false, (620299/1000000)⟩, ⟨79, true, (339191/1000000)⟩, ⟨57, true, (329269/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 81, 93, 30, 20, 49, 74], ⟨678, true, (6631/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 82, 94, 31, 7, 81, 52], ⟨679, true, (154111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 83, 95, 32, 44, 35, 33], ⟨689, true, (2371/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [71, 53, 97, 99, 11, 46], ⟨68, true, (9207/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [45, 23, 95, 98, 103, 39, 51], ⟨236, true, (144059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [71, 8, 1, 99, 32, 47], ⟨69, true, (48167/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [72, 9, 2, 100, 98, 81, 37], ⟨169, true, (123973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 32, 27, 14, 99, 82, 38], ⟨179, true, (101331/500000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (101331/500000)⟩, ⟨169, true, (123973/1000000)⟩, ⟨69, true, (48167/500000)⟩, ⟨236, true, (144059/1000000)⟩, ⟨68, true, (9207/62500)⟩, ⟨689, true, (2371/6250)⟩, ⟨679, true, (154111/1000000)⟩, ⟨678, true, (6631/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [13, 6, 2, 99, 31, 57, 41], ⟨368, true, (143353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [73, 6, 3, 5, 48, 87, 86], ⟨456, true, (231161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 22, 23, 99, 100, 94, 43], ⟨378, true, (57703/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 23, 91, 28, 92, 37, 4], ⟨167, true, (5341/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [22, 31, 58, 94, 96, 90, 44], ⟨478, true, (2559/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [70, 87, 38, 29, 48, 47, 103], ⟨237, true, (76911/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [71, 88, 39, 30, 15, 95, 5], ⟨367, true, (17567/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [71, 14, 40, 34, 59, 45, 38], ⟨37, true, (57497/250000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (57497/250000)⟩, ⟨367, true, (17567/125000)⟩, ⟨237, true, (76911/500000)⟩, ⟨478, true, (2559/20000)⟩, ⟨167, true, (5341/50000)⟩, ⟨378, true, (57703/500000)⟩, ⟨456, true, (231161/1000000)⟩, ⟨368, true, (143353/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (57497/250000)⟩, ⟨367, true, (17567/125000)⟩, ⟨237, true, (76911/500000)⟩, ⟨478, true, (2559/20000)⟩, ⟨167, true, (5341/50000)⟩, ⟨378, true, (57703/500000)⟩, ⟨456, true, (231161/1000000)⟩, ⟨368, true, (143353/1000000)⟩, ⟨179, true, (101331/500000)⟩, ⟨169, true, (123973/1000000)⟩, ⟨69, true, (48167/500000)⟩, ⟨236, true, (144059/1000000)⟩, ⟨68, true, (9207/62500)⟩, ⟨679, true, (154111/1000000)⟩, ⟨678, true, (6631/62500)⟩, ⟨37, false, (226773/500000)⟩, ⟨135, false, (873649/1000000)⟩, ⟨359, true, (322289/1000000)⟩, ⟨57, true, (329269/1000000)⟩, ⟨13, true, (174179/500000)⟩, ⟨356, false, (620457/1000000)⟩, ⟨25, true, (325539/1000000)⟩, ⟨137, true, (2171/12500)⟩, ⟨168, true, (64503/500000)⟩, ⟨369, true, (11801/62500)⟩, ⟨78, true, (162977/1000000)⟩, ⟨358, true, (51/500)⟩, ⟨38, true, (7233/62500)⟩, ⟨59, true, (3987/31250)⟩, ⟨36, true, (81179/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 23, 25, 26, 27, 30, 31, 34, 36, 38, 39, 43, 46, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [65, 1], ⟨35, true, (370193/500000)⟩⟩, ⟨.polynomial 49, [66, 15], ⟨58, true, (352973/500000)⟩⟩, ⟨.polynomial 50, [67, 16], ⟨89, true, (352973/500000)⟩⟩, ⟨.polynomial 51, [53, 7], ⟨124, true, (70667/100000)⟩⟩, ⟨.polynomial 0, [49, 4, 60], ⟨57, false, (552827/1000000)⟩⟩, ⟨.polynomial 76, [34, 15, 29], ⟨39, true, (111877/250000)⟩⟩, ⟨.polynomial 1, [76, 74, 12], ⟨45, true, (417161/1000000)⟩⟩, ⟨.polynomial 53, [76, 32, 10], ⟨48, true, (383927/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (383927/1000000)⟩, ⟨45, true, (417161/1000000)⟩, ⟨39, true, (111877/250000)⟩, ⟨57, false, (552827/1000000)⟩, ⟨124, true, (70667/100000)⟩, ⟨89, true, (352973/500000)⟩, ⟨58, true, (352973/500000)⟩, ⟨35, true, (370193/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [75, 73, 12], ⟨17, true, (14641/50000)⟩⟩, ⟨.polynomial 56, [76, 21, 32], ⟨18, true, (184659/500000)⟩⟩, ⟨.polynomial 57, [75, 20, 23], ⟨79, true, (68689/200000)⟩⟩, ⟨.polynomial 58, [13, 73, 67], ⟨235, true, (169911/500000)⟩⟩, ⟨.polynomial 59, [23, 73, 67], ⟨123, true, (330059/1000000)⟩⟩, ⟨.polynomial 62, [18, 67, 60], ⟨389, true, (150703/500000)⟩⟩, ⟨.polynomial 63, [64, 17, 28], ⟨468, true, (163523/500000)⟩⟩, ⟨.polynomial 64, [63, 23, 62], ⟨189, true, (194331/500000)⟩⟩]
def state37 : List Endpoint := [⟨189, true, (194331/500000)⟩, ⟨468, true, (163523/500000)⟩, ⟨389, true, (150703/500000)⟩, ⟨123, true, (330059/1000000)⟩, ⟨235, true, (169911/500000)⟩, ⟨79, true, (68689/200000)⟩, ⟨18, true, (184659/500000)⟩, ⟨17, true, (14641/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 77, [89, 14, 37, 43, 61], ⟨28, true, (58989/500000)⟩⟩, ⟨.polynomial 4, [16, 83, 36, 45, 60], ⟨15, true, (135479/1000000)⟩⟩, ⟨.polynomial 78, [17, 83, 18, 86, 13], ⟨36, true, (81621/500000)⟩⟩, ⟨.polynomial 5, [89, 17, 11, 87, 61], ⟨68, true, (14743/100000)⟩⟩, ⟨.polynomial 79, [88, 17, 48, 0, 60], ⟨69, true, (24097/250000)⟩⟩, ⟨.polynomial 80, [20, 73, 14, 47, 61], ⟨345, true, (3973/31250)⟩⟩, ⟨.polynomial 7, [21, 71, 4, 39, 38], ⟨59, true, (16099/125000)⟩⟩, ⟨.polynomial 10, [19, 78, 84, 82, 60], ⟨146, true, (21487/125000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (21487/125000)⟩, ⟨59, true, (16099/125000)⟩, ⟨345, true, (3973/31250)⟩, ⟨69, true, (24097/250000)⟩, ⟨68, true, (14743/100000)⟩, ⟨36, true, (81621/500000)⟩, ⟨15, true, (135479/1000000)⟩, ⟨28, true, (58989/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 81, [42, 29, 49, 80, 39], ⟨578, true, (117201/1000000)⟩⟩, ⟨.polynomial 12, [43, 79, 14, 81, 40], ⟨579, true, (6897/50000)⟩⟩, ⟨.polynomial 13, [9, 12, 23, 90, 59], ⟨38, true, (1449/12500)⟩⟩, ⟨.polynomial 14, [0, 79, 25, 85, 68], ⟨358, true, (102067/1000000)⟩⟩, ⟨.polynomial 21, [27, 88, 45, 99, 5, 39, 71], ⟨256, true, (3509/25000)⟩⟩, ⟨.polynomial 67, [94, 1, 43, 28, 9, 85, 49], ⟨78, true, (41/250)⟩⟩, ⟨.polynomial 25, [98, 52, 95, 87, 48, 85, 74], ⟨567, true, (143959/1000000)⟩⟩, ⟨.polynomial 26, [15, 12, 28, 86, 97, 38, 70], ⟨369, true, (95099/500000)⟩⟩]
def state39 : List Endpoint := [⟨369, true, (95099/500000)⟩, ⟨567, true, (143959/1000000)⟩, ⟨78, true, (41/250)⟩, ⟨256, true, (3509/25000)⟩, ⟨358, true, (102067/1000000)⟩, ⟨38, true, (1449/12500)⟩, ⟨579, true, (6897/50000)⟩, ⟨578, true, (117201/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [25, 37, 84, 32, 24, 88, 72], ⟨347, true, (24019/200000)⟩⟩, ⟨.polynomial 82, [23, 7, 17, 51, 99, 8, 71], ⟨157, true, (108309/500000)⟩⟩, ⟨.polynomial 27, [7, 43, 20, 101, 31, 89, 77], ⟨168, true, (64603/500000)⟩⟩, ⟨.polynomial 28, [8, 43, 21, 26, 29, 83, 73], ⟨137, true, (175023/1000000)⟩⟩, ⟨.polynomial 71, [109, 10, 24, 25, 57, 90, 81], ⟨279, true, (91237/500000)⟩⟩, ⟨.polynomial 83, [30, 84, 89, 26, 29, 11, 77], ⟨479, true, (3529/25000)⟩⟩, ⟨.polynomial 32, [109, 106, 9], ⟨25, true, (8159/25000)⟩⟩, ⟨.polynomial 87, [84, 20, 107], ⟨356, false, (619573/1000000)⟩⟩]
def state40 : List Endpoint := [⟨356, false, (619573/1000000)⟩, ⟨25, true, (8159/25000)⟩, ⟨479, true, (3529/25000)⟩, ⟨279, true, (91237/500000)⟩, ⟨137, true, (175023/1000000)⟩, ⟨168, true, (64603/500000)⟩, ⟨157, true, (108309/500000)⟩, ⟨347, true, (24019/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨356, false, (619573/1000000)⟩, ⟨25, true, (8159/25000)⟩, ⟨479, true, (3529/25000)⟩, ⟨279, true, (91237/500000)⟩, ⟨137, true, (175023/1000000)⟩, ⟨168, true, (64603/500000)⟩, ⟨157, true, (108309/500000)⟩, ⟨347, true, (24019/200000)⟩, ⟨369, true, (95099/500000)⟩, ⟨567, true, (143959/1000000)⟩, ⟨78, true, (41/250)⟩, ⟨358, true, (102067/1000000)⟩, ⟨38, true, (1449/12500)⟩, ⟨579, true, (6897/50000)⟩, ⟨578, true, (117201/1000000)⟩, ⟨146, true, (21487/125000)⟩, ⟨59, true, (16099/125000)⟩, ⟨345, true, (3973/31250)⟩, ⟨69, true, (24097/250000)⟩, ⟨36, true, (81621/500000)⟩, ⟨189, true, (194331/500000)⟩, ⟨468, true, (163523/500000)⟩, ⟨389, true, (150703/500000)⟩, ⟨123, true, (330059/1000000)⟩, ⟨235, true, (169911/500000)⟩, ⟨45, true, (417161/1000000)⟩, ⟨57, false, (552827/1000000)⟩, ⟨89, true, (352973/500000)⟩, ⟨58, true, (352973/500000)⟩, ⟨35, true, (370193/500000)⟩, ⟨37, true, (57497/250000)⟩, ⟨367, true, (17567/125000)⟩, ⟨237, true, (76911/500000)⟩, ⟨478, true, (2559/20000)⟩, ⟨378, true, (57703/500000)⟩, ⟨456, true, (231161/1000000)⟩, ⟨179, true, (101331/500000)⟩, ⟨679, true, (154111/1000000)⟩, ⟨678, true, (6631/62500)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 33, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 53, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 33, [19, 75, 63], ⟨13, true, (174621/500000)⟩⟩, ⟨.polynomial 37, [78, 11, 34], ⟨48, true, (7699/20000)⟩⟩, ⟨.polynomial 38, [78, 75, 11], ⟨57, true, (329959/1000000)⟩⟩, ⟨.polynomial 84, [76, 21, 40], ⟨79, true, (343499/1000000)⟩⟩, ⟨.polynomial 85, [14, 51, 59], ⟨79, false, (154819/250000)⟩⟩, ⟨.polynomial 88, [76, 8, 7], ⟨249, true, (208317/500000)⟩⟩, ⟨.polynomial 42, [70, 68, 19], ⟨359, true, (16197/50000)⟩⟩, ⟨.polynomial 73, [16, 21, 45], ⟨568, true, (45907/125000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (45907/125000)⟩, ⟨359, true, (16197/50000)⟩, ⟨249, true, (208317/500000)⟩, ⟨79, false, (154819/250000)⟩, ⟨79, true, (343499/1000000)⟩, ⟨57, true, (329959/1000000)⟩, ⟨48, true, (7699/20000)⟩, ⟨13, true, (174621/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 86, [25], ⟨135, false, (27277/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 77, 27, 88, 38, 33, 2], ⟨356, true, (200189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 74, 7, 40, 63], ⟨37, false, (56607/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 74, 86, 30, 21, 45, 67], ⟨678, true, (26561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 75, 87, 31, 8, 74, 48], ⟨679, true, (31163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 76, 88, 32, 40, 35, 33], ⟨689, true, (380487/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 49, 90, 92, 12, 42], ⟨68, true, (9223/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [41, 24, 88, 91, 96, 39, 47], ⟨236, true, (144753/1000000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (144753/1000000)⟩, ⟨68, true, (9223/62500)⟩, ⟨689, true, (380487/1000000)⟩, ⟨679, true, (31163/200000)⟩, ⟨678, true, (26561/250000)⟩, ⟨37, false, (56607/125000)⟩, ⟨356, true, (200189/500000)⟩, ⟨135, false, (27277/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [64, 8, 1, 92, 32, 43], ⟨69, true, (96611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 9, 2, 93, 91, 74, 37], ⟨169, true, (62189/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 32, 28, 15, 92, 75, 38], ⟨179, true, (20433/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [14, 6, 2, 92, 31, 53, 41], ⟨368, true, (143467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 6, 3, 5, 45, 80, 79], ⟨456, true, (233753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 23, 24, 92, 93, 87, 43], ⟨378, true, (7213/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 24, 84, 29, 85, 37, 4], ⟨167, true, (106929/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [23, 32, 54, 87, 89, 83, 44], ⟨478, true, (128131/1000000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (128131/1000000)⟩, ⟨167, true, (106929/1000000)⟩, ⟨378, true, (7213/62500)⟩, ⟨456, true, (233753/1000000)⟩, ⟨368, true, (143467/1000000)⟩, ⟨179, true, (20433/100000)⟩, ⟨169, true, (62189/500000)⟩, ⟨69, true, (96611/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [64, 80, 38, 30, 48, 47, 96], ⟨237, true, (15453/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 81, 39, 31, 15, 88, 5], ⟨367, true, (140923/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [65, 14, 40, 35, 55, 45, 38], ⟨37, true, (230649/1000000)⟩⟩, ⟨.polynomial 48, [100, 1], ⟨35, true, (740773/1000000)⟩⟩, ⟨.polynomial 49, [101, 16], ⟨58, true, (353047/500000)⟩⟩, ⟨.polynomial 50, [102, 17], ⟨89, true, (353047/500000)⟩⟩, ⟨.polynomial 51, [88, 7], ⟨124, true, (706779/1000000)⟩⟩, ⟨.polynomial 0, [84, 4, 95], ⟨57, false, (276083/500000)⟩⟩]
def state44 : List Endpoint := [⟨57, false, (276083/500000)⟩, ⟨124, true, (706779/1000000)⟩, ⟨89, true, (353047/500000)⟩, ⟨58, true, (353047/500000)⟩, ⟨35, true, (740773/1000000)⟩, ⟨37, true, (230649/1000000)⟩, ⟨367, true, (140923/1000000)⟩, ⟨237, true, (15453/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨57, false, (276083/500000)⟩, ⟨124, true, (706779/1000000)⟩, ⟨89, true, (353047/500000)⟩, ⟨58, true, (353047/500000)⟩, ⟨35, true, (740773/1000000)⟩, ⟨37, true, (230649/1000000)⟩, ⟨367, true, (140923/1000000)⟩, ⟨237, true, (15453/100000)⟩, ⟨478, true, (128131/1000000)⟩, ⟨167, true, (106929/1000000)⟩, ⟨378, true, (7213/62500)⟩, ⟨456, true, (233753/1000000)⟩, ⟨179, true, (20433/100000)⟩, ⟨169, true, (62189/500000)⟩, ⟨69, true, (96611/1000000)⟩, ⟨236, true, (144753/1000000)⟩, ⟨68, true, (9223/62500)⟩, ⟨679, true, (31163/200000)⟩, ⟨678, true, (26561/250000)⟩, ⟨37, false, (56607/125000)⟩, ⟨135, false, (27277/31250)⟩, ⟨359, true, (16197/50000)⟩, ⟨249, true, (208317/500000)⟩, ⟨57, true, (329959/1000000)⟩, ⟨13, true, (174621/500000)⟩, ⟨356, false, (619573/1000000)⟩, ⟨25, true, (8159/25000)⟩, ⟨137, true, (175023/1000000)⟩, ⟨168, true, (64603/500000)⟩, ⟨347, true, (24019/200000)⟩, ⟨369, true, (95099/500000)⟩, ⟨78, true, (41/250)⟩, ⟨358, true, (102067/1000000)⟩, ⟨38, true, (1449/12500)⟩, ⟨59, true, (16099/125000)⟩, ⟨36, true, (81621/500000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 29, 31, 32, 33, 36, 37, 39, 40, 42, 43, 44, 48, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 76, [35, 14, 30], ⟨39, true, (450051/1000000)⟩⟩, ⟨.polynomial 1, [76, 74, 12], ⟨45, true, (419753/1000000)⟩⟩, ⟨.polynomial 53, [76, 33, 10], ⟨48, true, (385131/1000000)⟩⟩, ⟨.polynomial 55, [75, 73, 12], ⟨17, true, (292929/1000000)⟩⟩, ⟨.polynomial 56, [76, 20, 32], ⟨18, true, (184887/500000)⟩⟩, ⟨.polynomial 57, [75, 19, 22], ⟨79, true, (172713/500000)⟩⟩, ⟨.polynomial 58, [13, 73, 67], ⟨235, true, (34053/100000)⟩⟩, ⟨.polynomial 59, [22, 73, 67], ⟨123, true, (330753/1000000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (330753/1000000)⟩, ⟨235, true, (34053/100000)⟩, ⟨79, true, (172713/500000)⟩, ⟨18, true, (184887/500000)⟩, ⟨17, true, (292929/1000000)⟩, ⟨48, true, (385131/1000000)⟩, ⟨45, true, (419753/1000000)⟩, ⟨39, true, (450051/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [74, 73, 21], ⟨129, true, (155189/500000)⟩⟩, ⟨.polynomial 89, [38, 15, 64], ⟨346, true, (177009/500000)⟩⟩, ⟨.polynomial 62, [20, 69, 62], ⟨389, true, (9419/31250)⟩⟩, ⟨.polynomial 63, [66, 19, 29], ⟨468, true, (2619/8000)⟩⟩, ⟨.polynomial 64, [65, 24, 64], ⟨189, true, (39033/100000)⟩⟩, ⟨.polynomial 77, [91, 16, 39, 46, 63], ⟨28, true, (118173/1000000)⟩⟩, ⟨.polynomial 4, [18, 85, 38, 48, 62], ⟨15, true, (68081/500000)⟩⟩, ⟨.polynomial 78, [19, 85, 20, 88, 15], ⟨36, true, (81807/500000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (81807/500000)⟩, ⟨15, true, (68081/500000)⟩, ⟨28, true, (118173/1000000)⟩, ⟨189, true, (39033/100000)⟩, ⟨468, true, (2619/8000)⟩, ⟨389, true, (9419/31250)⟩, ⟨346, true, (177009/500000)⟩, ⟨129, true, (155189/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 5, [91, 19, 13, 89, 63], ⟨68, true, (36903/250000)⟩⟩, ⟨.polynomial 79, [90, 19, 51, 0, 62], ⟨69, true, (96633/1000000)⟩⟩, ⟨.polynomial 80, [22, 75, 16, 50, 63], ⟨345, true, (12751/100000)⟩⟩, ⟨.polynomial 7, [23, 73, 4, 40, 39], ⟨59, true, (129459/1000000)⟩⟩, ⟨.polynomial 10, [21, 80, 86, 84, 63], ⟨146, true, (171911/1000000)⟩⟩, ⟨.polynomial 90, [22, 75, 12, 79, 61], ⟨149, true, (63591/500000)⟩⟩, ⟨.polynomial 81, [45, 32, 53, 83, 41], ⟨578, true, (117767/1000000)⟩⟩, ⟨.polynomial 12, [46, 82, 17, 84, 42], ⟨579, true, (138699/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (138699/1000000)⟩, ⟨578, true, (117767/1000000)⟩, ⟨149, true, (63591/500000)⟩, ⟨146, true, (171911/1000000)⟩, ⟨59, true, (129459/1000000)⟩, ⟨345, true, (12751/100000)⟩, ⟨69, true, (96633/1000000)⟩, ⟨68, true, (36903/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 13, [10, 13, 26, 93, 63], ⟨38, true, (116003/1000000)⟩⟩, ⟨.polynomial 14, [0, 82, 28, 88, 71], ⟨358, true, (6381/62500)⟩⟩, ⟨.polynomial 21, [30, 91, 47, 102, 6, 41, 74], ⟨256, true, (140809/1000000)⟩⟩, ⟨.polynomial 67, [97, 1, 45, 31, 10, 88, 52], ⟨78, true, (164509/1000000)⟩⟩, ⟨.polynomial 25, [101, 55, 98, 90, 51, 88, 77], ⟨567, true, (144247/1000000)⟩⟩, ⟨.polynomial 91, [7, 44, 20, 19, 51, 89, 71], ⟨369, true, (47857/250000)⟩⟩, ⟨.polynomial 68, [28, 40, 87, 35, 27, 91, 75], ⟨347, true, (24127/200000)⟩⟩, ⟨.polynomial 82, [26, 7, 18, 54, 102, 8, 75], ⟨157, true, (54501/250000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (54501/250000)⟩, ⟨347, true, (24127/200000)⟩, ⟨369, true, (47857/250000)⟩, ⟨567, true, (144247/1000000)⟩, ⟨78, true, (164509/1000000)⟩, ⟨256, true, (140809/1000000)⟩, ⟨358, true, (6381/62500)⟩, ⟨38, true, (116003/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 27, [7, 45, 21, 104, 34, 92, 80], ⟨168, true, (32323/250000)⟩⟩, ⟨.polynomial 28, [8, 45, 22, 29, 32, 86, 77], ⟨137, true, (175571/1000000)⟩⟩, ⟨.polynomial 71, [112, 10, 27, 28, 60, 93, 84], ⟨279, true, (183689/1000000)⟩⟩, ⟨.polynomial 83, [33, 87, 92, 29, 32, 11, 80], ⟨479, true, (17771/125000)⟩⟩, ⟨.polynomial 32, [112, 109, 9], ⟨25, true, (326809/1000000)⟩⟩, ⟨.polynomial 87, [87, 21, 110], ⟨356, false, (619201/1000000)⟩⟩, ⟨.polynomial 33, [22, 110, 98], ⟨13, true, (174807/500000)⟩⟩, ⟨.polynomial 37, [113, 11, 47], ⟨48, true, (9641/25000)⟩⟩]
def state49 : List Endpoint := [⟨48, true, (9641/25000)⟩, ⟨13, true, (174807/500000)⟩, ⟨356, false, (619201/1000000)⟩, ⟨25, true, (326809/1000000)⟩, ⟨479, true, (17771/125000)⟩, ⟨279, true, (183689/1000000)⟩, ⟨137, true, (175571/1000000)⟩, ⟨168, true, (32323/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨48, true, (9641/25000)⟩, ⟨13, true, (174807/500000)⟩, ⟨356, false, (619201/1000000)⟩, ⟨25, true, (326809/1000000)⟩, ⟨479, true, (17771/125000)⟩, ⟨279, true, (183689/1000000)⟩, ⟨137, true, (175571/1000000)⟩, ⟨168, true, (32323/250000)⟩, ⟨157, true, (54501/250000)⟩, ⟨347, true, (24127/200000)⟩, ⟨369, true, (47857/250000)⟩, ⟨567, true, (144247/1000000)⟩, ⟨78, true, (164509/1000000)⟩, ⟨358, true, (6381/62500)⟩, ⟨38, true, (116003/1000000)⟩, ⟨579, true, (138699/1000000)⟩, ⟨578, true, (117767/1000000)⟩, ⟨146, true, (171911/1000000)⟩, ⟨59, true, (129459/1000000)⟩, ⟨345, true, (12751/100000)⟩, ⟨69, true, (96633/1000000)⟩, ⟨36, true, (81807/500000)⟩, ⟨189, true, (39033/100000)⟩, ⟨468, true, (2619/8000)⟩, ⟨389, true, (9419/31250)⟩, ⟨123, true, (330753/1000000)⟩, ⟨235, true, (34053/100000)⟩, ⟨45, true, (419753/1000000)⟩, ⟨57, false, (276083/500000)⟩, ⟨89, true, (353047/500000)⟩, ⟨58, true, (353047/500000)⟩, ⟨35, true, (740773/1000000)⟩, ⟨37, true, (230649/1000000)⟩, ⟨367, true, (140923/1000000)⟩, ⟨237, true, (15453/100000)⟩, ⟨378, true, (7213/62500)⟩, ⟨456, true, (233753/1000000)⟩, ⟨179, true, (20433/100000)⟩, ⟨679, true, (31163/200000)⟩, ⟨678, true, (26561/250000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 27, 28, 29, 32, 33, 38, 40, 42, 43, 44, 45, 46, 47, 50, 51, 52, 57, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [77, 74, 11], ⟨57, true, (330247/1000000)⟩⟩, ⟨.polynomial 84, [75, 21, 39], ⟨79, true, (43181/125000)⟩⟩, ⟨.polynomial 85, [14, 50, 58], ⟨79, false, (618767/1000000)⟩⟩, ⟨.polynomial 88, [75, 8, 7], ⟨249, true, (418857/1000000)⟩⟩, ⟨.polynomial 42, [69, 67, 19], ⟨359, true, (324699/1000000)⟩⟩, ⟨.polynomial 73, [16, 21, 44], ⟨568, true, (184129/500000)⟩⟩, ⟨.polynomial 86, [25], ⟨135, false, (87249/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 76, 27, 87, 38, 33, 2], ⟨356, true, (40107/100000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (40107/100000)⟩, ⟨135, false, (87249/100000)⟩, ⟨568, true, (184129/500000)⟩, ⟨359, true, (324699/1000000)⟩, ⟨249, true, (418857/1000000)⟩, ⟨79, false, (618767/1000000)⟩, ⟨79, true, (43181/125000)⟩, ⟨57, true, (330247/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [62, 73, 7, 40, 62], ⟨37, false, (56571/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 85, 30, 21, 44, 66], ⟨678, true, (106317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 74, 86, 31, 8, 73, 47], ⟨679, true, (15657/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 75, 87, 32, 40, 35, 33], ⟨689, true, (15239/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 48, 89, 91, 12, 42], ⟨68, true, (147681/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [41, 24, 87, 90, 95, 39, 47], ⟨236, true, (72527/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [63, 8, 1, 91, 32, 43], ⟨69, true, (24189/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 9, 2, 92, 90, 73, 37], ⟨169, true, (24911/200000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (24911/200000)⟩, ⟨69, true, (24189/250000)⟩, ⟨236, true, (72527/500000)⟩, ⟨68, true, (147681/1000000)⟩, ⟨689, true, (15239/40000)⟩, ⟨679, true, (15657/100000)⟩, ⟨678, true, (106317/1000000)⟩, ⟨37, false, (56571/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 32, 28, 15, 91, 74, 38], ⟨179, true, (3204/15625)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [14, 6, 2, 91, 31, 52, 41], ⟨368, true, (71757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 6, 3, 5, 45, 79, 78], ⟨456, true, (235061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 23, 24, 91, 92, 86, 43], ⟨378, true, (115409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 24, 83, 29, 84, 37, 4], ⟨167, true, (106979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [23, 32, 54, 86, 88, 82, 44], ⟨478, true, (128201/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [63, 79, 38, 30, 48, 47, 95], ⟨237, true, (154871/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 80, 39, 31, 15, 87, 5], ⟨367, true, (141099/1000000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (141099/1000000)⟩, ⟨237, true, (154871/1000000)⟩, ⟨478, true, (128201/1000000)⟩, ⟨167, true, (106979/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨456, true, (235061/1000000)⟩, ⟨368, true, (71757/500000)⟩, ⟨179, true, (3204/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨367, true, (141099/1000000)⟩, ⟨237, true, (154871/1000000)⟩, ⟨478, true, (128201/1000000)⟩, ⟨167, true, (106979/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨456, true, (235061/1000000)⟩, ⟨179, true, (3204/15625)⟩, ⟨169, true, (24911/200000)⟩, ⟨69, true, (24189/250000)⟩, ⟨236, true, (72527/500000)⟩, ⟨68, true, (147681/1000000)⟩, ⟨679, true, (15657/100000)⟩, ⟨678, true, (106317/1000000)⟩, ⟨37, false, (56571/125000)⟩, ⟨135, false, (87249/100000)⟩, ⟨359, true, (324699/1000000)⟩, ⟨249, true, (418857/1000000)⟩, ⟨57, true, (330247/1000000)⟩, ⟨13, true, (174807/500000)⟩, ⟨356, false, (619201/1000000)⟩, ⟨25, true, (326809/1000000)⟩, ⟨137, true, (175571/1000000)⟩, ⟨168, true, (32323/250000)⟩, ⟨347, true, (24127/200000)⟩, ⟨369, true, (47857/250000)⟩, ⟨567, true, (144247/1000000)⟩, ⟨78, true, (164509/1000000)⟩, ⟨358, true, (6381/62500)⟩, ⟨38, true, (116003/1000000)⟩, ⟨578, true, (117767/1000000)⟩, ⟨59, true, (129459/1000000)⟩, ⟨36, true, (81807/500000)⟩, ⟨35, true, (740773/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 23, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 45, 55, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [33, 12, 29, 25, 32, 31, 28], ⟨37, true, (230953/1000000)⟩⟩, ⟨.polynomial 48, [66, 1], ⟨35, true, (740949/1000000)⟩⟩, ⟨.polynomial 49, [67, 14], ⟨58, true, (706167/1000000)⟩⟩, ⟨.polynomial 50, [68, 15], ⟨89, true, (706167/1000000)⟩⟩, ⟨.polynomial 51, [55, 7], ⟨124, true, (706829/1000000)⟩⟩, ⟨.polynomial 0, [51, 4, 62], ⟨57, false, (275931/500000)⟩⟩, ⟨.polynomial 76, [37, 14, 30], ⟨39, true, (225899/500000)⟩⟩, ⟨.polynomial 1, [77, 75, 12], ⟨45, true, (421061/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (421061/1000000)⟩, ⟨39, true, (225899/500000)⟩, ⟨57, false, (275931/500000)⟩, ⟨124, true, (706829/1000000)⟩, ⟨89, true, (706167/1000000)⟩, ⟨58, true, (706167/1000000)⟩, ⟨35, true, (740949/1000000)⟩, ⟨37, true, (230953/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [77, 34, 10], ⟨48, true, (38571/100000)⟩⟩, ⟨.polynomial 55, [76, 74, 12], ⟨17, true, (292979/1000000)⟩⟩, ⟨.polynomial 56, [77, 20, 32], ⟨18, true, (369973/1000000)⟩⟩, ⟨.polynomial 57, [76, 19, 22], ⟨79, true, (173163/500000)⟩⟩, ⟨.polynomial 58, [13, 75, 69], ⟨235, true, (340871/1000000)⟩⟩, ⟨.polynomial 59, [22, 75, 69], ⟨123, true, (165527/500000)⟩⟩, ⟨.polynomial 60, [76, 75, 21], ⟨129, true, (62111/200000)⟩⟩, ⟨.polynomial 89, [38, 15, 66], ⟨346, true, (177367/500000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (177367/500000)⟩, ⟨129, true, (62111/200000)⟩, ⟨123, true, (165527/500000)⟩, ⟨235, true, (340871/1000000)⟩, ⟨79, true, (173163/500000)⟩, ⟨18, true, (369973/1000000)⟩, ⟨17, true, (292979/1000000)⟩, ⟨48, true, (38571/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [20, 71, 64], ⟨389, true, (301409/1000000)⟩⟩, ⟨.polynomial 63, [68, 19, 29], ⟨468, true, (163759/500000)⟩⟩, ⟨.polynomial 64, [67, 24, 66], ⟨189, true, (24441/62500)⟩⟩, ⟨.polynomial 77, [92, 16, 39, 47, 65], ⟨28, true, (118271/1000000)⟩⟩, ⟨.polynomial 4, [18, 86, 38, 50, 64], ⟨15, true, (68259/500000)⟩⟩, ⟨.polynomial 78, [19, 86, 20, 89, 15], ⟨36, true, (32757/200000)⟩⟩, ⟨.polynomial 5, [92, 19, 13, 90, 65], ⟨68, true, (147701/1000000)⟩⟩, ⟨.polynomial 79, [91, 19, 53, 0, 64], ⟨69, true, (96767/1000000)⟩⟩]
def state55 : List Endpoint := [⟨69, true, (96767/1000000)⟩, ⟨68, true, (147701/1000000)⟩, ⟨36, true, (32757/200000)⟩, ⟨15, true, (68259/500000)⟩, ⟨28, true, (118271/1000000)⟩, ⟨189, true, (24441/62500)⟩, ⟨468, true, (163759/500000)⟩, ⟨389, true, (301409/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [22, 77, 16, 51, 65], ⟨345, true, (25539/200000)⟩⟩, ⟨.polynomial 7, [23, 75, 4, 40, 39], ⟨59, true, (16223/125000)⟩⟩, ⟨.polynomial 10, [21, 82, 88, 86, 65], ⟨146, true, (171919/1000000)⟩⟩, ⟨.polynomial 90, [22, 77, 12, 81, 64], ⟨149, true, (25443/200000)⟩⟩, ⟨.polynomial 81, [45, 32, 54, 85, 41], ⟨578, true, (118021/1000000)⟩⟩, ⟨.polynomial 12, [46, 84, 17, 86, 42], ⟨579, true, (139031/1000000)⟩⟩, ⟨.polynomial 13, [10, 13, 26, 94, 66], ⟨38, true, (23209/200000)⟩⟩, ⟨.polynomial 14, [0, 84, 28, 90, 73], ⟨358, true, (10211/100000)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (10211/100000)⟩, ⟨38, true, (23209/200000)⟩, ⟨579, true, (139031/1000000)⟩, ⟨578, true, (118021/1000000)⟩, ⟨149, true, (25443/200000)⟩, ⟨146, true, (171919/1000000)⟩, ⟨59, true, (16223/125000)⟩, ⟨345, true, (25539/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 21, [30, 93, 47, 103, 6, 41, 76], ⟨256, true, (17627/125000)⟩⟩, ⟨.polynomial 67, [98, 1, 45, 31, 10, 90, 52], ⟨78, true, (164741/1000000)⟩⟩, ⟨.polynomial 25, [102, 55, 99, 92, 51, 90, 79], ⟨567, true, (72183/500000)⟩⟩, ⟨.polynomial 91, [7, 44, 20, 19, 51, 91, 73], ⟨369, true, (192041/1000000)⟩⟩, ⟨.polynomial 68, [28, 40, 89, 35, 27, 93, 77], ⟨347, true, (60451/500000)⟩⟩, ⟨.polynomial 82, [26, 7, 18, 54, 103, 8, 77], ⟨157, true, (43721/200000)⟩⟩, ⟨.polynomial 27, [7, 45, 21, 105, 34, 94, 82], ⟨168, true, (129331/1000000)⟩⟩, ⟨.polynomial 28, [8, 45, 22, 29, 32, 88, 79], ⟨137, true, (4397/25000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (4397/25000)⟩, ⟨168, true, (129331/1000000)⟩, ⟨157, true, (43721/200000)⟩, ⟨347, true, (60451/500000)⟩, ⟨369, true, (192041/1000000)⟩, ⟨567, true, (72183/500000)⟩, ⟨78, true, (164741/1000000)⟩, ⟨256, true, (17627/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨137, true, (4397/25000)⟩, ⟨168, true, (129331/1000000)⟩, ⟨157, true, (43721/200000)⟩, ⟨347, true, (60451/500000)⟩, ⟨369, true, (192041/1000000)⟩, ⟨567, true, (72183/500000)⟩, ⟨78, true, (164741/1000000)⟩, ⟨256, true, (17627/125000)⟩, ⟨358, true, (10211/100000)⟩, ⟨38, true, (23209/200000)⟩, ⟨579, true, (139031/1000000)⟩, ⟨578, true, (118021/1000000)⟩, ⟨146, true, (171919/1000000)⟩, ⟨59, true, (16223/125000)⟩, ⟨345, true, (25539/200000)⟩, ⟨69, true, (96767/1000000)⟩, ⟨36, true, (32757/200000)⟩, ⟨189, true, (24441/62500)⟩, ⟨468, true, (163759/500000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨123, true, (165527/500000)⟩, ⟨235, true, (340871/1000000)⟩, ⟨79, true, (173163/500000)⟩, ⟨48, true, (38571/100000)⟩, ⟨45, true, (421061/1000000)⟩, ⟨57, false, (275931/500000)⟩, ⟨89, true, (706167/1000000)⟩, ⟨58, true, (706167/1000000)⟩, ⟨35, true, (740949/1000000)⟩, ⟨37, true, (230953/1000000)⟩, ⟨367, true, (141099/1000000)⟩, ⟨237, true, (154871/1000000)⟩, ⟨478, true, (128201/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨456, true, (235061/1000000)⟩, ⟨179, true, (3204/15625)⟩, ⟨679, true, (15657/100000)⟩, ⟨678, true, (106317/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 23, 26, 27, 28, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 51, 52, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 83, [24, 51, 56, 22, 23, 10, 44], ⟨479, true, (1783/12500)⟩⟩, ⟨.polynomial 32, [74, 71, 8], ⟨25, true, (40877/125000)⟩⟩, ⟨.polynomial 87, [51, 18, 72], ⟨356, false, (61903/100000)⟩⟩, ⟨.polynomial 33, [19, 72, 61], ⟨13, true, (69957/200000)⟩⟩, ⟨.polynomial 37, [75, 10, 36], ⟨48, true, (192971/500000)⟩⟩, ⟨.polynomial 38, [75, 72, 10], ⟨57, true, (165183/500000)⟩⟩, ⟨.polynomial 84, [73, 21, 42], ⟨79, true, (346337/1000000)⟩⟩, ⟨.polynomial 85, [13, 50, 58], ⟨79, false, (123707/200000)⟩⟩]
def state58 : List Endpoint := [⟨79, false, (123707/200000)⟩, ⟨79, true, (346337/1000000)⟩, ⟨57, true, (165183/500000)⟩, ⟨48, true, (192971/500000)⟩, ⟨13, true, (69957/200000)⟩, ⟨356, false, (61903/100000)⟩, ⟨25, true, (40877/125000)⟩, ⟨479, true, (1783/12500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 42, [67, 65, 18], ⟨359, true, (325031/1000000)⟩⟩, ⟨.polynomial 73, [14, 20, 46], ⟨568, true, (5761/15625)⟩⟩, ⟨.polynomial 86, [24], ⟨135, false, (174461/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 74, 26, 84, 39, 32, 2], ⟨356, true, (20069/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [61, 71, 6, 41, 61], ⟨37, false, (452449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 71, 82, 29, 19, 46, 65], ⟨678, true, (2127/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 72, 83, 30, 7, 71, 49], ⟨679, true, (78453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [63, 73, 84, 31, 41, 34, 32], ⟨689, true, (38119/100000)⟩⟩]
def state59 : List Endpoint := [⟨689, true, (38119/100000)⟩, ⟨679, true, (78453/500000)⟩, ⟨678, true, (2127/20000)⟩, ⟨37, false, (452449/1000000)⟩, ⟨356, true, (20069/50000)⟩, ⟨135, false, (174461/200000)⟩, ⟨568, true, (5761/15625)⟩, ⟨359, true, (325031/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [62, 50, 86, 88, 11, 43], ⟨68, true, (36933/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [42, 22, 84, 87, 92, 38, 48], ⟨236, true, (145197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [62, 8, 1, 88, 31, 44], ⟨69, true, (48413/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 9, 2, 89, 87, 72, 36], ⟨169, true, (15579/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [64, 31, 26, 14, 88, 73, 37], ⟨179, true, (20537/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [13, 6, 2, 88, 30, 54, 40], ⟨368, true, (8971/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 6, 3, 5, 46, 78, 77], ⟨456, true, (23571/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 22, 80, 26, 81, 35, 3], ⟨167, true, (53501/500000)⟩⟩]
def state60 : List Endpoint := [⟨167, true, (53501/500000)⟩, ⟨456, true, (23571/100000)⟩, ⟨368, true, (8971/62500)⟩, ⟨179, true, (20537/100000)⟩, ⟨169, true, (15579/125000)⟩, ⟨69, true, (48413/500000)⟩, ⟨236, true, (145197/1000000)⟩, ⟨68, true, (36933/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 29, 54, 83, 85, 80, 42], ⟨478, true, (16029/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [64, 77, 36, 27, 46, 45, 91], ⟨237, true, (77513/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 78, 37, 28, 14, 84, 4], ⟨367, true, (17647/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [65, 13, 38, 32, 55, 43, 36], ⟨37, true, (115547/500000)⟩⟩, ⟨.polynomial 48, [95, 1], ⟨35, true, (370513/500000)⟩⟩, ⟨.polynomial 49, [96, 15], ⟨58, true, (3531/5000)⟩⟩, ⟨.polynomial 50, [97, 16], ⟨89, true, (3531/5000)⟩⟩, ⟨.polynomial 51, [85, 7], ⟨124, true, (176713/250000)⟩⟩]
def state61 : List Endpoint := [⟨124, true, (176713/250000)⟩, ⟨89, true, (3531/5000)⟩, ⟨58, true, (3531/5000)⟩, ⟨35, true, (370513/500000)⟩, ⟨37, true, (115547/500000)⟩, ⟨367, true, (17647/125000)⟩, ⟨237, true, (77513/500000)⟩, ⟨478, true, (16029/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨124, true, (176713/250000)⟩, ⟨89, true, (3531/5000)⟩, ⟨58, true, (3531/5000)⟩, ⟨35, true, (370513/500000)⟩, ⟨37, true, (115547/500000)⟩, ⟨367, true, (17647/125000)⟩, ⟨237, true, (77513/500000)⟩, ⟨478, true, (16029/125000)⟩, ⟨167, true, (53501/500000)⟩, ⟨456, true, (23571/100000)⟩, ⟨179, true, (20537/100000)⟩, ⟨169, true, (15579/125000)⟩, ⟨69, true, (48413/500000)⟩, ⟨236, true, (145197/1000000)⟩, ⟨68, true, (36933/250000)⟩, ⟨679, true, (78453/500000)⟩, ⟨678, true, (2127/20000)⟩, ⟨37, false, (452449/1000000)⟩, ⟨135, false, (174461/200000)⟩, ⟨359, true, (325031/1000000)⟩, ⟨57, true, (165183/500000)⟩, ⟨13, true, (69957/200000)⟩, ⟨356, false, (61903/100000)⟩, ⟨25, true, (40877/125000)⟩, ⟨137, true, (4397/25000)⟩, ⟨168, true, (129331/1000000)⟩, ⟨369, true, (192041/1000000)⟩, ⟨78, true, (164741/1000000)⟩, ⟨358, true, (10211/100000)⟩, ⟨38, true, (23209/200000)⟩, ⟨59, true, (16223/125000)⟩, ⟨36, true, (32757/200000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 26, 28, 29, 30, 32, 33, 36, 38, 40, 41, 45, 48, 51, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 0, [45, 4, 55], ⟨57, false, (551721/1000000)⟩⟩, ⟨.polynomial 76, [32, 13, 27], ⟨39, true, (113163/250000)⟩⟩, ⟨.polynomial 1, [70, 68, 11], ⟨45, true, (42171/100000)⟩⟩, ⟨.polynomial 53, [70, 30, 10], ⟨48, true, (385973/1000000)⟩⟩, ⟨.polynomial 55, [69, 67, 12], ⟨17, true, (146501/500000)⟩⟩, ⟨.polynomial 56, [70, 19, 30], ⟨18, true, (370063/1000000)⟩⟩, ⟨.polynomial 57, [69, 18, 21], ⟨79, true, (86683/250000)⟩⟩, ⟨.polynomial 58, [13, 68, 62], ⟨235, true, (170513/500000)⟩⟩]
def state62 : List Endpoint := [⟨235, true, (170513/500000)⟩, ⟨79, true, (86683/250000)⟩, ⟨18, true, (370063/1000000)⟩, ⟨17, true, (146501/500000)⟩, ⟨48, true, (385973/1000000)⟩, ⟨45, true, (42171/100000)⟩, ⟨39, true, (113163/250000)⟩, ⟨57, false, (551721/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [21, 68, 62], ⟨123, true, (331197/1000000)⟩⟩, ⟨.polynomial 63, [59, 16, 25], ⟨468, true, (163791/500000)⟩⟩, ⟨.polynomial 64, [58, 20, 57], ⟨189, true, (39137/100000)⟩⟩, ⟨.polynomial 77, [82, 13, 34, 40, 56], ⟨28, true, (59159/500000)⟩⟩, ⟨.polynomial 4, [15, 76, 33, 42, 55], ⟨15, true, (8543/62500)⟩⟩, ⟨.polynomial 78, [16, 76, 17, 79, 12], ⟨36, true, (163863/1000000)⟩⟩, ⟨.polynomial 5, [82, 16, 10, 80, 56], ⟨68, true, (147741/1000000)⟩⟩, ⟨.polynomial 79, [81, 16, 45, 0, 55], ⟨69, true, (96831/1000000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (96831/1000000)⟩, ⟨68, true, (147741/1000000)⟩, ⟨36, true, (163863/1000000)⟩, ⟨15, true, (8543/62500)⟩, ⟨28, true, (59159/500000)⟩, ⟨189, true, (39137/100000)⟩, ⟨468, true, (163791/500000)⟩, ⟨123, true, (331197/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 80, [19, 68, 13, 44, 56], ⟨345, true, (63893/500000)⟩⟩, ⟨.polynomial 7, [20, 66, 4, 36, 35], ⟨59, true, (25987/200000)⟩⟩, ⟨.polynomial 10, [18, 72, 78, 76, 56], ⟨146, true, (85961/500000)⟩⟩, ⟨.polynomial 81, [39, 52, 46, 74, 36], ⟨578, true, (11813/100000)⟩⟩, ⟨.polynomial 12, [40, 73, 13, 75, 37], ⟨579, true, (17397/125000)⟩⟩, ⟨.polynomial 13, [9, 53, 22, 83, 58], ⟨38, true, (3627/31250)⟩⟩, ⟨.polynomial 14, [0, 74, 24, 79, 63], ⟨358, true, (25529/250000)⟩⟩, ⟨.polynomial 21, [26, 82, 42, 92, 5, 36, 66], ⟨256, true, (14111/100000)⟩⟩]
def state64 : List Endpoint := [⟨256, true, (14111/100000)⟩, ⟨358, true, (25529/250000)⟩, ⟨38, true, (3627/31250)⟩, ⟨579, true, (17397/125000)⟩, ⟨578, true, (11813/100000)⟩, ⟨146, true, (85961/500000)⟩, ⟨59, true, (25987/200000)⟩, ⟨345, true, (63893/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [87, 1, 40, 27, 9, 79, 46], ⟨78, true, (82423/500000)⟩⟩, ⟨.polynomial 25, [91, 49, 88, 81, 45, 79, 69], ⟨567, true, (144427/1000000)⟩⟩, ⟨.polynomial 68, [23, 59, 78, 30, 22, 81, 66], ⟨347, true, (12103/100000)⟩⟩, ⟨.polynomial 82, [21, 6, 16, 47, 91, 7, 66], ⟨157, true, (13679/62500)⟩⟩, ⟨.polynomial 27, [6, 39, 60, 93, 29, 82, 71], ⟨168, true, (32337/250000)⟩⟩, ⟨.polynomial 28, [7, 39, 61, 24, 27, 77, 68], ⟨137, true, (22003/125000)⟩⟩, ⟨.polynomial 83, [27, 77, 82, 23, 26, 9, 70], ⟨479, true, (71429/500000)⟩⟩, ⟨.polynomial 32, [100, 97, 7], ⟨25, true, (32711/100000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (32711/100000)⟩, ⟨479, true, (71429/500000)⟩, ⟨137, true, (22003/125000)⟩, ⟨168, true, (32337/250000)⟩, ⟨157, true, (13679/62500)⟩, ⟨347, true, (12103/100000)⟩, ⟨567, true, (144427/1000000)⟩, ⟨78, true, (82423/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 87, [77, 18, 98], ⟨356, false, (77369/125000)⟩⟩, ⟨.polynomial 33, [19, 98, 87], ⟨13, true, (349863/1000000)⟩⟩, ⟨.polynomial 37, [101, 9, 41], ⟨48, true, (193039/500000)⟩⟩, ⟨.polynomial 38, [101, 98, 9], ⟨57, true, (330427/1000000)⟩⟩, ⟨.polynomial 84, [99, 20, 51], ⟨79, true, (346737/1000000)⟩⟩, ⟨.polynomial 85, [12, 76, 84], ⟨79, false, (61843/100000)⟩⟩, ⟨.polynomial 42, [93, 91, 17], ⟨359, true, (40647/125000)⟩⟩, ⟨.polynomial 73, [13, 19, 55], ⟨568, true, (368907/1000000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (368907/1000000)⟩, ⟨359, true, (40647/125000)⟩, ⟨79, false, (61843/100000)⟩, ⟨79, true, (346737/1000000)⟩, ⟨57, true, (330427/1000000)⟩, ⟨48, true, (193039/500000)⟩, ⟨13, true, (349863/1000000)⟩, ⟨356, false, (77369/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, true, (368907/1000000)⟩, ⟨359, true, (40647/125000)⟩, ⟨79, false, (61843/100000)⟩, ⟨79, true, (346737/1000000)⟩, ⟨57, true, (330427/1000000)⟩, ⟨48, true, (193039/500000)⟩, ⟨13, true, (349863/1000000)⟩, ⟨356, false, (77369/125000)⟩, ⟨25, true, (32711/100000)⟩, ⟨479, true, (71429/500000)⟩, ⟨137, true, (22003/125000)⟩, ⟨168, true, (32337/250000)⟩, ⟨157, true, (13679/62500)⟩, ⟨347, true, (12103/100000)⟩, ⟨567, true, (144427/1000000)⟩, ⟨78, true, (82423/500000)⟩, ⟨38, true, (3627/31250)⟩, ⟨578, true, (11813/100000)⟩, ⟨146, true, (85961/500000)⟩, ⟨59, true, (25987/200000)⟩, ⟨345, true, (63893/500000)⟩, ⟨69, true, (96831/1000000)⟩, ⟨36, true, (163863/1000000)⟩, ⟨189, true, (39137/100000)⟩, ⟨468, true, (163791/500000)⟩, ⟨123, true, (331197/1000000)⟩, ⟨235, true, (170513/500000)⟩, ⟨45, true, (42171/100000)⟩, ⟨57, false, (551721/1000000)⟩, ⟨89, true, (3531/5000)⟩, ⟨58, true, (3531/5000)⟩, ⟨35, true, (370513/500000)⟩, ⟨37, true, (115547/500000)⟩, ⟨367, true, (17647/125000)⟩, ⟨237, true, (77513/500000)⟩, ⟨456, true, (23571/100000)⟩, ⟨179, true, (20537/100000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 37, 39, 41, 42, 43, 44, 45, 46, 49, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 86, [20], ⟨135, false, (436107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [52, 65, 22, 75, 32, 27, 2], ⟨356, true, (401517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [52, 62, 6, 34, 52], ⟨37, false, (113097/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [52, 62, 73, 25, 18, 41, 56], ⟨678, true, (21273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 63, 74, 26, 7, 62, 40], ⟨679, true, (78527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [54, 64, 75, 27, 34, 42, 28], ⟨689, true, (95321/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [53, 41, 77, 79, 11, 36], ⟨68, true, (29551/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [35, 21, 75, 78, 83, 33, 41], ⟨236, true, (145263/1000000)⟩⟩]
def state67 : List Endpoint := [⟨236, true, (145263/1000000)⟩, ⟨68, true, (29551/200000)⟩, ⟨689, true, (95321/250000)⟩, ⟨679, true, (78527/500000)⟩, ⟨678, true, (21273/200000)⟩, ⟨37, false, (113097/250000)⟩, ⟨356, true, (401517/1000000)⟩, ⟨135, false, (436107/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [53, 8, 1, 79, 27, 37], ⟨69, true, (48429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [54, 9, 2, 80, 78, 63, 32], ⟨169, true, (62333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [55, 27, 25, 14, 79, 64, 33], ⟨179, true, (205509/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [13, 6, 2, 79, 27, 49, 48], ⟨368, true, (71773/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [56, 6, 3, 5, 39, 69, 68], ⟨456, true, (236027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 22, 71, 26, 72, 31, 3], ⟨167, true, (107013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 28, 47, 74, 76, 71, 38], ⟨478, true, (64123/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [55, 68, 32, 27, 41, 40, 82], ⟨237, true, (31019/200000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (31019/200000)⟩, ⟨478, true, (64123/500000)⟩, ⟨167, true, (107013/1000000)⟩, ⟨456, true, (236027/1000000)⟩, ⟨368, true, (71773/500000)⟩, ⟨179, true, (205509/1000000)⟩, ⟨169, true, (62333/500000)⟩, ⟨69, true, (48429/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 69, 33, 28, 14, 75, 4], ⟨367, true, (14121/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 13, 34, 31, 48, 39, 33], ⟨37, true, (231157/1000000)⟩⟩, ⟨.polynomial 48, [86, 1], ⟨35, true, (37053/50000)⟩⟩, ⟨.polynomial 49, [87, 15], ⟨58, true, (141243/200000)⟩⟩, ⟨.polynomial 50, [88, 16], ⟨89, true, (141243/200000)⟩⟩, ⟨.polynomial 51, [76, 7], ⟨124, true, (706863/1000000)⟩⟩, ⟨.polynomial 0, [72, 4, 82], ⟨57, false, (275829/500000)⟩⟩, ⟨.polynomial 1, [96, 94, 10], ⟨45, true, (422027/1000000)⟩⟩]
def state69 : List Endpoint := [⟨45, true, (422027/1000000)⟩, ⟨57, false, (275829/500000)⟩, ⟨124, true, (706863/1000000)⟩, ⟨89, true, (141243/200000)⟩, ⟨58, true, (141243/200000)⟩, ⟨35, true, (37053/50000)⟩, ⟨37, true, (231157/1000000)⟩, ⟨367, true, (14121/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨45, true, (422027/1000000)⟩, ⟨57, false, (275829/500000)⟩, ⟨124, true, (706863/1000000)⟩, ⟨89, true, (141243/200000)⟩, ⟨58, true, (141243/200000)⟩, ⟨35, true, (37053/50000)⟩, ⟨37, true, (231157/1000000)⟩, ⟨367, true, (14121/100000)⟩, ⟨237, true, (31019/200000)⟩, ⟨478, true, (64123/500000)⟩, ⟨456, true, (236027/1000000)⟩, ⟨179, true, (205509/1000000)⟩, ⟨69, true, (48429/500000)⟩, ⟨236, true, (145263/1000000)⟩, ⟨68, true, (29551/200000)⟩, ⟨679, true, (78527/500000)⟩, ⟨678, true, (21273/200000)⟩, ⟨37, false, (113097/250000)⟩, ⟨135, false, (436107/500000)⟩, ⟨359, true, (40647/125000)⟩, ⟨57, true, (330427/1000000)⟩, ⟨13, true, (349863/1000000)⟩, ⟨356, false, (77369/125000)⟩, ⟨25, true, (32711/100000)⟩, ⟨137, true, (22003/125000)⟩, ⟨168, true, (32337/250000)⟩, ⟨78, true, (82423/500000)⟩, ⟨38, true, (3627/31250)⟩, ⟨59, true, (25987/200000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 19, 20, 21, 23, 25, 28, 30, 31, 32, 34, 35, 39, 40, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 53, [64, 26, 9], ⟨48, true, (96523/250000)⟩⟩, ⟨.polynomial 56, [63, 15, 26], ⟨18, true, (370103/1000000)⟩⟩, ⟨.polynomial 57, [62, 14, 17], ⟨79, true, (10841/31250)⟩⟩, ⟨.polynomial 58, [11, 61, 55], ⟨235, true, (68219/200000)⟩⟩, ⟨.polynomial 63, [51, 13, 20], ⟨468, true, (327611/1000000)⟩⟩, ⟨.polynomial 64, [50, 16, 49], ⟨189, true, (391509/1000000)⟩⟩, ⟨.polynomial 77, [74, 10, 29, 33, 48], ⟨28, true, (118339/1000000)⟩⟩, ⟨.polynomial 4, [12, 68, 28, 35, 47], ⟨15, true, (2137/15625)⟩⟩]
def state70 : List Endpoint := [⟨15, true, (2137/15625)⟩, ⟨28, true, (118339/1000000)⟩, ⟨189, true, (391509/1000000)⟩, ⟨468, true, (327611/1000000)⟩, ⟨235, true, (68219/200000)⟩, ⟨79, true, (10841/31250)⟩, ⟨18, true, (370103/1000000)⟩, ⟨48, true, (96523/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 78, [13, 68, 14, 71, 9], ⟨36, true, (81949/500000)⟩⟩, ⟨.polynomial 5, [74, 13, 8, 72, 48], ⟨68, true, (147759/1000000)⟩⟩, ⟨.polynomial 79, [73, 13, 38, 0, 47], ⟨69, true, (96861/1000000)⟩⟩, ⟨.polynomial 7, [16, 57, 3, 30, 29], ⟨59, true, (26001/200000)⟩⟩, ⟨.polynomial 10, [14, 63, 69, 67, 47], ⟨146, true, (171923/1000000)⟩⟩, ⟨.polynomial 81, [33, 43, 39, 65, 30], ⟨578, true, (118183/1000000)⟩⟩, ⟨.polynomial 12, [34, 64, 11, 66, 31], ⟨579, true, (34811/250000)⟩⟩, ⟨.polynomial 13, [8, 44, 18, 74, 49], ⟨38, true, (116073/1000000)⟩⟩]
def state71 : List Endpoint := [⟨38, true, (116073/1000000)⟩, ⟨579, true, (34811/250000)⟩, ⟨578, true, (118183/1000000)⟩, ⟨146, true, (171923/1000000)⟩, ⟨59, true, (26001/200000)⟩, ⟨69, true, (96861/1000000)⟩, ⟨68, true, (147759/1000000)⟩, ⟨36, true, (81949/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 14, [0, 65, 20, 70, 54], ⟨358, true, (102119/1000000)⟩⟩, ⟨.polynomial 21, [22, 73, 36, 83, 5, 30, 57], ⟨256, true, (4411/31250)⟩⟩, ⟨.polynomial 67, [78, 1, 34, 23, 8, 70, 40], ⟨78, true, (82447/500000)⟩⟩, ⟨.polynomial 25, [82, 43, 79, 72, 39, 70, 60], ⟨567, true, (18057/125000)⟩⟩, ⟨.polynomial 68, [20, 50, 69, 26, 19, 72, 57], ⟨347, true, (121091/1000000)⟩⟩, ⟨.polynomial 82, [19, 6, 15, 41, 82, 7, 57], ⟨157, true, (27373/125000)⟩⟩, ⟨.polynomial 83, [22, 66, 71, 19, 21, 7, 59], ⟨479, true, (142959/1000000)⟩⟩, ⟨.polynomial 32, [89, 86, 5], ⟨25, true, (20447/62500)⟩⟩]
def state72 : List Endpoint := [⟨25, true, (20447/62500)⟩, ⟨479, true, (142959/1000000)⟩, ⟨157, true, (27373/125000)⟩, ⟨347, true, (121091/1000000)⟩, ⟨567, true, (18057/125000)⟩, ⟨78, true, (82447/500000)⟩, ⟨256, true, (4411/31250)⟩, ⟨358, true, (102119/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [66, 15, 87], ⟨356, false, (618917/1000000)⟩⟩, ⟨.polynomial 37, [89, 6, 34], ⟨48, true, (19307/50000)⟩⟩, ⟨.polynomial 38, [89, 86, 6], ⟨57, true, (41307/125000)⟩⟩, ⟨.polynomial 84, [87, 16, 42], ⟨79, true, (69383/200000)⟩⟩, ⟨.polynomial 85, [9, 64, 72], ⟨79, false, (309191/500000)⟩⟩, ⟨.polynomial 42, [81, 79, 14], ⟨359, true, (81311/250000)⟩⟩, ⟨.polynomial 73, [10, 16, 46], ⟨568, true, (92251/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 87, 20, 97, 36, 27, 1], ⟨356, true, (20079/50000)⟩⟩]
def state73 : List Endpoint := [⟨356, true, (20079/50000)⟩, ⟨568, true, (92251/250000)⟩, ⟨359, true, (81311/250000)⟩, ⟨79, false, (309191/500000)⟩, ⟨79, true, (69383/200000)⟩, ⟨57, true, (41307/125000)⟩, ⟨48, true, (19307/50000)⟩, ⟨356, false, (618917/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨356, true, (20079/50000)⟩, ⟨568, true, (92251/250000)⟩, ⟨79, false, (309191/500000)⟩, ⟨79, true, (69383/200000)⟩, ⟨57, true, (41307/125000)⟩, ⟨48, true, (19307/50000)⟩, ⟨356, false, (618917/1000000)⟩, ⟨25, true, (20447/62500)⟩, ⟨479, true, (142959/1000000)⟩, ⟨157, true, (27373/125000)⟩, ⟨347, true, (121091/1000000)⟩, ⟨567, true, (18057/125000)⟩, ⟨78, true, (82447/500000)⟩, ⟨38, true, (116073/1000000)⟩, ⟨578, true, (118183/1000000)⟩, ⟨146, true, (171923/1000000)⟩, ⟨59, true, (26001/200000)⟩, ⟨36, true, (81949/500000)⟩, ⟨189, true, (391509/1000000)⟩, ⟨468, true, (327611/1000000)⟩, ⟨235, true, (68219/200000)⟩, ⟨45, true, (422027/1000000)⟩, ⟨57, false, (275829/500000)⟩, ⟨89, true, (141243/200000)⟩, ⟨58, true, (141243/200000)⟩, ⟨35, true, (37053/50000)⟩, ⟨37, true, (231157/1000000)⟩, ⟨367, true, (14121/100000)⟩, ⟨237, true, (31019/200000)⟩, ⟨456, true, (236027/1000000)⟩, ⟨179, true, (205509/1000000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨568, false, (9791/15625)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 23, 26, 27, 28, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [42, 51, 4, 26, 42], ⟨37, false, (452359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [42, 51, 59, 18, 13, 33, 45], ⟨678, true, (26593/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [43, 52, 60, 19, 5, 51, 32], ⟨679, true, (491/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [44, 53, 61, 20, 26, 34, 21], ⟨689, true, (190663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [44, 33, 63, 65, 9, 28], ⟨68, true, (29553/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [27, 16, 61, 64, 68, 25, 33], ⟨236, true, (36323/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [44, 7, 1, 65, 22, 29], ⟨69, true, (96873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [45, 8, 2, 66, 64, 52, 25], ⟨169, true, (124681/1000000)⟩⟩]
def state74 : List Endpoint := [⟨169, true, (124681/1000000)⟩, ⟨69, true, (96873/1000000)⟩, ⟨236, true, (36323/250000)⟩, ⟨68, true, (29553/200000)⟩, ⟨689, true, (190663/500000)⟩, ⟨679, true, (491/3125)⟩, ⟨678, true, (26593/250000)⟩, ⟨37, false, (452359/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [10, 5, 1, 64, 21, 40, 39], ⟨368, true, (2871/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [46, 5, 2, 4, 30, 57, 56], ⟨456, true, (236181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 18, 59, 20, 60, 25, 2], ⟨167, true, (107017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [17, 22, 38, 62, 63, 59, 30], ⟨478, true, (128253/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 56, 26, 21, 12, 62, 3], ⟨367, true, (70613/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 11, 27, 24, 38, 30, 26], ⟨37, true, (231187/1000000)⟩⟩, ⟨.polynomial 48, [70, 1], ⟨35, true, (185269/250000)⟩⟩, ⟨.polynomial 49, [71, 13], ⟨58, true, (353111/500000)⟩⟩]
def state75 : List Endpoint := [⟨58, true, (353111/500000)⟩, ⟨35, true, (185269/250000)⟩, ⟨37, true, (231187/1000000)⟩, ⟨367, true, (70613/500000)⟩, ⟨478, true, (128253/1000000)⟩, ⟨167, true, (107017/1000000)⟩, ⟨456, true, (236181/1000000)⟩, ⟨368, true, (2871/20000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨58, true, (353111/500000)⟩, ⟨35, true, (185269/250000)⟩, ⟨37, true, (231187/1000000)⟩, ⟨478, true, (128253/1000000)⟩, ⟨167, true, (107017/1000000)⟩, ⟨456, true, (236181/1000000)⟩, ⟨169, true, (124681/1000000)⟩, ⟨69, true, (96873/1000000)⟩, ⟨236, true, (36323/250000)⟩, ⟨679, true, (491/3125)⟩, ⟨678, true, (26593/250000)⟩, ⟨37, false, (452359/1000000)⟩, ⟨57, true, (41307/125000)⟩, ⟨356, false, (618917/1000000)⟩, ⟨25, true, (20447/62500)⟩, ⟨78, true, (82447/500000)⟩, ⟨38, true, (116073/1000000)⟩, ⟨389, true, (301409/1000000)⟩, ⟨378, true, (115409/1000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨289, false, (109140067341/125000000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 20, 22, 23, 28, 29, 47, 48, 51, 52, 54, 55, 56, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [36, 10], ⟨89, true, (353111/500000)⟩⟩, ⟨.polynomial 51, [28, 5], ⟨124, true, (706867/1000000)⟩⟩, ⟨.polynomial 0, [26, 4, 33], ⟨57, false, (137907/250000)⟩⟩, ⟨.polynomial 1, [43, 41, 8], ⟨45, true, (422181/1000000)⟩⟩, ⟨.polynomial 53, [43, 19, 7], ⟨48, true, (386147/1000000)⟩⟩, ⟨.polynomial 57, [41, 12, 14], ⟨79, true, (346993/1000000)⟩⟩, ⟨.polynomial 59, [14, 40, 36], ⟨123, true, (82823/250000)⟩⟩, ⟨.polynomial 60, [41, 40, 13], ⟨129, true, (310681/1000000)⟩⟩]
def state76 : List Endpoint := [⟨129, true, (310681/1000000)⟩, ⟨123, true, (82823/250000)⟩, ⟨79, true, (346993/1000000)⟩, ⟨48, true, (386147/1000000)⟩, ⟨45, true, (422181/1000000)⟩, ⟨57, false, (137907/250000)⟩, ⟨124, true, (706867/1000000)⟩, ⟨89, true, (353111/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 77, [50, 8, 22, 24, 32], ⟨28, true, (118349/1000000)⟩⟩, ⟨.polynomial 78, [10, 45, 11, 47, 6], ⟨36, true, (32783/200000)⟩⟩, ⟨.polynomial 5, [50, 10, 5, 48, 33], ⟨68, true, (147767/1000000)⟩⟩, ⟨.polynomial 12, [23, 40, 5, 42, 22], ⟨579, true, (34819/250000)⟩⟩, ⟨.polynomial 13, [3, 29, 11, 47, 32], ⟨38, true, (58039/500000)⟩⟩, ⟨.polynomial 14, [0, 41, 13, 45, 35], ⟨358, true, (102121/1000000)⟩⟩, ⟨.polynomial 67, [50, 0, 24, 15, 3, 45, 27], ⟨78, true, (41229/250000)⟩⟩, ⟨.polynomial 68, [11, 33, 43, 17, 10, 46, 36], ⟨347, true, (121121/1000000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (121121/1000000)⟩, ⟨78, true, (41229/250000)⟩, ⟨358, true, (102121/1000000)⟩, ⟨38, true, (58039/500000)⟩, ⟨579, true, (34819/250000)⟩, ⟨68, true, (147767/1000000)⟩, ⟨36, true, (32783/200000)⟩, ⟨28, true, (118349/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 83, [12, 41, 44, 10, 11, 4, 37], ⟨479, true, (143007/1000000)⟩⟩, ⟨.polynomial 33, [7, 54, 47], ⟨13, true, (69983/200000)⟩⟩, ⟨.polynomial 37, [57, 3, 21], ⟨48, true, (386169/1000000)⟩⟩, ⟨.polynomial 42, [50, 48, 7], ⟨359, true, (81319/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [43, 25, 58, 60, 1, 20], ⟨68, true, (14777/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 4, 50, 5, 14, 19, 13], ⟨127, true, (22537/62500)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (22537/62500)⟩, ⟨68, true, (14777/100000)⟩, ⟨359, true, (81319/250000)⟩, ⟨48, true, (386169/1000000)⟩, ⟨13, true, (69983/200000)⟩, ⟨479, true, (143007/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-185269/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-69983/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-386169/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-353111/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-353111/500000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-82823/250000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-706867/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-310681/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-81319/250000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-14777/100000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-41229/250000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-22537/62500),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [((26962076569/35032600000),[]), (-1,[6]), (-1,[7])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (185269/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((185269/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (69983/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((69983/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (386169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((386169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (353111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((353111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (353111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((353111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (82823/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((82823/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (706867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((706867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (310681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((310681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (81319/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((81319/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨68, true, (14777/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((14777/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (41229/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((41229/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨127, true, (22537/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((22537/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.lower_support_cost
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hh : h ≤ ((175163/200000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,BoundsRmpppmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((175163/200000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,BoundsRmpppmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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

def terminalBox : Box := [((124317/1000000),(462349/1000000)), ((25219/200000),(245061/500000)), ((7861/12500),(436957/500000)), ((509993/1000000),(172371/200000)), ((509993/1000000),(436957/500000)), ((310101/500000),(172371/200000)), ((17941/125000),(433449/1000000)), ((68123/250000),(309053/500000)), ((221669/500000),(78113/100000)), ((72301/250000),(682023/1000000)), ((806161/1000000),1), ((124317/1000000),(57087/125000)), ((20071/100000),(548893/1000000)), ((207563/250000),1)]

def box0 : Box := [((30931/250000),(473047/1000000)), ((24837/200000),(99229/200000)), ((614629/1000000),(175163/200000)), ((509893/1000000),(872577/1000000)), ((500727/1000000),(175163/200000)), ((539801/1000000),(872577/1000000)), ((24837/200000),(221409/500000)), ((67391/250000),(128533/200000)), ((435123/1000000),(156563/200000)), ((140201/500000),(10863/15625)), ((161187/200000),1), ((30931/250000),(463339/1000000)), ((145963/1000000),(55637/100000)), ((414973/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(614629/1000000)⟩, ⟨1,0,false,(473047/1000000)⟩, ⟨2,3,true,(509893/1000000)⟩, ⟨3,10,true,(759611/1000000)⟩, ⟨3,11,false,(463339/1000000)⟩, ⟨4,10,true,(161187/200000)⟩, ⟨4,13,true,(414973/500000)⟩, ⟨5,1,false,(99229/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30931/250000),(473047/1000000)), ((24837/200000),(99229/200000)), ((614629/1000000),(175163/200000)), ((509893/1000000),(872577/1000000)), ((500727/1000000),(175163/200000)), ((135923/250000),(34839/40000)), ((15557/125000),(221409/500000)), ((135747/500000),(32051/50000)), ((435123/1000000),(156563/200000)), ((902/3125),(10863/15625)), ((161187/200000),1), ((30931/250000),(463339/1000000)), ((6201/40000),(550539/1000000)), ((414973/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(135923/250000)⟩, ⟨7,12,true,(6201/40000)⟩, ⟨8,12,false,(550539/1000000)⟩, ⟨9,5,false,(34839/40000)⟩, ⟨10,6,true,(15557/125000)⟩, ⟨11,7,false,(32051/50000)⟩, ⟨12,7,true,(135747/500000)⟩, ⟨13,9,true,(902/3125)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((30931/250000),(473047/1000000)), ((24837/200000),(99229/200000)), ((614629/1000000),(109443/125000)), ((509893/1000000),(870927/1000000)), ((500727/1000000),(109443/125000)), ((135923/250000),(870927/1000000)), ((15557/125000),(438013/1000000)), ((135747/500000),(32051/50000)), ((439067/1000000),(156563/200000)), ((902/3125),(346403/500000)), ((161187/200000),1), ((30931/250000),(463339/1000000)), ((6201/40000),(550539/1000000)), ((414973/500000),1)]
def cutGroup2 : List Cut := [⟨14,6,false,(438013/1000000)⟩, ⟨15,8,true,(439067/1000000)⟩, ⟨16,9,false,(346403/500000)⟩, ⟨17,3,false,(34839/40000)⟩, ⟨18,2,false,(109443/125000)⟩, ⟨19,4,false,(109443/125000)⟩, ⟨20,3,false,(870927/1000000)⟩, ⟨21,5,false,(870927/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123821/1000000),(471273/1000000)), ((389/3125),(99229/200000)), ((62233/100000),(109443/125000)), ((509893/1000000),(870927/1000000)), ((509893/1000000),(109443/125000)), ((77381/125000),(870927/1000000)), ((15557/125000),(438013/1000000)), ((135747/500000),(32051/50000)), ((439067/1000000),(156563/200000)), ((902/3125),(346403/500000)), ((161187/200000),1), ((30931/250000),(22857/50000)), ((6201/40000),(550539/1000000)), ((414973/500000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(7779/62500)⟩, ⟨23,2,true,(62233/100000)⟩, ⟨23,5,true,(77381/125000)⟩, ⟨24,4,true,(509893/1000000)⟩, ⟨25,0,true,(123821/1000000)⟩, ⟨26,1,true,(389/3125)⟩, ⟨1,0,false,(471273/1000000)⟩, ⟨3,11,false,(22857/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123821/1000000),(471273/1000000)), ((389/3125),(247577/500000)), ((62233/100000),(2736/3125)), ((509893/1000000),(870927/1000000)), ((509893/1000000),(109443/125000)), ((77381/125000),(86291/100000)), ((15557/125000),(438013/1000000)), ((135747/500000),(32051/50000)), ((439067/1000000),(156563/200000)), ((902/3125),(346403/500000)), ((805963/1000000),1), ((7739/62500),(22857/50000)), ((197159/1000000),(137567/250000)), ((829989/1000000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(805963/1000000)⟩, ⟨4,13,true,(829989/1000000)⟩, ⟨27,11,true,(7739/62500)⟩, ⟨5,1,false,(247577/500000)⟩, ⟨7,12,true,(197159/1000000)⟩, ⟨28,2,false,(2736/3125)⟩, ⟨8,12,false,(137567/250000)⟩, ⟨9,5,false,(86291/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123821/1000000),(471273/1000000)), ((389/3125),(247577/500000)), ((62233/100000),(2736/3125)), ((509893/1000000),(870927/1000000)), ((509893/1000000),(109443/125000)), ((77381/125000),(86291/100000)), ((69667/500000),(437023/1000000)), ((271591/1000000),(63267/100000)), ((442417/1000000),(782537/1000000)), ((144369/500000),(346403/500000)), ((805963/1000000),1), ((7739/62500),(22857/50000)), ((197159/1000000),(137567/250000)), ((829989/1000000),1)]
def cutGroup5 : List Cut := [⟨10,6,true,(12583/100000)⟩, ⟨11,7,false,(63267/100000)⟩, ⟨12,7,true,(271591/1000000)⟩, ⟨13,9,true,(144369/500000)⟩, ⟨29,6,true,(69667/500000)⟩, ⟨14,6,false,(437023/1000000)⟩, ⟨30,8,false,(782537/1000000)⟩, ⟨15,8,true,(442417/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123821/1000000),(471273/1000000)), ((125877/1000000),(247577/500000)), ((62233/100000),(874169/1000000)), ((509893/1000000),(107829/125000)), ((509893/1000000),(874169/1000000)), ((77381/125000),(107829/125000)), ((69667/500000),(437023/1000000)), ((271591/1000000),(63267/100000)), ((442417/1000000),(782537/1000000)), ((144369/500000),(345509/500000)), ((805963/1000000),1), ((7739/62500),(22857/50000)), ((197159/1000000),(137567/250000)), ((829989/1000000),1)]
def cutGroup6 : List Cut := [⟨16,9,false,(345509/500000)⟩, ⟨17,3,false,(86291/100000)⟩, ⟨31,4,false,(2736/3125)⟩, ⟨18,2,false,(874169/1000000)⟩, ⟨19,4,false,(874169/1000000)⟩, ⟨20,3,false,(107829/125000)⟩, ⟨21,5,false,(107829/125000)⟩, ⟨22,1,true,(125877/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124283/1000000),(462349/1000000)), ((31489/250000),(247577/500000)), ((314157/500000),(874169/1000000)), ((509993/1000000),(107829/125000)), ((509893/1000000),(874169/1000000)), ((620021/1000000),(107829/125000)), ((69667/500000),(437023/1000000)), ((271591/1000000),(126059/200000)), ((442417/1000000),(782537/1000000)), ((144369/500000),(345509/500000)), ((805963/1000000),1), ((7739/62500),(57087/125000)), ((197159/1000000),(137567/250000)), ((829989/1000000),1)]
def cutGroup7 : List Cut := [⟨23,2,true,(314157/500000)⟩, ⟨23,5,true,(620021/1000000)⟩, ⟨32,7,false,(126059/200000)⟩, ⟨25,0,true,(124283/1000000)⟩, ⟨26,1,true,(31489/250000)⟩, ⟨1,0,false,(462349/1000000)⟩, ⟨2,3,true,(509993/1000000)⟩, ⟨3,11,false,(57087/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124283/1000000),(462349/1000000)), ((31489/250000),(245061/500000)), ((314157/500000),(437021/500000)), ((509993/1000000),(107829/125000)), ((509893/1000000),(874169/1000000)), ((620021/1000000),(861907/1000000)), ((69667/500000),(437023/1000000)), ((271591/1000000),(126059/200000)), ((442417/1000000),(782537/1000000)), ((144369/500000),(345509/500000)), ((806161/1000000),1), ((15537/125000),(57087/125000)), ((20071/100000),(548893/1000000)), ((207563/250000),1)]
def cutGroup8 : List Cut := [⟨4,10,true,(806161/1000000)⟩, ⟨4,13,true,(207563/250000)⟩, ⟨27,11,true,(15537/125000)⟩, ⟨5,1,false,(245061/500000)⟩, ⟨7,12,true,(20071/100000)⟩, ⟨28,2,false,(437021/500000)⟩, ⟨8,12,false,(548893/1000000)⟩, ⟨9,5,false,(861907/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124283/1000000),(462349/1000000)), ((31489/250000),(245061/500000)), ((314157/500000),(437021/500000)), ((509993/1000000),(107829/125000)), ((509893/1000000),(874169/1000000)), ((620021/1000000),(861907/1000000)), ((17941/125000),(433449/1000000)), ((68123/250000),(309053/500000)), ((221669/500000),(78113/100000)), ((72301/250000),(345509/500000)), ((806161/1000000),1), ((15537/125000),(57087/125000)), ((20071/100000),(548893/1000000)), ((207563/250000),1)]
def cutGroup9 : List Cut := [⟨11,7,false,(309053/500000)⟩, ⟨12,7,true,(136027/500000)⟩, ⟨13,9,true,(72301/250000)⟩, ⟨33,7,true,(68123/250000)⟩, ⟨29,6,true,(17941/125000)⟩, ⟨14,6,false,(433449/1000000)⟩, ⟨30,8,false,(78113/100000)⟩, ⟨15,8,true,(221669/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124317/1000000),(462349/1000000)), ((31489/250000),(245061/500000)), ((314157/500000),(436957/500000)), ((509993/1000000),(172371/200000)), ((509893/1000000),(436957/500000)), ((620021/1000000),(861907/1000000)), ((17941/125000),(433449/1000000)), ((68123/250000),(309053/500000)), ((221669/500000),(78113/100000)), ((72301/250000),(682023/1000000)), ((806161/1000000),1), ((124317/1000000),(57087/125000)), ((20071/100000),(548893/1000000)), ((207563/250000),1)]
def cutGroup10 : List Cut := [⟨16,9,false,(682023/1000000)⟩, ⟨17,3,false,(861907/1000000)⟩, ⟨31,4,false,(437021/500000)⟩, ⟨34,0,true,(124317/1000000)⟩, ⟨35,11,true,(124317/1000000)⟩, ⟨18,2,false,(436957/500000)⟩, ⟨19,4,false,(436957/500000)⟩, ⟨20,3,false,(172371/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,5,false,(172371/200000)⟩, ⟨22,1,true,(25219/200000)⟩, ⟨23,2,true,(7861/12500)⟩, ⟨23,5,true,(310101/500000)⟩, ⟨24,4,true,(509993/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hbox hs hb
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
    (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6707880179/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1711722893/250000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((2676246041/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12678027321/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5618150261/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((86867173733/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-60973115989/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-82889795527/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6740677137/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9668215223/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((35854598119/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht11 (by rfl)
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
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41722990463/62500000000))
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((169747734933/250000000000))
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

def seeds : List Endpoint := [⟨189, false, (130397161061/200000000000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨148, false, (368769/500000)⟩, ⟨389, false, (7083294079/12500000000)⟩, ⟨139, false, (336167662879/500000000000)⟩, ⟨135, false, (436957/500000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨134, false, (172371/200000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨129, false, (108154816041/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨235, false, (747819/1000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨14, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨34, false, (202870721621/250000000000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨25, false, (41722990463/62500000000)⟩, ⟨24, false, (164538919933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (108999524309/1000000000000)⟩, ⟨145, true, (27629/200000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨345, true, (63043/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (91047326849/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (32416490643/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (17913131/48828125)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (130397161061/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((130397161061/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (81315884389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((81315884389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (368769/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((368769/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (7083294079/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((7083294079/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (336167662879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((336167662879/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (436957/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((436957/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (14802809107/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((14802809107/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (172371/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((172371/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (172925817409/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((172925817409/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (108154816041/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((108154816041/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10261188177/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10261188177/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (167170374461/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((167170374461/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (172371/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((172371/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (128902308849/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((128902308849/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (747819/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747819/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875683/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875683/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (368769/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((368769/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875683/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875683/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (368769/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((368769/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (368769/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((368769/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (169747734933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((169747734933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (833508364343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((833508364343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (161136195933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((161136195933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (436957/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((436957/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (202870721621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((202870721621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (517294713079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((517294713079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41722990463/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41722990463/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (164538919933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((164538919933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (108999524309/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-108999524309/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (27629/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-27629/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (105283328923/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-105283328923/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (261944405987/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-261944405987/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (63043/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-63043/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (91047326849/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-91047326849/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (32416490643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-32416490643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (17913131/48828125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-17913131/48828125))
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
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
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 73, 47], ⟨37, false, (250957/500000)⟩⟩, ⟨.polynomial 1, [79, 75, 39], ⟨45, true, (294999/1000000)⟩⟩, ⟨.polynomial 2, [91, 65, 87, 83, 23], ⟨28, true, (108563/1000000)⟩⟩, ⟨.polynomial 3, [87, 77, 86, 81, 23], ⟨36, true, (145303/1000000)⟩⟩, ⟨.polynomial 4, [87, 71, 86, 75, 25], ⟨15, true, (108563/1000000)⟩⟩, ⟨.polynomial 5, [83, 77, 81, 79, 25], ⟨68, true, (133269/1000000)⟩⟩, ⟨.polynomial 6, [95, 52, 89, 66, 20], ⟨38, true, (6117/62500)⟩⟩, ⟨.polynomial 7, [90, 56, 0, 59, 31], ⟨358, true, (47371/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (47371/500000)⟩, ⟨38, true, (6117/62500)⟩, ⟨68, true, (133269/1000000)⟩, ⟨15, true, (108563/1000000)⟩, ⟨36, true, (145303/1000000)⟩, ⟨28, true, (108563/1000000)⟩, ⟨45, true, (294999/1000000)⟩, ⟨37, false, (250957/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 66, 85, 67, 35], ⟨147, true, (8593/62500)⟩⟩, ⟨.polynomial 9, [92, 41, 4, 54, 14], ⟨59, true, (108513/1000000)⟩⟩, ⟨.polynomial 10, [83, 2, 82, 57, 33], ⟨578, true, (1041/10000)⟩⟩, ⟨.polynomial 11, [83, 47, 1, 48, 31], ⟨589, true, (54959/500000)⟩⟩, ⟨.polynomial 12, [74, 44, 69, 57, 17], ⟨259, true, (145959/1000000)⟩⟩, ⟨.polynomial 13, [95, 45, 80, 61, 17], ⟨15, true, (6963/62500)⟩⟩, ⟨.polynomial 14, [73, 58, 69, 65, 27], ⟨146, true, (35147/200000)⟩⟩, ⟨.polynomial 15, [76, 47, 69, 63, 25], ⟨139, true, (105261/500000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (105261/500000)⟩, ⟨146, true, (35147/200000)⟩, ⟨15, true, (6963/62500)⟩, ⟨259, true, (145959/1000000)⟩, ⟨589, true, (54959/500000)⟩, ⟨578, true, (1041/10000)⟩, ⟨59, true, (108513/1000000)⟩, ⟨147, true, (8593/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 57, 80, 63, 15], ⟨579, true, (3231/31250)⟩⟩, ⟨.polynomial 17, [14, 57, 80, 77, 25], ⟨38, true, (54839/500000)⟩⟩, ⟨.polynomial 18, [0, 55, 90, 67, 36], ⟨358, true, (101339/1000000)⟩⟩, ⟨.polynomial 19, [1, 48, 87, 59, 34], ⟨138, true, (30959/250000)⟩⟩, ⟨.polynomial 20, [88, 48, 83, 50, 20], ⟨78, true, (138789/1000000)⟩⟩, ⟨.polynomial 21, [88, 9, 84, 53, 21], ⟨59, true, (114671/1000000)⟩⟩, ⟨.polynomial 22, [83, 100, 66, 110, 77, 106, 41], ⟨236, true, (5831/50000)⟩⟩, ⟨.polynomial 23, [53, 106, 65, 9, 3, 96, 40], ⟨137, true, (124991/1000000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (124991/1000000)⟩, ⟨236, true, (5831/50000)⟩, ⟨59, true, (114671/1000000)⟩, ⟨78, true, (138789/1000000)⟩, ⟨138, true, (30959/250000)⟩, ⟨358, true, (101339/1000000)⟩, ⟨38, true, (54839/500000)⟩, ⟨579, true, (3231/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 2, 52, 10, 53, 97, 41], ⟨179, true, (112901/1000000)⟩⟩, ⟨.polynomial 25, [7, 79, 65, 112, 88, 86, 46], ⟨128, true, (18759/62500)⟩⟩, ⟨.polynomial 26, [74, 79, 58, 3, 71, 81, 30], ⟨256, true, (127539/1000000)⟩⟩, ⟨.polynomial 27, [104, 72, 91, 79, 102, 74, 50], ⟨479, true, (49817/500000)⟩⟩, ⟨.polynomial 28, [26, 72, 102, 79, 106, 76, 50], ⟨456, true, (194111/1000000)⟩⟩, ⟨.polynomial 29, [103, 5, 95, 77, 102, 73, 51], ⟨567, true, (67123/500000)⟩⟩, ⟨.polynomial 30, [59, 26, 93, 74, 97, 73, 46], ⟨369, true, (77101/500000)⟩⟩, ⟨.polynomial 31, [13, 62, 71, 101, 94, 75, 52], ⟨168, true, (120801/1000000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (120801/1000000)⟩, ⟨369, true, (77101/500000)⟩, ⟨567, true, (67123/500000)⟩, ⟨456, true, (194111/1000000)⟩, ⟨479, true, (49817/500000)⟩, ⟨256, true, (127539/1000000)⟩, ⟨128, true, (18759/62500)⟩, ⟨179, true, (112901/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [14, 7, 72, 101, 112, 62, 47], ⟨137, true, (137459/1000000)⟩⟩, ⟨.polynomial 33, [121, 63, 91, 101, 110, 7, 35], ⟨27, true, (108207/1000000)⟩⟩, ⟨.polynomial 34, [117, 64, 81, 102, 107, 14, 35], ⟨37, true, (153769/1000000)⟩⟩, ⟨.polynomial 35, [108, 64, 24, 102, 14, 67, 52], ⟨179, true, (114687/1000000)⟩⟩, ⟨.polynomial 36, [122, 110, 9], ⟨25, true, (313539/1000000)⟩⟩, ⟨.polynomial 37, [33, 107, 81], ⟨13, true, (331303/1000000)⟩⟩, ⟨.polynomial 38, [34, 103, 7], ⟨39, true, (78501/200000)⟩⟩, ⟨.polynomial 39, [117, 113, 10], ⟨45, true, (380111/1000000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (380111/1000000)⟩, ⟨39, true, (78501/200000)⟩, ⟨13, true, (331303/1000000)⟩, ⟨25, true, (313539/1000000)⟩, ⟨179, true, (114687/1000000)⟩, ⟨37, true, (153769/1000000)⟩, ⟨27, true, (108207/1000000)⟩, ⟨137, true, (137459/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (380111/1000000)⟩, ⟨39, true, (78501/200000)⟩, ⟨13, true, (331303/1000000)⟩, ⟨25, true, (313539/1000000)⟩, ⟨179, true, (114687/1000000)⟩, ⟨37, true, (153769/1000000)⟩, ⟨27, true, (108207/1000000)⟩, ⟨137, true, (137459/1000000)⟩, ⟨168, true, (120801/1000000)⟩, ⟨567, true, (67123/500000)⟩, ⟨456, true, (194111/1000000)⟩, ⟨479, true, (49817/500000)⟩, ⟨256, true, (127539/1000000)⟩, ⟨236, true, (5831/50000)⟩, ⟨59, true, (114671/1000000)⟩, ⟨78, true, (138789/1000000)⟩, ⟨138, true, (30959/250000)⟩, ⟨358, true, (101339/1000000)⟩, ⟨38, true, (54839/500000)⟩, ⟨579, true, (3231/31250)⟩, ⟨139, true, (105261/500000)⟩, ⟨146, true, (35147/200000)⟩, ⟨259, true, (145959/1000000)⟩, ⟨147, true, (8593/62500)⟩, ⟨68, true, (133269/1000000)⟩, ⟨36, true, (145303/1000000)⟩, ⟨189, false, (130397161061/200000000000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨389, false, (7083294079/12500000000)⟩, ⟨135, false, (436957/500000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨134, false, (172371/200000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨129, false, (108154816041/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨25, false, (41722990463/62500000000)⟩, ⟨24, false, (164538919933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨345, true, (63043/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 34, 36, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 110, 112, 114, 117, 118, 123, 125, 126, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84, 80, 21], ⟨14, true, (72347/200000)⟩⟩, ⟨.polynomial 41, [84, 16, 53], ⟨48, true, (324789/1000000)⟩⟩, ⟨.polynomial 42, [84, 80, 11], ⟨57, true, (160123/500000)⟩⟩, ⟨.polynomial 43, [83, 27, 11], ⟨18, true, (34707/100000)⟩⟩, ⟨.polynomial 44, [17, 73, 64], ⟨123, true, (15131/50000)⟩⟩, ⟨.polynomial 45, [41, 76, 28], ⟨127, false, (631367/1000000)⟩⟩, ⟨.polynomial 46, [67, 65, 25], ⟨359, true, (18087/62500)⟩⟩, ⟨.polynomial 47, [57, 11, 56], ⟨189, true, (300687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨189, true, (300687/1000000)⟩, ⟨359, true, (18087/62500)⟩, ⟨127, false, (631367/1000000)⟩, ⟨123, true, (15131/50000)⟩, ⟨18, true, (34707/100000)⟩, ⟨57, true, (160123/500000)⟩, ⟨48, true, (324789/1000000)⟩, ⟨14, true, (72347/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [84, 54], ⟨279, true, (137919/1000000)⟩⟩, ⟨.polynomial 49, [8, 51], ⟨15, true, (60821/500000)⟩⟩, ⟨.polynomial 50, [5, 4], ⟨237, true, (115851/1000000)⟩⟩, ⟨.polynomial 51, [4, 39], ⟨589, true, (129091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [60, 83, 95, 18, 30, 85, 75], ⟨378, true, (23839/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [61, 84, 96, 19, 12, 85], ⟨147, true, (149179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [62, 85, 97, 20, 28, 36, 69], ⟨579, true, (20709/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 27, 97, 102, 94, 83, 66], ⟨169, true, (118911/1000000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (118911/1000000)⟩, ⟨579, true, (20709/200000)⟩, ⟨147, true, (149179/1000000)⟩, ⟨378, true, (23839/250000)⟩, ⟨589, true, (129091/1000000)⟩, ⟨237, true, (115851/1000000)⟩, ⟨15, true, (60821/500000)⟩, ⟨279, true, (137919/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 83, 93, 103, 101, 90, 9], ⟨356, true, (355477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 84, 94, 104, 22, 6, 76], ⟨367, true, (108033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 85, 95, 105, 15, 88, 3], ⟨567, true, (543/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 80, 16, 24, 64], ⟨37, false, (115167/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 81, 17, 25, 10, 82], ⟨157, true, (4117/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 82, 18, 26, 102, 38], ⟨578, true, (110989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 83, 19, 27, 101, 42, 73], ⟨179, true, (27213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 83, 103, 48, 38, 10, 73], ⟨678, true, (49973/500000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (49973/500000)⟩, ⟨179, true, (27213/200000)⟩, ⟨578, true, (110989/1000000)⟩, ⟨157, true, (4117/20000)⟩, ⟨37, false, (115167/250000)⟩, ⟨567, true, (543/4000)⟩, ⟨367, true, (108033/1000000)⟩, ⟨356, true, (355477/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 84, 104, 49, 100, 83, 1], ⟨679, true, (25909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 85, 105, 50, 100, 83, 17], ⟨689, true, (42971/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 36, 108, 110, 24, 107], ⟨68, true, (139541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 37, 109, 111, 72, 93], ⟨356, false, (19289/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [70, 38, 110, 112, 68, 84], ⟨568, false, (77883/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 7, 44, 26, 108, 80, 21], ⟨179, true, (168953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 38, 3, 110, 118, 25, 103], ⟨236, true, (132659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [69, 5, 108, 4, 31, 87, 86], ⟨456, true, (205711/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (205711/1000000)⟩, ⟨236, true, (132659/1000000)⟩, ⟨179, true, (168953/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨356, false, (19289/31250)⟩, ⟨68, true, (139541/1000000)⟩, ⟨689, true, (42971/125000)⟩, ⟨679, true, (25909/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 81, 108, 47, 32, 88, 87], ⟨457, true, (123491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 44, 24, 104, 106, 96, 91], ⟨378, true, (22739/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 18, 101, 103, 107, 50, 92], ⟨368, true, (13029/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 21, 42, 99, 28, 90, 86], ⟨579, true, (126993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 47, 95, 100, 96, 57, 20], ⟨167, true, (106651/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 18, 19, 98, 100, 93, 90], ⟨478, true, (1891/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [65, 88, 16, 17, 112, 33, 111], ⟨237, true, (142883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 89, 17, 18, 22, 99, 4], ⟨367, true, (132459/1000000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (132459/1000000)⟩, ⟨237, true, (142883/1000000)⟩, ⟨478, true, (1891/15625)⟩, ⟨167, true, (106651/1000000)⟩, ⟨579, true, (126993/1000000)⟩, ⟨368, true, (13029/100000)⟩, ⟨378, true, (22739/200000)⟩, ⟨457, true, (123491/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨367, true, (132459/1000000)⟩, ⟨237, true, (142883/1000000)⟩, ⟨478, true, (1891/15625)⟩, ⟨167, true, (106651/1000000)⟩, ⟨579, true, (126993/1000000)⟩, ⟨368, true, (13029/100000)⟩, ⟨378, true, (22739/200000)⟩, ⟨457, true, (123491/1000000)⟩, ⟨456, true, (205711/1000000)⟩, ⟨236, true, (132659/1000000)⟩, ⟨179, true, (168953/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨356, false, (19289/31250)⟩, ⟨68, true, (139541/1000000)⟩, ⟨679, true, (25909/200000)⟩, ⟨678, true, (49973/500000)⟩, ⟨578, true, (110989/1000000)⟩, ⟨37, false, (115167/250000)⟩, ⟨567, true, (543/4000)⟩, ⟨169, true, (118911/1000000)⟩, ⟨589, true, (129091/1000000)⟩, ⟨18, true, (34707/100000)⟩, ⟨39, true, (78501/200000)⟩, ⟨13, true, (331303/1000000)⟩, ⟨25, true, (313539/1000000)⟩, ⟨168, true, (120801/1000000)⟩, ⟨59, true, (114671/1000000)⟩, ⟨358, true, (101339/1000000)⟩, ⟨38, true, (54839/500000)⟩, ⟨36, true, (145303/1000000)⟩, ⟨189, false, (130397161061/200000000000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨135, false, (436957/500000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨25, false, (41722990463/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 24, 28, 36, 41, 42, 43, 48, 54, 57, 58, 65, 66, 67, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 113, 115, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 15, 16, 18, 76, 29, 28], ⟨37, true, (41951/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [31, 50, 11, 51, 22, 69], ⟨78, true, (148499/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [32, 51, 12, 52, 73, 41], ⟨79, false, (612601/1000000)⟩⟩, ⟨.polynomial 52, [73, 3], ⟨35, true, (732309/1000000)⟩⟩, ⟨.polynomial 53, [74, 19], ⟨58, true, (174949/250000)⟩⟩, ⟨.polynomial 54, [75, 20], ⟨89, true, (174949/250000)⟩⟩, ⟨.polynomial 55, [58, 9], ⟨124, true, (706501/1000000)⟩⟩, ⟨.polynomial 56, [6, 81, 68], ⟨34, true, (79151/200000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (79151/200000)⟩, ⟨124, true, (706501/1000000)⟩, ⟨89, true, (174949/250000)⟩, ⟨58, true, (174949/250000)⟩, ⟨35, true, (732309/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨78, true, (148499/1000000)⟩, ⟨37, true, (41951/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [54, 7, 66], ⟨57, false, (571159/1000000)⟩⟩, ⟨.polynomial 1, [84, 82, 17], ⟨45, true, (391711/1000000)⟩⟩, ⟨.polynomial 57, [84, 8, 12], ⟨48, true, (362523/1000000)⟩⟩, ⟨.polynomial 58, [84, 81, 29], ⟨57, true, (1287/4000)⟩⟩, ⟨.polynomial 59, [84, 82, 15], ⟨17, true, (292651/1000000)⟩⟩, ⟨.polynomial 60, [85, 26, 38], ⟨18, true, (176671/500000)⟩⟩, ⟨.polynomial 61, [84, 83, 28], ⟨79, true, (63109/200000)⟩⟩, ⟨.polynomial 62, [16, 80, 73], ⟨235, true, (328883/1000000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (328883/1000000)⟩, ⟨79, true, (63109/200000)⟩, ⟨18, true, (176671/500000)⟩, ⟨17, true, (292651/1000000)⟩, ⟨57, true, (1287/4000)⟩, ⟨48, true, (362523/1000000)⟩, ⟨45, true, (391711/1000000)⟩, ⟨57, false, (571159/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [25, 80, 73], ⟨123, true, (318659/1000000)⟩⟩, ⟨.polynomial 64, [81, 80, 36], ⟨129, true, (304911/1000000)⟩⟩, ⟨.polynomial 65, [76, 74, 22], ⟨359, true, (312993/1000000)⟩⟩, ⟨.polynomial 66, [25, 75, 68], ⟨389, true, (59939/200000)⟩⟩, ⟨.polynomial 67, [72, 22, 35], ⟨468, true, (31397/100000)⟩⟩, ⟨.polynomial 68, [71, 31, 70], ⟨189, true, (354953/1000000)⟩⟩, ⟨.polynomial 2, [101, 16, 99, 50, 66], ⟨28, true, (114793/1000000)⟩⟩, ⟨.polynomial 3, [15, 96, 19, 98, 66], ⟨36, true, (38627/250000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (38627/250000)⟩, ⟨28, true, (114793/1000000)⟩, ⟨189, true, (354953/1000000)⟩, ⟨468, true, (31397/100000)⟩, ⟨389, true, (59939/200000)⟩, ⟨359, true, (312993/1000000)⟩, ⟨129, true, (304911/1000000)⟩, ⟨123, true, (318659/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [20, 95, 47, 50, 68], ⟨15, true, (127287/1000000)⟩⟩, ⟨.polynomial 5, [100, 20, 14, 98, 68], ⟨68, true, (145503/1000000)⟩⟩, ⟨.polynomial 69, [99, 20, 52, 0, 67], ⟨69, true, (93373/1000000)⟩⟩, ⟨.polynomial 9, [23, 78, 2, 8, 59], ⟨59, true, (61759/500000)⟩⟩, ⟨.polynomial 10, [16, 55, 23, 86, 74], ⟨578, true, (5589/50000)⟩⟩, ⟨.polynomial 14, [22, 86, 93, 91, 67], ⟨146, true, (177539/1000000)⟩⟩, ⟨.polynomial 16, [18, 86, 15, 88, 47], ⟨579, true, (128657/1000000)⟩⟩, ⟨.polynomial 17, [8, 11, 25, 98, 65], ⟨38, true, (115059/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (115059/1000000)⟩, ⟨579, true, (128657/1000000)⟩, ⟨146, true, (177539/1000000)⟩, ⟨578, true, (5589/50000)⟩, ⟨59, true, (61759/500000)⟩, ⟨69, true, (93373/1000000)⟩, ⟨68, true, (145503/1000000)⟩, ⟨15, true, (127287/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [0, 86, 27, 92, 74], ⟨358, true, (102749/1000000)⟩⟩, ⟨.polynomial 19, [1, 11, 19, 13, 72], ⟨138, true, (83783/500000)⟩⟩, ⟨.polynomial 23, [84, 30, 40, 9, 0, 22, 75], ⟨137, true, (38967/250000)⟩⟩, ⟨.polynomial 70, [31, 98, 16, 113, 7, 44, 79], ⟨256, true, (13629/100000)⟩⟩, ⟨.polynomial 71, [106, 3, 51, 32, 10, 94, 48], ⟨78, true, (7799/50000)⟩⟩, ⟨.polynomial 28, [27, 94, 110, 99, 112, 96, 82], ⟨456, true, (41613/200000)⟩⟩, ⟨.polynomial 29, [111, 3, 108, 97, 26, 95, 83], ⟨567, true, (14487/100000)⟩⟩, ⟨.polynomial 30, [17, 15, 33, 96, 110, 44, 79], ⟨369, true, (179029/1000000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (179029/1000000)⟩, ⟨567, true, (14487/100000)⟩, ⟨456, true, (41613/200000)⟩, ⟨78, true, (7799/50000)⟩, ⟨256, true, (13629/100000)⟩, ⟨137, true, (38967/250000)⟩, ⟨138, true, (83783/500000)⟩, ⟨358, true, (102749/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨369, true, (179029/1000000)⟩, ⟨567, true, (14487/100000)⟩, ⟨456, true, (41613/200000)⟩, ⟨78, true, (7799/50000)⟩, ⟨256, true, (13629/100000)⟩, ⟨358, true, (102749/1000000)⟩, ⟨38, true, (115059/1000000)⟩, ⟨579, true, (128657/1000000)⟩, ⟨146, true, (177539/1000000)⟩, ⟨578, true, (5589/50000)⟩, ⟨59, true, (61759/500000)⟩, ⟨69, true, (93373/1000000)⟩, ⟨36, true, (38627/250000)⟩, ⟨189, true, (354953/1000000)⟩, ⟨468, true, (31397/100000)⟩, ⟨389, true, (59939/200000)⟩, ⟨129, true, (304911/1000000)⟩, ⟨123, true, (318659/1000000)⟩, ⟨235, true, (328883/1000000)⟩, ⟨79, true, (63109/200000)⟩, ⟨17, true, (292651/1000000)⟩, ⟨48, true, (362523/1000000)⟩, ⟨45, true, (391711/1000000)⟩, ⟨57, false, (571159/1000000)⟩, ⟨89, true, (174949/250000)⟩, ⟨58, true, (174949/250000)⟩, ⟨35, true, (732309/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨37, true, (41951/200000)⟩, ⟨367, true, (132459/1000000)⟩, ⟨237, true, (142883/1000000)⟩, ⟨478, true, (1891/15625)⟩, ⟨378, true, (22739/200000)⟩, ⟨457, true, (123491/1000000)⟩, ⟨179, true, (168953/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨356, false, (19289/31250)⟩, ⟨679, true, (25909/200000)⟩, ⟨678, true, (49973/500000)⟩, ⟨589, true, (129091/1000000)⟩, ⟨39, true, (78501/200000)⟩, ⟨25, true, (313539/1000000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨135, false, (436957/500000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨25, false, (41722990463/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 31, 34, 35, 36, 37, 39, 40, 41, 42, 46, 47, 50, 51, 52, 54, 55, 60, 62, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [22, 32, 65, 28, 21, 69, 52], ⟨347, true, (22327/200000)⟩⟩, ⟨.polynomial 73, [40, 83, 25, 34, 11, 32, 53], ⟨479, true, (129467/1000000)⟩⟩, ⟨.polynomial 32, [8, 36, 17, 22, 42, 63, 52], ⟨137, true, (164041/1000000)⟩⟩, ⟨.polynomial 74, [88, 10, 21, 22, 44, 70, 60], ⟨279, true, (165807/1000000)⟩⟩, ⟨.polynomial 36, [88, 85, 8], ⟨25, true, (32229/100000)⟩⟩, ⟨.polynomial 75, [33, 87, 4], ⟨34, true, (41439/100000)⟩⟩, ⟨.polynomial 39, [89, 87, 8], ⟨45, true, (78813/200000)⟩⟩, ⟨.polynomial 41, [89, 10, 38], ⟨48, true, (92501/250000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (92501/250000)⟩, ⟨45, true, (78813/200000)⟩, ⟨34, true, (41439/100000)⟩, ⟨25, true, (32229/100000)⟩, ⟨279, true, (165807/1000000)⟩, ⟨137, true, (164041/1000000)⟩, ⟨479, true, (129467/1000000)⟩, ⟨347, true, (22327/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [89, 86, 9], ⟨57, true, (33087/100000)⟩⟩, ⟨.polynomial 76, [87, 20, 46], ⟨79, true, (157959/500000)⟩⟩, ⟨.polynomial 46, [79, 77, 17], ⟨359, true, (314657/1000000)⟩⟩, ⟨.polynomial 77, [12, 20, 49], ⟨568, true, (89149/250000)⟩⟩, ⟨.polynomial 78, [32, 35], ⟨15, true, (64629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [72, 17, 94, 97, 92, 29, 75], ⟨169, true, (122521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 87, 25, 98, 40, 32, 3], ⟨356, true, (39231/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [72, 84, 6, 43, 72], ⟨37, false, (112511/250000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (112511/250000)⟩, ⟨356, true, (39231/100000)⟩, ⟨169, true, (122521/1000000)⟩, ⟨15, true, (64629/500000)⟩, ⟨568, true, (89149/250000)⟩, ⟨359, true, (314657/1000000)⟩, ⟨79, true, (157959/500000)⟩, ⟨57, true, (33087/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 85, 7, 44, 3, 86], ⟨157, true, (10653/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [74, 86, 8, 45, 42, 22], ⟨578, true, (28343/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [75, 87, 9, 46, 28, 7], ⟨579, true, (5291/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 87, 99, 31, 22, 51, 80], ⟨678, true, (105073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 88, 100, 32, 10, 87, 54], ⟨679, true, (143371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 89, 101, 33, 45, 36, 34], ⟨689, true, (37067/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [76, 24, 103, 105, 16, 48], ⟨36, true, (157061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [77, 25, 104, 106, 15, 48], ⟨68, true, (4579/31250)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (4579/31250)⟩, ⟨36, true, (157061/1000000)⟩, ⟨689, true, (37067/100000)⟩, ⟨679, true, (143371/1000000)⟩, ⟨678, true, (105073/1000000)⟩, ⟨579, true, (5291/40000)⟩, ⟨578, true, (28343/250000)⟩, ⟨157, true, (10653/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [47, 25, 102, 105, 109, 42, 54], ⟨236, true, (13953/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [77, 13, 1, 106, 35, 49], ⟨69, true, (23747/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 8, 29, 17, 105, 88, 39], ⟨179, true, (23997/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [54, 6, 1, 105, 33, 59, 42], ⟨368, true, (142251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 6, 2, 4, 21, 93, 92], ⟨456, true, (110219/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 27, 25, 105, 106, 100, 44], ⟨378, true, (115997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 28, 97, 29, 98, 38, 16], ⟨167, true, (4323/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [67, 32, 60, 100, 102, 96, 45], ⟨478, true, (126293/1000000)⟩⟩]
def state18 : List Endpoint := [⟨478, true, (126293/1000000)⟩, ⟨167, true, (4323/40000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨456, true, (110219/500000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨179, true, (23997/125000)⟩, ⟨69, true, (23747/250000)⟩, ⟨236, true, (13953/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨478, true, (126293/1000000)⟩, ⟨167, true, (4323/40000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨456, true, (110219/500000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨179, true, (23997/125000)⟩, ⟨69, true, (23747/250000)⟩, ⟨236, true, (13953/100000)⟩, ⟨36, true, (157061/1000000)⟩, ⟨679, true, (143371/1000000)⟩, ⟨678, true, (105073/1000000)⟩, ⟨579, true, (5291/40000)⟩, ⟨578, true, (28343/250000)⟩, ⟨157, true, (10653/50000)⟩, ⟨37, false, (112511/250000)⟩, ⟨356, true, (39231/100000)⟩, ⟨169, true, (122521/1000000)⟩, ⟨57, true, (33087/100000)⟩, ⟨25, true, (32229/100000)⟩, ⟨137, true, (164041/1000000)⟩, ⟨369, true, (179029/1000000)⟩, ⟨567, true, (14487/100000)⟩, ⟨78, true, (7799/50000)⟩, ⟨358, true, (102749/1000000)⟩, ⟨38, true, (115059/1000000)⟩, ⟨59, true, (61759/500000)⟩, ⟨123, true, (318659/1000000)⟩, ⟨235, true, (328883/1000000)⟩, ⟨35, true, (732309/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨356, false, (19289/31250)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨135, false, (436957/500000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 23, 27, 29, 32, 33, 35, 37, 38, 42, 49, 50, 58, 59, 67, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [32, 50, 12, 13, 27, 26, 66], ⟨237, true, (151439/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 51, 13, 14, 16, 58, 5], ⟨367, true, (17517/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 12, 14, 23, 30, 10, 26], ⟨37, true, (113397/500000)⟩⟩, ⟨.polynomial 52, [70, 1], ⟨35, true, (369993/500000)⟩⟩, ⟨.polynomial 53, [71, 14], ⟨58, true, (704923/1000000)⟩⟩, ⟨.polynomial 54, [72, 15], ⟨89, true, (704923/1000000)⟩⟩, ⟨.polynomial 55, [58, 7], ⟨124, true, (28317/40000)⟩⟩, ⟨.polynomial 0, [54, 4, 65], ⟨57, false, (13853/25000)⟩⟩]
def state19 : List Endpoint := [⟨57, false, (13853/25000)⟩, ⟨124, true, (28317/40000)⟩, ⟨89, true, (704923/1000000)⟩, ⟨58, true, (704923/1000000)⟩, ⟨35, true, (369993/500000)⟩, ⟨37, true, (113397/500000)⟩, ⟨367, true, (17517/125000)⟩, ⟨237, true, (151439/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [16, 77, 65], ⟨13, true, (343061/1000000)⟩⟩, ⟨.polynomial 80, [17, 15, 29], ⟨39, true, (215539/500000)⟩⟩, ⟨.polynomial 1, [82, 80, 13], ⟨45, true, (203219/500000)⟩⟩, ⟨.polynomial 57, [82, 33, 11], ⟨48, true, (375273/1000000)⟩⟩, ⟨.polynomial 59, [81, 79, 13], ⟨17, true, (11763/40000)⟩⟩, ⟨.polynomial 61, [80, 19, 22], ⟨79, true, (331359/1000000)⟩⟩, ⟨.polynomial 62, [13, 78, 72], ⟨235, true, (337439/1000000)⟩⟩, ⟨.polynomial 63, [22, 78, 72], ⟨123, true, (32553/100000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (32553/100000)⟩, ⟨235, true, (337439/1000000)⟩, ⟨79, true, (331359/1000000)⟩, ⟨17, true, (11763/40000)⟩, ⟨48, true, (375273/1000000)⟩, ⟨45, true, (203219/500000)⟩, ⟨39, true, (215539/500000)⟩, ⟨13, true, (343061/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [74, 72, 27], ⟨359, true, (12731/40000)⟩⟩, ⟨.polynomial 66, [19, 73, 66], ⟨389, true, (301997/1000000)⟩⟩, ⟨.polynomial 67, [70, 18, 28], ⟨468, true, (162183/500000)⟩⟩, ⟨.polynomial 68, [69, 24, 68], ⟨189, true, (47247/125000)⟩⟩, ⟨.polynomial 81, [94, 15, 38, 44, 67], ⟨28, true, (14681/125000)⟩⟩, ⟨.polynomial 4, [17, 89, 12, 46, 66], ⟨15, true, (133403/1000000)⟩⟩, ⟨.polynomial 82, [18, 89, 19, 92, 14], ⟨36, true, (81129/500000)⟩⟩, ⟨.polynomial 5, [95, 18, 11, 93, 67], ⟨68, true, (9247/62500)⟩⟩]
def state21 : List Endpoint := [⟨68, true, (9247/62500)⟩, ⟨36, true, (81129/500000)⟩, ⟨15, true, (133403/1000000)⟩, ⟨28, true, (14681/125000)⟩, ⟨189, true, (47247/125000)⟩, ⟨468, true, (162183/500000)⟩, ⟨389, true, (301997/1000000)⟩, ⟨359, true, (12731/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [94, 18, 49, 0, 66], ⟨69, true, (95733/1000000)⟩⟩, ⟨.polynomial 83, [21, 79, 14, 48, 67], ⟨345, true, (63139/500000)⟩⟩, ⟨.polynomial 9, [22, 77, 4, 9, 59], ⟨59, true, (31833/250000)⟩⟩, ⟨.polynomial 14, [20, 84, 90, 88, 66], ⟨146, true, (11109/62500)⟩⟩, ⟨.polynomial 84, [45, 30, 50, 86, 42], ⟨578, true, (117513/1000000)⟩⟩, ⟨.polynomial 16, [46, 85, 15, 87, 43], ⟨579, true, (136847/1000000)⟩⟩, ⟨.polynomial 17, [9, 12, 24, 96, 65], ⟨38, true, (29211/250000)⟩⟩, ⟨.polynomial 18, [0, 85, 26, 91, 74], ⟨358, true, (5181/50000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (5181/50000)⟩, ⟨38, true, (29211/250000)⟩, ⟨579, true, (136847/1000000)⟩, ⟨578, true, (117513/1000000)⟩, ⟨146, true, (11109/62500)⟩, ⟨59, true, (31833/250000)⟩, ⟨345, true, (63139/500000)⟩, ⟨69, true, (95733/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [28, 94, 15, 105, 5, 39, 77], ⟨256, true, (2178/15625)⟩⟩, ⟨.polynomial 71, [100, 1, 43, 29, 9, 91, 64], ⟨78, true, (16387/100000)⟩⟩, ⟨.polynomial 29, [104, 53, 101, 93, 51, 91, 80], ⟨567, true, (29473/200000)⟩⟩, ⟨.polynomial 30, [15, 12, 29, 92, 103, 39, 76], ⟨369, true, (189979/1000000)⟩⟩, ⟨.polynomial 72, [25, 38, 90, 33, 24, 94, 78], ⟨347, true, (117779/1000000)⟩⟩, ⟨.polynomial 31, [6, 53, 19, 106, 31, 94, 82], ⟨168, true, (32381/250000)⟩⟩, ⟨.polynomial 32, [7, 43, 20, 25, 28, 88, 78], ⟨137, true, (34563/200000)⟩⟩, ⟨.polynomial 74, [113, 9, 24, 25, 57, 95, 86], ⟨279, true, (35361/200000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (35361/200000)⟩, ⟨137, true, (34563/200000)⟩, ⟨168, true, (32381/250000)⟩, ⟨347, true, (117779/1000000)⟩, ⟨369, true, (189979/1000000)⟩, ⟨567, true, (29473/200000)⟩, ⟨78, true, (16387/100000)⟩, ⟨256, true, (2178/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨279, true, (35361/200000)⟩, ⟨137, true, (34563/200000)⟩, ⟨168, true, (32381/250000)⟩, ⟨347, true, (117779/1000000)⟩, ⟨369, true, (189979/1000000)⟩, ⟨567, true, (29473/200000)⟩, ⟨78, true, (16387/100000)⟩, ⟨256, true, (2178/15625)⟩, ⟨358, true, (5181/50000)⟩, ⟨38, true, (29211/250000)⟩, ⟨579, true, (136847/1000000)⟩, ⟨578, true, (117513/1000000)⟩, ⟨146, true, (11109/62500)⟩, ⟨59, true, (31833/250000)⟩, ⟨345, true, (63139/500000)⟩, ⟨69, true, (95733/1000000)⟩, ⟨36, true, (81129/500000)⟩, ⟨189, true, (47247/125000)⟩, ⟨468, true, (162183/500000)⟩, ⟨389, true, (301997/1000000)⟩, ⟨123, true, (32553/100000)⟩, ⟨235, true, (337439/1000000)⟩, ⟨79, true, (331359/1000000)⟩, ⟨17, true, (11763/40000)⟩, ⟨48, true, (375273/1000000)⟩, ⟨45, true, (203219/500000)⟩, ⟨57, false, (13853/25000)⟩, ⟨89, true, (704923/1000000)⟩, ⟨58, true, (704923/1000000)⟩, ⟨35, true, (369993/500000)⟩, ⟨37, true, (113397/500000)⟩, ⟨367, true, (17517/125000)⟩, ⟨237, true, (151439/1000000)⟩, ⟨478, true, (126293/1000000)⟩, ⟨378, true, (115997/1000000)⟩, ⟨456, true, (110219/500000)⟩, ⟨179, true, (23997/125000)⟩, ⟨679, true, (143371/1000000)⟩, ⟨678, true, (105073/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 49, 50, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 85, [25, 57, 62, 22, 24, 10, 50], ⟨479, true, (137001/1000000)⟩⟩, ⟨.polynomial 36, [82, 79, 8], ⟨25, true, (20337/62500)⟩⟩, ⟨.polynomial 37, [18, 79, 67], ⟨13, true, (174129/500000)⟩⟩, ⟨.polynomial 41, [82, 9, 36], ⟨48, true, (383163/1000000)⟩⟩, ⟨.polynomial 42, [82, 79, 9], ⟨57, true, (66673/200000)⟩⟩, ⟨.polynomial 76, [80, 20, 42], ⟨79, true, (41513/125000)⟩⟩, ⟨.polynomial 46, [72, 70, 16], ⟨359, true, (322847/1000000)⟩⟩, ⟨.polynomial 77, [12, 18, 45], ⟨568, true, (369951/1000000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (369951/1000000)⟩, ⟨359, true, (322847/1000000)⟩, ⟨79, true, (41513/125000)⟩, ⟨57, true, (66673/200000)⟩, ⟨48, true, (383163/1000000)⟩, ⟨13, true, (174129/500000)⟩, ⟨25, true, (20337/62500)⟩, ⟨479, true, (137001/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [31, 34], ⟨15, true, (26957/200000)⟩⟩, ⟨.polynomial 86, [23], ⟨135, false, (436861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 80, 25, 91, 39, 31, 3], ⟨356, true, (400541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [66, 77, 6, 41, 66], ⟨37, false, (447549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 78, 7, 42, 3, 79], ⟨157, true, (215151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 78, 90, 29, 19, 47, 71], ⟨678, true, (106543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 79, 91, 30, 8, 78, 50], ⟨679, true, (4763/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 80, 92, 31, 42, 34, 32], ⟨689, true, (379261/1000000)⟩⟩]
def state25 : List Endpoint := [⟨689, true, (379261/1000000)⟩, ⟨679, true, (4763/31250)⟩, ⟨678, true, (106543/1000000)⟩, ⟨157, true, (215151/1000000)⟩, ⟨37, false, (447549/1000000)⟩, ⟨356, true, (400541/1000000)⟩, ⟨135, false, (436861/500000)⟩, ⟨15, true, (26957/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 51, 94, 96, 12, 44], ⟨68, true, (18629/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 52, 95, 97, 72, 31], ⟨356, false, (308611/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [44, 23, 93, 96, 100, 39, 50], ⟨236, true, (143833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [69, 11, 2, 97, 32, 46], ⟨69, true, (19307/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [70, 12, 3, 98, 96, 79, 37], ⟨169, true, (24653/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 32, 27, 16, 97, 80, 38], ⟨179, true, (201487/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [61, 7, 2, 97, 31, 56, 41], ⟨368, true, (36111/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [71, 7, 3, 6, 48, 85, 84], ⟨456, true, (183/800)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (183/800)⟩, ⟨368, true, (36111/250000)⟩, ⟨179, true, (201487/1000000)⟩, ⟨169, true, (24653/200000)⟩, ⟨69, true, (19307/200000)⟩, ⟨236, true, (143833/1000000)⟩, ⟨356, false, (308611/500000)⟩, ⟨68, true, (18629/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 23, 24, 97, 98, 92, 43], ⟨378, true, (116253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 24, 89, 28, 90, 37, 4], ⟨167, true, (6779/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 31, 57, 92, 94, 88, 44], ⟨478, true, (127861/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [68, 85, 38, 14, 48, 47, 101], ⟨237, true, (483/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 86, 39, 15, 17, 93, 5], ⟨367, true, (17723/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [69, 15, 40, 34, 58, 45, 38], ⟨37, true, (46393/200000)⟩⟩, ⟨.polynomial 52, [105, 1], ⟨35, true, (370817/500000)⟩⟩, ⟨.polynomial 53, [106, 17], ⟨58, true, (706393/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (706393/1000000)⟩, ⟨35, true, (370817/500000)⟩, ⟨37, true, (46393/200000)⟩, ⟨367, true, (17723/125000)⟩, ⟨237, true, (483/3125)⟩, ⟨478, true, (127861/1000000)⟩, ⟨167, true, (6779/62500)⟩, ⟨378, true, (116253/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨58, true, (706393/1000000)⟩, ⟨35, true, (370817/500000)⟩, ⟨37, true, (46393/200000)⟩, ⟨367, true, (17723/125000)⟩, ⟨237, true, (483/3125)⟩, ⟨478, true, (127861/1000000)⟩, ⟨167, true, (6779/62500)⟩, ⟨378, true, (116253/1000000)⟩, ⟨456, true, (183/800)⟩, ⟨368, true, (36111/250000)⟩, ⟨179, true, (201487/1000000)⟩, ⟨169, true, (24653/200000)⟩, ⟨69, true, (19307/200000)⟩, ⟨236, true, (143833/1000000)⟩, ⟨356, false, (308611/500000)⟩, ⟨68, true, (18629/125000)⟩, ⟨679, true, (4763/31250)⟩, ⟨678, true, (106543/1000000)⟩, ⟨37, false, (447549/1000000)⟩, ⟨135, false, (436861/500000)⟩, ⟨359, true, (322847/1000000)⟩, ⟨57, true, (66673/200000)⟩, ⟨13, true, (174129/500000)⟩, ⟨25, true, (20337/62500)⟩, ⟨137, true, (34563/200000)⟩, ⟨168, true, (32381/250000)⟩, ⟨369, true, (189979/1000000)⟩, ⟨78, true, (16387/100000)⟩, ⟨358, true, (5181/50000)⟩, ⟨38, true, (29211/250000)⟩, ⟨59, true, (31833/250000)⟩, ⟨36, true, (81129/500000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨18, false, (368769/500000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 25, 27, 29, 30, 33, 34, 36, 38, 40, 41, 45, 48, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [68, 17], ⟨89, true, (706393/1000000)⟩⟩, ⟨.polynomial 55, [54, 7], ⟨124, true, (354157/500000)⟩⟩, ⟨.polynomial 0, [50, 4, 61], ⟨57, false, (548949/1000000)⟩⟩, ⟨.polynomial 80, [34, 15, 29], ⟨39, true, (112193/250000)⟩⟩, ⟨.polynomial 1, [77, 75, 12], ⟨45, true, (1659/4000)⟩⟩, ⟨.polynomial 57, [77, 32, 10], ⟨48, true, (384731/1000000)⟩⟩, ⟨.polynomial 59, [76, 74, 12], ⟨17, true, (4601/15625)⟩⟩, ⟨.polynomial 60, [77, 22, 32], ⟨18, true, (92889/250000)⟩⟩]
def state28 : List Endpoint := [⟨18, true, (92889/250000)⟩, ⟨17, true, (4601/15625)⟩, ⟨48, true, (384731/1000000)⟩, ⟨45, true, (1659/4000)⟩, ⟨39, true, (112193/250000)⟩, ⟨57, false, (548949/1000000)⟩, ⟨124, true, (354157/500000)⟩, ⟨89, true, (706393/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [76, 20, 24], ⟨79, true, (341951/1000000)⟩⟩, ⟨.polynomial 62, [13, 74, 68], ⟨235, true, (4257/12500)⟩⟩, ⟨.polynomial 63, [23, 74, 68], ⟨123, true, (329833/1000000)⟩⟩, ⟨.polynomial 66, [18, 68, 61], ⟨389, true, (302253/1000000)⟩⟩, ⟨.polynomial 67, [65, 17, 29], ⟨468, true, (81851/250000)⟩⟩, ⟨.polynomial 68, [64, 23, 63], ⟨189, true, (387487/1000000)⟩⟩, ⟨.polynomial 81, [89, 14, 37, 43, 62], ⟨28, true, (59339/500000)⟩⟩, ⟨.polynomial 4, [16, 84, 37, 45, 61], ⟨15, true, (135951/1000000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (135951/1000000)⟩, ⟨28, true, (59339/500000)⟩, ⟨189, true, (387487/1000000)⟩, ⟨468, true, (81851/250000)⟩, ⟨389, true, (302253/1000000)⟩, ⟨123, true, (329833/1000000)⟩, ⟨235, true, (4257/12500)⟩, ⟨79, true, (341951/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [17, 84, 18, 87, 13], ⟨36, true, (164941/1000000)⟩⟩, ⟨.polynomial 5, [90, 17, 11, 88, 62], ⟨68, true, (149449/1000000)⟩⟩, ⟨.polynomial 69, [89, 17, 48, 0, 61], ⟨69, true, (6047/62500)⟩⟩, ⟨.polynomial 83, [20, 74, 14, 47, 62], ⟨345, true, (127841/1000000)⟩⟩, ⟨.polynomial 9, [21, 72, 4, 40, 39], ⟨59, true, (5167/40000)⟩⟩, ⟨.polynomial 14, [19, 79, 85, 83, 61], ⟨146, true, (177801/1000000)⟩⟩, ⟨.polynomial 84, [43, 29, 49, 81, 40], ⟨578, true, (24129/200000)⟩⟩, ⟨.polynomial 16, [44, 80, 14, 82, 41], ⟨579, true, (140329/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (140329/1000000)⟩, ⟨578, true, (24129/200000)⟩, ⟨146, true, (177801/1000000)⟩, ⟨59, true, (5167/40000)⟩, ⟨345, true, (127841/1000000)⟩, ⟨69, true, (6047/62500)⟩, ⟨68, true, (149449/1000000)⟩, ⟨36, true, (164941/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [9, 12, 23, 91, 60], ⟨38, true, (58733/500000)⟩⟩, ⟨.polynomial 18, [0, 80, 25, 86, 69], ⟨358, true, (25971/250000)⟩⟩, ⟨.polynomial 70, [27, 89, 46, 100, 5, 39, 72], ⟨256, true, (70531/500000)⟩⟩, ⟨.polynomial 71, [95, 1, 44, 28, 9, 86, 41], ⟨78, true, (166189/1000000)⟩⟩, ⟨.polynomial 29, [99, 52, 96, 88, 49, 86, 75], ⟨567, true, (148991/1000000)⟩⟩, ⟨.polynomial 30, [15, 12, 28, 87, 98, 38, 71], ⟨369, true, (193943/1000000)⟩⟩, ⟨.polynomial 72, [25, 37, 85, 32, 24, 89, 73], ⟨347, true, (24111/200000)⟩⟩, ⟨.polynomial 87, [23, 7, 17, 52, 100, 8, 72], ⟨157, true, (54967/250000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (54967/250000)⟩, ⟨347, true, (24111/200000)⟩, ⟨369, true, (193943/1000000)⟩, ⟨567, true, (148991/1000000)⟩, ⟨78, true, (166189/1000000)⟩, ⟨256, true, (70531/500000)⟩, ⟨358, true, (25971/250000)⟩, ⟨38, true, (58733/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [7, 43, 20, 102, 31, 90, 78], ⟨168, true, (16239/125000)⟩⟩, ⟨.polynomial 32, [8, 43, 21, 26, 29, 84, 74], ⟨137, true, (88163/500000)⟩⟩, ⟨.polynomial 74, [109, 10, 24, 25, 57, 91, 82], ⟨279, true, (182817/1000000)⟩⟩, ⟨.polynomial 85, [30, 85, 90, 26, 29, 11, 78], ⟨479, true, (142017/1000000)⟩⟩, ⟨.polynomial 36, [110, 107, 9], ⟨25, true, (163531/500000)⟩⟩, ⟨.polynomial 88, [85, 20, 108], ⟨356, false, (615973/1000000)⟩⟩, ⟨.polynomial 37, [21, 108, 96], ⟨13, true, (350941/1000000)⟩⟩, ⟨.polynomial 41, [111, 11, 44], ⟨48, true, (7741/20000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (7741/20000)⟩, ⟨13, true, (350941/1000000)⟩, ⟨356, false, (615973/1000000)⟩, ⟨25, true, (163531/500000)⟩, ⟨479, true, (142017/1000000)⟩, ⟨279, true, (182817/1000000)⟩, ⟨137, true, (88163/500000)⟩, ⟨168, true, (16239/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨48, true, (7741/20000)⟩, ⟨13, true, (350941/1000000)⟩, ⟨356, false, (615973/1000000)⟩, ⟨25, true, (163531/500000)⟩, ⟨479, true, (142017/1000000)⟩, ⟨279, true, (182817/1000000)⟩, ⟨137, true, (88163/500000)⟩, ⟨168, true, (16239/125000)⟩, ⟨157, true, (54967/250000)⟩, ⟨347, true, (24111/200000)⟩, ⟨369, true, (193943/1000000)⟩, ⟨567, true, (148991/1000000)⟩, ⟨78, true, (166189/1000000)⟩, ⟨358, true, (25971/250000)⟩, ⟨38, true, (58733/500000)⟩, ⟨579, true, (140329/1000000)⟩, ⟨578, true, (24129/200000)⟩, ⟨146, true, (177801/1000000)⟩, ⟨59, true, (5167/40000)⟩, ⟨345, true, (127841/1000000)⟩, ⟨69, true, (6047/62500)⟩, ⟨36, true, (164941/1000000)⟩, ⟨189, true, (387487/1000000)⟩, ⟨468, true, (81851/250000)⟩, ⟨389, true, (302253/1000000)⟩, ⟨123, true, (329833/1000000)⟩, ⟨235, true, (4257/12500)⟩, ⟨45, true, (1659/4000)⟩, ⟨57, false, (548949/1000000)⟩, ⟨89, true, (706393/1000000)⟩, ⟨58, true, (706393/1000000)⟩, ⟨35, true, (370817/500000)⟩, ⟨37, true, (46393/200000)⟩, ⟨367, true, (17723/125000)⟩, ⟨237, true, (483/3125)⟩, ⟨378, true, (116253/1000000)⟩, ⟨456, true, (183/800)⟩, ⟨179, true, (201487/1000000)⟩, ⟨679, true, (4763/31250)⟩, ⟨678, true, (106543/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 35, 37, 39, 40, 41, 42, 43, 44, 47, 48, 50, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [78, 75, 11], ⟨57, true, (334991/1000000)⟩⟩, ⟨.polynomial 76, [76, 21, 39], ⟨79, true, (42771/125000)⟩⟩, ⟨.polynomial 89, [75, 7, 6], ⟨249, true, (208917/500000)⟩⟩, ⟨.polynomial 46, [69, 67, 18], ⟨359, true, (326329/1000000)⟩⟩, ⟨.polynomial 77, [15, 20, 43], ⟨568, true, (376179/1000000)⟩⟩, ⟨.polynomial 86, [24], ⟨135, false, (872159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 76, 26, 87, 37, 32, 2], ⟨356, true, (201827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [62, 73, 6, 39, 62], ⟨37, false, (445923/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, false, (445923/1000000)⟩, ⟨356, true, (201827/500000)⟩, ⟨135, false, (872159/1000000)⟩, ⟨568, true, (376179/1000000)⟩, ⟨359, true, (326329/1000000)⟩, ⟨249, true, (208917/500000)⟩, ⟨79, true, (42771/125000)⟩, ⟨57, true, (334991/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 85, 29, 20, 43, 66], ⟨678, true, (21383/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 74, 86, 30, 7, 73, 46], ⟨679, true, (78357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 75, 87, 31, 39, 34, 32], ⟨689, true, (382377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 47, 89, 91, 11, 41], ⟨68, true, (74883/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [40, 23, 87, 90, 94, 38, 46], ⟨236, true, (145369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [63, 8, 1, 91, 31, 42], ⟨69, true, (97113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 9, 2, 92, 90, 73, 36], ⟨169, true, (4971/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 31, 27, 14, 91, 74, 37], ⟨179, true, (41131/200000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (41131/200000)⟩, ⟨169, true, (4971/40000)⟩, ⟨69, true, (97113/1000000)⟩, ⟨236, true, (145369/1000000)⟩, ⟨68, true, (74883/500000)⟩, ⟨689, true, (382377/1000000)⟩, ⟨679, true, (78357/500000)⟩, ⟨678, true, (21383/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [56, 6, 2, 91, 30, 51, 40], ⟨368, true, (181/1250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 6, 3, 5, 44, 79, 78], ⟨456, true, (46699/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 22, 23, 91, 92, 86, 42], ⟨378, true, (58141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 23, 83, 28, 84, 36, 4], ⟨167, true, (108749/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [22, 31, 53, 86, 88, 82, 43], ⟨478, true, (12839/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [63, 79, 37, 29, 47, 46, 95], ⟨237, true, (156451/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 80, 38, 30, 15, 87, 5], ⟨367, true, (28507/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 14, 39, 34, 54, 44, 37], ⟨37, true, (233763/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (233763/1000000)⟩, ⟨367, true, (28507/200000)⟩, ⟨237, true, (156451/1000000)⟩, ⟨478, true, (12839/100000)⟩, ⟨167, true, (108749/1000000)⟩, ⟨378, true, (58141/500000)⟩, ⟨456, true, (46699/200000)⟩, ⟨368, true, (181/1250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (233763/1000000)⟩, ⟨367, true, (28507/200000)⟩, ⟨237, true, (156451/1000000)⟩, ⟨478, true, (12839/100000)⟩, ⟨167, true, (108749/1000000)⟩, ⟨378, true, (58141/500000)⟩, ⟨456, true, (46699/200000)⟩, ⟨179, true, (41131/200000)⟩, ⟨169, true, (4971/40000)⟩, ⟨69, true, (97113/1000000)⟩, ⟨236, true, (145369/1000000)⟩, ⟨68, true, (74883/500000)⟩, ⟨679, true, (78357/500000)⟩, ⟨678, true, (21383/200000)⟩, ⟨37, false, (445923/1000000)⟩, ⟨135, false, (872159/1000000)⟩, ⟨359, true, (326329/1000000)⟩, ⟨249, true, (208917/500000)⟩, ⟨57, true, (334991/1000000)⟩, ⟨13, true, (350941/1000000)⟩, ⟨356, false, (615973/1000000)⟩, ⟨25, true, (163531/500000)⟩, ⟨137, true, (88163/500000)⟩, ⟨168, true, (16239/125000)⟩, ⟨347, true, (24111/200000)⟩, ⟨369, true, (193943/1000000)⟩, ⟨78, true, (166189/1000000)⟩, ⟨358, true, (25971/250000)⟩, ⟨38, true, (58733/500000)⟩, ⟨59, true, (5167/40000)⟩, ⟨36, true, (164941/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 23, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [66, 1], ⟨35, true, (148477/200000)⟩⟩, ⟨.polynomial 53, [67, 14], ⟨58, true, (141353/200000)⟩⟩, ⟨.polynomial 54, [68, 15], ⟨89, true, (141353/200000)⟩⟩, ⟨.polynomial 55, [54, 7], ⟨124, true, (708599/1000000)⟩⟩, ⟨.polynomial 0, [50, 4, 61], ⟨57, false, (547151/1000000)⟩⟩, ⟨.polynomial 80, [35, 14, 30], ⟨39, true, (455997/1000000)⟩⟩, ⟨.polynomial 1, [77, 75, 12], ⟨45, true, (83899/200000)⟩⟩, ⟨.polynomial 57, [77, 33, 10], ⟨48, true, (387579/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (387579/1000000)⟩, ⟨45, true, (83899/200000)⟩, ⟨39, true, (455997/1000000)⟩, ⟨57, false, (547151/1000000)⟩, ⟨124, true, (708599/1000000)⟩, ⟨89, true, (141353/200000)⟩, ⟨58, true, (141353/200000)⟩, ⟨35, true, (148477/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [76, 74, 12], ⟨17, true, (294749/1000000)⟩⟩, ⟨.polynomial 60, [77, 20, 32], ⟨18, true, (186339/500000)⟩⟩, ⟨.polynomial 61, [76, 19, 22], ⟨79, true, (346827/1000000)⟩⟩, ⟨.polynomial 62, [13, 74, 68], ⟨235, true, (342451/1000000)⟩⟩, ⟨.polynomial 63, [22, 74, 68], ⟨123, true, (331369/1000000)⟩⟩, ⟨.polynomial 64, [75, 74, 21], ⟨129, true, (12411/40000)⟩⟩, ⟨.polynomial 90, [38, 15, 65], ⟨346, true, (35609/100000)⟩⟩, ⟨.polynomial 66, [20, 70, 63], ⟨389, true, (151141/500000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (151141/500000)⟩, ⟨346, true, (35609/100000)⟩, ⟨129, true, (12411/40000)⟩, ⟨123, true, (331369/1000000)⟩, ⟨235, true, (342451/1000000)⟩, ⟨79, true, (346827/1000000)⟩, ⟨18, true, (186339/500000)⟩, ⟨17, true, (294749/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 67, [67, 19, 29], ⟨468, true, (65661/200000)⟩⟩, ⟨.polynomial 68, [66, 24, 65], ⟨189, true, (78331/200000)⟩⟩, ⟨.polynomial 81, [91, 16, 39, 46, 64], ⟨28, true, (119173/1000000)⟩⟩, ⟨.polynomial 4, [18, 86, 38, 48, 63], ⟨15, true, (6861/50000)⟩⟩, ⟨.polynomial 82, [19, 86, 20, 89, 15], ⟨36, true, (165917/1000000)⟩⟩, ⟨.polynomial 5, [92, 19, 13, 90, 64], ⟨68, true, (14989/100000)⟩⟩, ⟨.polynomial 69, [91, 19, 51, 0, 63], ⟨69, true, (97171/1000000)⟩⟩, ⟨.polynomial 83, [22, 76, 16, 50, 64], ⟨345, true, (4019/31250)⟩⟩]
def state38 : List Endpoint := [⟨345, true, (4019/31250)⟩, ⟨69, true, (97171/1000000)⟩, ⟨68, true, (14989/100000)⟩, ⟨36, true, (165917/1000000)⟩, ⟨15, true, (6861/50000)⟩, ⟨28, true, (119173/1000000)⟩, ⟨189, true, (78331/200000)⟩, ⟨468, true, (65661/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 9, [23, 74, 4, 40, 39], ⟨59, true, (16313/125000)⟩⟩, ⟨.polynomial 14, [21, 81, 87, 85, 64], ⟨146, true, (88921/500000)⟩⟩, ⟨.polynomial 91, [22, 76, 12, 80, 62], ⟨149, true, (33123/250000)⟩⟩, ⟨.polynomial 84, [45, 32, 53, 84, 41], ⟨578, true, (61007/500000)⟩⟩, ⟨.polynomial 16, [46, 83, 17, 85, 42], ⟨579, true, (142197/1000000)⟩⟩, ⟨.polynomial 17, [10, 13, 26, 94, 64], ⟨38, true, (117683/1000000)⟩⟩, ⟨.polynomial 18, [0, 83, 28, 89, 72], ⟨358, true, (51979/500000)⟩⟩, ⟨.polynomial 70, [30, 92, 47, 103, 6, 41, 75], ⟨256, true, (35501/250000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (35501/250000)⟩, ⟨358, true, (51979/500000)⟩, ⟨38, true, (117683/1000000)⟩, ⟨579, true, (142197/1000000)⟩, ⟨578, true, (61007/500000)⟩, ⟨149, true, (33123/250000)⟩, ⟨146, true, (88921/500000)⟩, ⟨59, true, (16313/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 71, [98, 1, 45, 31, 10, 89, 52], ⟨78, true, (83591/500000)⟩⟩, ⟨.polynomial 29, [102, 55, 99, 91, 51, 89, 78], ⟨567, true, (37433/250000)⟩⟩, ⟨.polynomial 92, [7, 44, 20, 19, 51, 90, 72], ⟨369, true, (195629/1000000)⟩⟩, ⟨.polynomial 72, [28, 40, 88, 35, 27, 92, 76], ⟨347, true, (121693/1000000)⟩⟩, ⟨.polynomial 87, [26, 7, 18, 54, 103, 8, 76], ⟨157, true, (111651/500000)⟩⟩, ⟨.polynomial 31, [7, 45, 21, 105, 34, 93, 81], ⟨168, true, (32533/250000)⟩⟩, ⟨.polynomial 32, [8, 45, 22, 29, 32, 87, 78], ⟨137, true, (44453/250000)⟩⟩, ⟨.polynomial 74, [112, 10, 27, 28, 60, 94, 85], ⟨279, true, (46461/250000)⟩⟩]
def state40 : List Endpoint := [⟨279, true, (46461/250000)⟩, ⟨137, true, (44453/250000)⟩, ⟨168, true, (32533/250000)⟩, ⟨157, true, (111651/500000)⟩, ⟨347, true, (121693/1000000)⟩, ⟨369, true, (195629/1000000)⟩, ⟨567, true, (37433/250000)⟩, ⟨78, true, (83591/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨279, true, (46461/250000)⟩, ⟨137, true, (44453/250000)⟩, ⟨168, true, (32533/250000)⟩, ⟨157, true, (111651/500000)⟩, ⟨347, true, (121693/1000000)⟩, ⟨369, true, (195629/1000000)⟩, ⟨567, true, (37433/250000)⟩, ⟨78, true, (83591/500000)⟩, ⟨256, true, (35501/250000)⟩, ⟨358, true, (51979/500000)⟩, ⟨38, true, (117683/1000000)⟩, ⟨579, true, (142197/1000000)⟩, ⟨578, true, (61007/500000)⟩, ⟨146, true, (88921/500000)⟩, ⟨59, true, (16313/125000)⟩, ⟨345, true, (4019/31250)⟩, ⟨69, true, (97171/1000000)⟩, ⟨36, true, (165917/1000000)⟩, ⟨189, true, (78331/200000)⟩, ⟨468, true, (65661/200000)⟩, ⟨389, true, (151141/500000)⟩, ⟨123, true, (331369/1000000)⟩, ⟨235, true, (342451/1000000)⟩, ⟨79, true, (346827/1000000)⟩, ⟨48, true, (387579/1000000)⟩, ⟨45, true, (83899/200000)⟩, ⟨57, false, (547151/1000000)⟩, ⟨89, true, (141353/200000)⟩, ⟨58, true, (141353/200000)⟩, ⟨35, true, (148477/200000)⟩, ⟨37, true, (233763/1000000)⟩, ⟨367, true, (28507/200000)⟩, ⟨237, true, (156451/1000000)⟩, ⟨478, true, (12839/100000)⟩, ⟨378, true, (58141/500000)⟩, ⟨456, true, (46699/200000)⟩, ⟨179, true, (41131/200000)⟩, ⟨679, true, (78357/500000)⟩, ⟨678, true, (21383/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨249, false, (167170374461/200000000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 24, 27, 28, 29, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 85, [25, 56, 61, 23, 24, 11, 49], ⟨479, true, (72161/500000)⟩⟩, ⟨.polynomial 36, [81, 78, 9], ⟨25, true, (82001/250000)⟩⟩, ⟨.polynomial 88, [56, 19, 79], ⟨356, false, (614997/1000000)⟩⟩, ⟨.polynomial 37, [20, 79, 67], ⟨13, true, (351917/1000000)⟩⟩, ⟨.polynomial 41, [82, 11, 37], ⟨48, true, (97143/250000)⟩⟩, ⟨.polynomial 42, [82, 79, 11], ⟨57, true, (83933/250000)⟩⟩, ⟨.polynomial 76, [80, 22, 43], ⟨79, true, (69377/200000)⟩⟩, ⟨.polynomial 89, [79, 7, 6], ⟨249, true, (211583/500000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (211583/500000)⟩, ⟨79, true, (69377/200000)⟩, ⟨57, true, (83933/250000)⟩, ⟨48, true, (97143/250000)⟩, ⟨13, true, (351917/1000000)⟩, ⟨356, false, (614997/1000000)⟩, ⟨25, true, (82001/250000)⟩, ⟨479, true, (72161/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [73, 71, 19], ⟨359, true, (328197/1000000)⟩⟩, ⟨.polynomial 77, [15, 21, 47], ⟨568, true, (378661/1000000)⟩⟩, ⟨.polynomial 86, [25], ⟨135, false, (27231/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 80, 27, 91, 40, 33, 2], ⟨356, true, (405337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [66, 77, 6, 42, 66], ⟨37, false, (222591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 77, 89, 30, 20, 47, 70], ⟨678, true, (53531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 78, 90, 31, 7, 77, 50], ⟨679, true, (158631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 79, 91, 32, 42, 35, 33], ⟨689, true, (7673/20000)⟩⟩]
def state42 : List Endpoint := [⟨689, true, (7673/20000)⟩, ⟨679, true, (158631/1000000)⟩, ⟨678, true, (53531/500000)⟩, ⟨37, false, (222591/500000)⟩, ⟨356, true, (405337/1000000)⟩, ⟨135, false, (27231/31250)⟩, ⟨568, true, (378661/1000000)⟩, ⟨359, true, (328197/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 51, 93, 95, 11, 44], ⟨68, true, (75013/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [43, 23, 91, 94, 98, 39, 49], ⟨236, true, (18273/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [67, 8, 1, 95, 32, 45], ⟨69, true, (48709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 9, 2, 96, 94, 77, 37], ⟨169, true, (62359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 32, 27, 14, 95, 78, 38], ⟨179, true, (103751/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [60, 6, 2, 95, 31, 55, 41], ⟨368, true, (144881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 6, 3, 5, 47, 83, 82], ⟨456, true, (118021/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 22, 23, 95, 96, 90, 43], ⟨378, true, (23257/200000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (23257/200000)⟩, ⟨456, true, (118021/500000)⟩, ⟨368, true, (144881/1000000)⟩, ⟨179, true, (103751/500000)⟩, ⟨169, true, (62359/500000)⟩, ⟨69, true, (48709/500000)⟩, ⟨236, true, (18273/125000)⟩, ⟨68, true, (75013/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 23, 87, 28, 88, 37, 4], ⟨167, true, (871/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [22, 31, 56, 90, 92, 86, 44], ⟨478, true, (64291/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [67, 83, 38, 29, 48, 47, 99], ⟨237, true, (9831/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 84, 39, 30, 15, 91, 5], ⟨367, true, (17871/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 14, 40, 34, 57, 45, 38], ⟨37, true, (29309/125000)⟩⟩, ⟨.polynomial 52, [103, 1], ⟨35, true, (371409/500000)⟩⟩, ⟨.polynomial 53, [104, 16], ⟨58, true, (22091/31250)⟩⟩, ⟨.polynomial 54, [105, 17], ⟨89, true, (22091/31250)⟩⟩]
def state44 : List Endpoint := [⟨89, true, (22091/31250)⟩, ⟨58, true, (22091/31250)⟩, ⟨35, true, (371409/500000)⟩, ⟨37, true, (29309/125000)⟩, ⟨367, true, (17871/125000)⟩, ⟨237, true, (9831/62500)⟩, ⟨478, true, (64291/500000)⟩, ⟨167, true, (871/8000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨89, true, (22091/31250)⟩, ⟨58, true, (22091/31250)⟩, ⟨35, true, (371409/500000)⟩, ⟨37, true, (29309/125000)⟩, ⟨367, true, (17871/125000)⟩, ⟨237, true, (9831/62500)⟩, ⟨478, true, (64291/500000)⟩, ⟨167, true, (871/8000)⟩, ⟨378, true, (23257/200000)⟩, ⟨456, true, (118021/500000)⟩, ⟨179, true, (103751/500000)⟩, ⟨169, true, (62359/500000)⟩, ⟨69, true, (48709/500000)⟩, ⟨236, true, (18273/125000)⟩, ⟨68, true, (75013/500000)⟩, ⟨679, true, (158631/1000000)⟩, ⟨678, true, (53531/500000)⟩, ⟨37, false, (222591/500000)⟩, ⟨135, false, (27231/31250)⟩, ⟨359, true, (328197/1000000)⟩, ⟨249, true, (211583/500000)⟩, ⟨57, true, (83933/250000)⟩, ⟨13, true, (351917/1000000)⟩, ⟨356, false, (614997/1000000)⟩, ⟨25, true, (82001/250000)⟩, ⟨137, true, (44453/250000)⟩, ⟨168, true, (32533/250000)⟩, ⟨347, true, (121693/1000000)⟩, ⟨369, true, (195629/1000000)⟩, ⟨78, true, (83591/500000)⟩, ⟨358, true, (51979/500000)⟩, ⟨38, true, (117683/1000000)⟩, ⟨59, true, (16313/125000)⟩, ⟨36, true, (165917/1000000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 28, 29, 30, 33, 34, 36, 37, 39, 41, 42, 46, 49, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [53, 7], ⟨124, true, (28349/40000)⟩⟩, ⟨.polynomial 0, [49, 4, 60], ⟨57, false, (273221/500000)⟩⟩, ⟨.polynomial 80, [35, 14, 30], ⟨39, true, (114741/250000)⟩⟩, ⟨.polynomial 1, [76, 74, 12], ⟨45, true, (211021/500000)⟩⟩, ⟨.polynomial 57, [76, 33, 10], ⟨48, true, (97191/250000)⟩⟩, ⟨.polynomial 59, [75, 73, 12], ⟨17, true, (2359/8000)⟩⟩, ⟨.polynomial 60, [76, 20, 32], ⟨18, true, (186579/500000)⟩⟩, ⟨.polynomial 61, [75, 19, 22], ⟨79, true, (349049/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (349049/1000000)⟩, ⟨18, true, (186579/500000)⟩, ⟨17, true, (2359/8000)⟩, ⟨48, true, (97191/250000)⟩, ⟨45, true, (211021/500000)⟩, ⟨39, true, (114741/250000)⟩, ⟨57, false, (273221/500000)⟩, ⟨124, true, (28349/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 62, [13, 73, 67], ⟨235, true, (5364/15625)⟩⟩, ⟨.polynomial 63, [22, 73, 67], ⟨123, true, (41523/125000)⟩⟩, ⟨.polynomial 64, [74, 73, 21], ⟨129, true, (155359/500000)⟩⟩, ⟨.polynomial 90, [38, 15, 64], ⟨346, true, (357661/1000000)⟩⟩, ⟨.polynomial 66, [20, 69, 62], ⟨389, true, (60457/200000)⟩⟩, ⟨.polynomial 67, [66, 19, 29], ⟨468, true, (82161/250000)⟩⟩, ⟨.polynomial 68, [65, 24, 64], ⟨189, true, (196751/500000)⟩⟩, ⟨.polynomial 81, [90, 16, 39, 46, 63], ⟨28, true, (119397/1000000)⟩⟩]
def state46 : List Endpoint := [⟨28, true, (119397/1000000)⟩, ⟨189, true, (196751/500000)⟩, ⟨468, true, (82161/250000)⟩, ⟨389, true, (60457/200000)⟩, ⟨346, true, (357661/1000000)⟩, ⟨129, true, (155359/500000)⟩, ⟨123, true, (41523/125000)⟩, ⟨235, true, (5364/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [18, 85, 38, 48, 62], ⟨15, true, (137981/1000000)⟩⟩, ⟨.polynomial 82, [19, 85, 20, 88, 15], ⟨36, true, (83163/500000)⟩⟩, ⟨.polynomial 5, [91, 19, 13, 89, 63], ⟨68, true, (18759/125000)⟩⟩, ⟨.polynomial 69, [90, 19, 51, 0, 62], ⟨69, true, (97441/1000000)⟩⟩, ⟨.polynomial 83, [22, 75, 16, 50, 63], ⟨345, true, (4031/31250)⟩⟩, ⟨.polynomial 9, [23, 73, 4, 40, 39], ⟨59, true, (65623/500000)⟩⟩, ⟨.polynomial 14, [21, 80, 86, 84, 63], ⟨146, true, (8893/50000)⟩⟩, ⟨.polynomial 91, [22, 75, 12, 79, 62], ⟨149, true, (132581/1000000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (132581/1000000)⟩, ⟨146, true, (8893/50000)⟩, ⟨59, true, (65623/500000)⟩, ⟨345, true, (4031/31250)⟩, ⟨69, true, (97441/1000000)⟩, ⟨68, true, (18759/125000)⟩, ⟨36, true, (83163/500000)⟩, ⟨15, true, (137981/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 84, [45, 32, 53, 83, 41], ⟨578, true, (6131/50000)⟩⟩, ⟨.polynomial 16, [46, 82, 17, 84, 42], ⟨579, true, (143053/1000000)⟩⟩, ⟨.polynomial 17, [10, 13, 26, 93, 64], ⟨38, true, (58889/500000)⟩⟩, ⟨.polynomial 18, [0, 82, 28, 88, 71], ⟨358, true, (103989/1000000)⟩⟩, ⟨.polynomial 70, [30, 91, 47, 102, 6, 41, 74], ⟨256, true, (71259/500000)⟩⟩, ⟨.polynomial 71, [97, 1, 45, 31, 10, 88, 52], ⟨78, true, (41933/250000)⟩⟩, ⟨.polynomial 29, [101, 55, 98, 90, 51, 88, 77], ⟨567, true, (150053/1000000)⟩⟩, ⟨.polynomial 92, [7, 44, 20, 19, 51, 89, 71], ⟨369, true, (39419/200000)⟩⟩]
def state48 : List Endpoint := [⟨369, true, (39419/200000)⟩, ⟨567, true, (150053/1000000)⟩, ⟨78, true, (41933/250000)⟩, ⟨256, true, (71259/500000)⟩, ⟨358, true, (103989/1000000)⟩, ⟨38, true, (58889/500000)⟩, ⟨579, true, (143053/1000000)⟩, ⟨578, true, (6131/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [28, 40, 87, 35, 27, 91, 75], ⟨347, true, (122233/1000000)⟩⟩, ⟨.polynomial 87, [26, 7, 18, 54, 102, 8, 75], ⟨157, true, (14053/62500)⟩⟩, ⟨.polynomial 31, [7, 45, 21, 104, 34, 92, 80], ⟨168, true, (5209/40000)⟩⟩, ⟨.polynomial 32, [8, 45, 22, 29, 32, 86, 77], ⟨137, true, (89221/500000)⟩⟩, ⟨.polynomial 74, [111, 10, 27, 28, 60, 93, 84], ⟨279, true, (46811/250000)⟩⟩, ⟨.polynomial 85, [33, 87, 92, 29, 32, 11, 80], ⟨479, true, (145401/1000000)⟩⟩, ⟨.polynomial 36, [112, 109, 9], ⟨25, true, (164259/500000)⟩⟩, ⟨.polynomial 88, [87, 21, 110], ⟨356, false, (153647/250000)⟩⟩]
def state49 : List Endpoint := [⟨356, false, (153647/250000)⟩, ⟨25, true, (164259/500000)⟩, ⟨479, true, (145401/1000000)⟩, ⟨279, true, (46811/250000)⟩, ⟨137, true, (89221/500000)⟩, ⟨168, true, (5209/40000)⟩, ⟨157, true, (14053/62500)⟩, ⟨347, true, (122233/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨356, false, (153647/250000)⟩, ⟨25, true, (164259/500000)⟩, ⟨479, true, (145401/1000000)⟩, ⟨279, true, (46811/250000)⟩, ⟨137, true, (89221/500000)⟩, ⟨168, true, (5209/40000)⟩, ⟨157, true, (14053/62500)⟩, ⟨347, true, (122233/1000000)⟩, ⟨369, true, (39419/200000)⟩, ⟨567, true, (150053/1000000)⟩, ⟨78, true, (41933/250000)⟩, ⟨358, true, (103989/1000000)⟩, ⟨38, true, (58889/500000)⟩, ⟨579, true, (143053/1000000)⟩, ⟨578, true, (6131/50000)⟩, ⟨146, true, (8893/50000)⟩, ⟨59, true, (65623/500000)⟩, ⟨345, true, (4031/31250)⟩, ⟨69, true, (97441/1000000)⟩, ⟨36, true, (83163/500000)⟩, ⟨189, true, (196751/500000)⟩, ⟨468, true, (82161/250000)⟩, ⟨389, true, (60457/200000)⟩, ⟨123, true, (41523/125000)⟩, ⟨235, true, (5364/15625)⟩, ⟨45, true, (211021/500000)⟩, ⟨57, false, (273221/500000)⟩, ⟨89, true, (22091/31250)⟩, ⟨58, true, (22091/31250)⟩, ⟨35, true, (371409/500000)⟩, ⟨37, true, (29309/125000)⟩, ⟨367, true, (17871/125000)⟩, ⟨237, true, (9831/62500)⟩, ⟨478, true, (64291/500000)⟩, ⟨378, true, (23257/200000)⟩, ⟨456, true, (118021/500000)⟩, ⟨179, true, (103751/500000)⟩, ⟨679, true, (158631/1000000)⟩, ⟨678, true, (53531/500000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 26, 27, 30, 31, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 55, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [19, 75, 63], ⟨13, true, (176163/500000)⟩⟩, ⟨.polynomial 41, [78, 11, 34], ⟨48, true, (194657/500000)⟩⟩, ⟨.polynomial 42, [78, 75, 11], ⟨57, true, (336053/1000000)⟩⟩, ⟨.polynomial 76, [76, 21, 40], ⟨79, true, (21817/62500)⟩⟩, ⟨.polynomial 89, [75, 7, 6], ⟨249, true, (85129/200000)⟩⟩, ⟨.polynomial 46, [69, 67, 18], ⟨359, true, (329053/1000000)⟩⟩, ⟨.polynomial 77, [15, 20, 44], ⟨568, true, (75947/200000)⟩⟩, ⟨.polynomial 86, [24], ⟨135, false, (27219/31250)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (27219/31250)⟩, ⟨568, true, (75947/200000)⟩, ⟨359, true, (329053/1000000)⟩, ⟨249, true, (85129/200000)⟩, ⟨79, true, (21817/62500)⟩, ⟨57, true, (336053/1000000)⟩, ⟨48, true, (194657/500000)⟩, ⟨13, true, (176163/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 76, 26, 87, 37, 32, 2], ⟨356, true, (406123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [62, 73, 6, 39, 62], ⟨37, false, (444861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 85, 29, 20, 44, 66], ⟨678, true, (53571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 74, 86, 30, 7, 73, 47], ⟨679, true, (31899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 75, 87, 31, 39, 34, 32], ⟨689, true, (192103/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 48, 89, 91, 11, 41], ⟨68, true, (150147/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [40, 23, 87, 90, 94, 38, 46], ⟨236, true, (146541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [63, 8, 1, 91, 31, 42], ⟨69, true, (97579/1000000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (97579/1000000)⟩, ⟨236, true, (146541/1000000)⟩, ⟨68, true, (150147/1000000)⟩, ⟨689, true, (192103/500000)⟩, ⟨679, true, (31899/200000)⟩, ⟨678, true, (53571/500000)⟩, ⟨37, false, (444861/1000000)⟩, ⟨356, true, (406123/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 9, 2, 92, 90, 73, 36], ⟨169, true, (62457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 31, 27, 14, 91, 74, 37], ⟨179, true, (651/3125)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [57, 6, 2, 91, 30, 52, 40], ⟨368, true, (14491/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 6, 3, 5, 44, 79, 78], ⟨456, true, (237367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 22, 82, 27, 83, 35, 3], ⟨167, true, (108933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 30, 52, 85, 87, 81, 42], ⟨478, true, (128657/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [63, 78, 36, 28, 46, 45, 94], ⟨237, true, (157693/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 79, 37, 29, 14, 86, 4], ⟨367, true, (28633/200000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (28633/200000)⟩, ⟨237, true, (157693/1000000)⟩, ⟨478, true, (128657/1000000)⟩, ⟨167, true, (108933/1000000)⟩, ⟨456, true, (237367/1000000)⟩, ⟨368, true, (14491/100000)⟩, ⟨179, true, (651/3125)⟩, ⟨169, true, (62457/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 13, 38, 33, 53, 43, 36], ⟨37, true, (117407/500000)⟩⟩, ⟨.polynomial 52, [98, 1], ⟨35, true, (148603/200000)⟩⟩, ⟨.polynomial 53, [99, 15], ⟨58, true, (44187/62500)⟩⟩, ⟨.polynomial 54, [100, 16], ⟨89, true, (44187/62500)⟩⟩, ⟨.polynomial 55, [86, 7], ⟨124, true, (708783/1000000)⟩⟩, ⟨.polynomial 0, [82, 4, 93], ⟨57, false, (5461/10000)⟩⟩, ⟨.polynomial 80, [49, 14, 38], ⟨39, true, (461/1000)⟩⟩, ⟨.polynomial 1, [109, 107, 11], ⟨45, true, (423367/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (423367/1000000)⟩, ⟨39, true, (461/1000)⟩, ⟨57, false, (5461/10000)⟩, ⟨124, true, (708783/1000000)⟩, ⟨89, true, (44187/62500)⟩, ⟨58, true, (44187/62500)⟩, ⟨35, true, (148603/200000)⟩, ⟨37, true, (117407/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨45, true, (423367/1000000)⟩, ⟨39, true, (461/1000)⟩, ⟨57, false, (5461/10000)⟩, ⟨124, true, (708783/1000000)⟩, ⟨89, true, (44187/62500)⟩, ⟨58, true, (44187/62500)⟩, ⟨35, true, (148603/200000)⟩, ⟨37, true, (117407/500000)⟩, ⟨367, true, (28633/200000)⟩, ⟨237, true, (157693/1000000)⟩, ⟨478, true, (128657/1000000)⟩, ⟨167, true, (108933/1000000)⟩, ⟨456, true, (237367/1000000)⟩, ⟨179, true, (651/3125)⟩, ⟨169, true, (62457/500000)⟩, ⟨69, true, (97579/1000000)⟩, ⟨236, true, (146541/1000000)⟩, ⟨68, true, (150147/1000000)⟩, ⟨679, true, (31899/200000)⟩, ⟨678, true, (53571/500000)⟩, ⟨37, false, (444861/1000000)⟩, ⟨135, false, (27219/31250)⟩, ⟨359, true, (329053/1000000)⟩, ⟨249, true, (85129/200000)⟩, ⟨57, true, (336053/1000000)⟩, ⟨13, true, (176163/500000)⟩, ⟨356, false, (153647/250000)⟩, ⟨25, true, (164259/500000)⟩, ⟨137, true, (89221/500000)⟩, ⟨168, true, (5209/40000)⟩, ⟨347, true, (122233/1000000)⟩, ⟨78, true, (41933/250000)⟩, ⟨358, true, (103989/1000000)⟩, ⟨38, true, (58889/500000)⟩, ⟨59, true, (65623/500000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨125, false, (10261188177/12500000000)⟩, ⟨124, false, (172371/200000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (27629/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 29, 31, 32, 33, 36, 37, 39, 42, 43, 44, 48, 54, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 57, [74, 31, 10], ⟨48, true, (389389/1000000)⟩⟩, ⟨.polynomial 59, [73, 71, 12], ⟨17, true, (294933/1000000)⟩⟩, ⟨.polynomial 60, [74, 19, 31], ⟨18, true, (93343/250000)⟩⟩, ⟨.polynomial 61, [73, 18, 21], ⟨79, true, (175037/500000)⟩⟩, ⟨.polynomial 62, [13, 72, 66], ⟨235, true, (343693/1000000)⟩⟩, ⟨.polynomial 63, [21, 72, 66], ⟨123, true, (332541/1000000)⟩⟩, ⟨.polynomial 64, [73, 72, 20], ⟨129, true, (155457/500000)⟩⟩, ⟨.polynomial 90, [37, 15, 63], ⟨346, true, (179199/500000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (179199/500000)⟩, ⟨129, true, (155457/500000)⟩, ⟨123, true, (332541/1000000)⟩, ⟨235, true, (343693/1000000)⟩, ⟨79, true, (175037/500000)⟩, ⟨18, true, (93343/250000)⟩, ⟨17, true, (294933/1000000)⟩, ⟨48, true, (389389/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [64, 18, 27], ⟨468, true, (328799/1000000)⟩⟩, ⟨.polynomial 68, [63, 22, 62], ⟨189, true, (4929/12500)⟩⟩, ⟨.polynomial 81, [87, 15, 37, 43, 61], ⟨28, true, (119511/1000000)⟩⟩, ⟨.polynomial 4, [17, 82, 36, 45, 60], ⟨15, true, (138381/1000000)⟩⟩, ⟨.polynomial 82, [18, 82, 19, 85, 14], ⟨36, true, (83261/500000)⟩⟩, ⟨.polynomial 5, [88, 18, 12, 86, 61], ⟨68, true, (150169/1000000)⟩⟩, ⟨.polynomial 69, [87, 18, 48, 0, 60], ⟨69, true, (97591/1000000)⟩⟩, ⟨.polynomial 83, [21, 73, 15, 47, 61], ⟨345, true, (25837/200000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (25837/200000)⟩, ⟨69, true, (97591/1000000)⟩, ⟨68, true, (150169/1000000)⟩, ⟨36, true, (83261/500000)⟩, ⟨15, true, (138381/1000000)⟩, ⟨28, true, (119511/1000000)⟩, ⟨189, true, (4929/12500)⟩, ⟨468, true, (328799/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 9, [22, 71, 4, 38, 37], ⟨59, true, (131611/1000000)⟩⟩, ⟨.polynomial 14, [20, 78, 84, 82, 61], ⟨146, true, (44467/250000)⟩⟩, ⟨.polynomial 91, [21, 73, 11, 77, 60], ⟨149, true, (132621/1000000)⟩⟩, ⟨.polynomial 84, [43, 55, 50, 81, 39], ⟨578, true, (30727/250000)⟩⟩, ⟨.polynomial 16, [44, 80, 16, 82, 40], ⟨579, true, (143437/1000000)⟩⟩, ⟨.polynomial 17, [10, 56, 25, 90, 62], ⟨38, true, (58913/500000)⟩⟩, ⟨.polynomial 18, [0, 80, 27, 86, 69], ⟨358, true, (20801/200000)⟩⟩, ⟨.polynomial 70, [29, 89, 45, 99, 6, 39, 72], ⟨256, true, (35689/250000)⟩⟩]
def state56 : List Endpoint := [⟨256, true, (35689/250000)⟩, ⟨358, true, (20801/200000)⟩, ⟨38, true, (58913/500000)⟩, ⟨579, true, (143437/1000000)⟩, ⟨578, true, (30727/250000)⟩, ⟨149, true, (132621/1000000)⟩, ⟨146, true, (44467/250000)⟩, ⟨59, true, (131611/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [94, 1, 43, 30, 10, 86, 50], ⟨78, true, (20999/125000)⟩⟩, ⟨.polynomial 29, [98, 53, 95, 88, 49, 86, 75], ⟨567, true, (15019/100000)⟩⟩, ⟨.polynomial 92, [7, 42, 19, 18, 49, 87, 69], ⟨369, true, (197771/1000000)⟩⟩, ⟨.polynomial 72, [27, 63, 85, 34, 26, 89, 73], ⟨347, true, (7657/62500)⟩⟩, ⟨.polynomial 87, [25, 7, 18, 52, 99, 8, 73], ⟨157, true, (3524/15625)⟩⟩, ⟨.polynomial 31, [7, 43, 64, 101, 33, 90, 78], ⟨168, true, (130269/1000000)⟩⟩, ⟨.polynomial 32, [8, 43, 65, 28, 31, 84, 75], ⟨137, true, (447/2500)⟩⟩, ⟨.polynomial 85, [31, 84, 89, 27, 30, 10, 77], ⟨479, true, (145923/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (145923/1000000)⟩, ⟨137, true, (447/2500)⟩, ⟨168, true, (130269/1000000)⟩, ⟨157, true, (3524/15625)⟩, ⟨347, true, (7657/62500)⟩, ⟨369, true, (197771/1000000)⟩, ⟨567, true, (15019/100000)⟩, ⟨78, true, (20999/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨479, true, (145923/1000000)⟩, ⟨137, true, (447/2500)⟩, ⟨168, true, (130269/1000000)⟩, ⟨157, true, (3524/15625)⟩, ⟨347, true, (7657/62500)⟩, ⟨369, true, (197771/1000000)⟩, ⟨567, true, (15019/100000)⟩, ⟨78, true, (20999/125000)⟩, ⟨256, true, (35689/250000)⟩, ⟨358, true, (20801/200000)⟩, ⟨38, true, (58913/500000)⟩, ⟨579, true, (143437/1000000)⟩, ⟨578, true, (30727/250000)⟩, ⟨146, true, (44467/250000)⟩, ⟨59, true, (131611/1000000)⟩, ⟨345, true, (25837/200000)⟩, ⟨69, true, (97591/1000000)⟩, ⟨36, true, (83261/500000)⟩, ⟨189, true, (4929/12500)⟩, ⟨468, true, (328799/1000000)⟩, ⟨123, true, (332541/1000000)⟩, ⟨235, true, (343693/1000000)⟩, ⟨45, true, (423367/1000000)⟩, ⟨57, false, (5461/10000)⟩, ⟨89, true, (44187/62500)⟩, ⟨58, true, (44187/62500)⟩, ⟨35, true, (148603/200000)⟩, ⟨37, true, (117407/500000)⟩, ⟨367, true, (28633/200000)⟩, ⟨237, true, (157693/1000000)⟩, ⟨478, true, (128657/1000000)⟩, ⟨456, true, (237367/1000000)⟩, ⟨179, true, (651/3125)⟩, ⟨679, true, (31899/200000)⟩, ⟨678, true, (53571/500000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 26, 27, 32, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 50, 51, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 36, [73, 70, 8], ⟨25, true, (82189/250000)⟩⟩, ⟨.polynomial 88, [50, 18, 71], ⟨356, false, (76799/125000)⟩⟩, ⟨.polynomial 37, [19, 71, 60], ⟨13, true, (176261/500000)⟩⟩, ⟨.polynomial 41, [74, 10, 33], ⟨48, true, (389649/1000000)⟩⟩, ⟨.polynomial 42, [74, 71, 10], ⟨57, true, (33619/100000)⟩⟩, ⟨.polynomial 76, [72, 21, 38], ⟨79, true, (175043/500000)⟩⟩, ⟨.polynomial 46, [65, 63, 17], ⟨359, true, (329437/1000000)⟩⟩, ⟨.polynomial 77, [13, 19, 41], ⟨568, true, (4753/12500)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (4753/12500)⟩, ⟨359, true, (329437/1000000)⟩, ⟨79, true, (175043/500000)⟩, ⟨57, true, (33619/100000)⟩, ⟨48, true, (389649/1000000)⟩, ⟨13, true, (176261/500000)⟩, ⟨356, false, (76799/125000)⟩, ⟨25, true, (82189/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 86, [23], ⟨135, false, (174163/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 72, 25, 82, 35, 30, 2], ⟨356, true, (5081/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [59, 69, 5, 37, 59], ⟨37, false, (111181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 69, 80, 28, 18, 47, 63], ⟨678, true, (5359/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 70, 81, 29, 6, 69, 44], ⟨679, true, (9993/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [61, 71, 82, 30, 37, 48, 31], ⟨689, true, (384457/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [60, 45, 84, 86, 10, 39], ⟨68, true, (37551/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 21, 82, 85, 89, 36, 44], ⟨236, true, (146709/1000000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (146709/1000000)⟩, ⟨68, true, (37551/250000)⟩, ⟨689, true, (384457/1000000)⟩, ⟨679, true, (9993/62500)⟩, ⟨678, true, (5359/50000)⟩, ⟨37, false, (111181/250000)⟩, ⟨356, true, (5081/12500)⟩, ⟨135, false, (174163/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [60, 8, 1, 86, 30, 40], ⟨69, true, (97659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [61, 9, 2, 87, 85, 70, 35], ⟨169, true, (125001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 30, 25, 13, 86, 71, 36], ⟨179, true, (104341/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [56, 6, 2, 86, 29, 55, 54], ⟨368, true, (36231/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [63, 6, 3, 5, 42, 76, 75], ⟨456, true, (238043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 21, 78, 25, 79, 34, 3], ⟨167, true, (681/6250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [20, 28, 50, 81, 83, 78, 41], ⟨478, true, (32173/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 75, 35, 26, 44, 43, 89], ⟨237, true, (157877/1000000)⟩⟩]
def state60 : List Endpoint := [⟨237, true, (157877/1000000)⟩, ⟨478, true, (32173/250000)⟩, ⟨167, true, (681/6250)⟩, ⟨456, true, (238043/1000000)⟩, ⟨368, true, (36231/250000)⟩, ⟨179, true, (104341/500000)⟩, ⟨169, true, (125001/1000000)⟩, ⟨69, true, (97659/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 76, 36, 27, 14, 82, 4], ⟨367, true, (143253/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 13, 37, 31, 51, 42, 35], ⟨37, true, (234977/1000000)⟩⟩, ⟨.polynomial 52, [93, 1], ⟨35, true, (743103/1000000)⟩⟩, ⟨.polynomial 53, [94, 15], ⟨58, true, (70703/100000)⟩⟩, ⟨.polynomial 54, [95, 16], ⟨89, true, (70703/100000)⟩⟩, ⟨.polynomial 55, [83, 7], ⟨124, true, (70881/100000)⟩⟩, ⟨.polynomial 0, [79, 4, 89], ⟨57, false, (545937/1000000)⟩⟩, ⟨.polynomial 80, [48, 14, 36], ⟨39, true, (7218/15625)⟩⟩]
def state61 : List Endpoint := [⟨39, true, (7218/15625)⟩, ⟨57, false, (545937/1000000)⟩, ⟨124, true, (70881/100000)⟩, ⟨89, true, (70703/100000)⟩, ⟨58, true, (70703/100000)⟩, ⟨35, true, (743103/1000000)⟩, ⟨37, true, (234977/1000000)⟩, ⟨367, true, (143253/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨39, true, (7218/15625)⟩, ⟨57, false, (545937/1000000)⟩, ⟨124, true, (70881/100000)⟩, ⟨89, true, (70703/100000)⟩, ⟨58, true, (70703/100000)⟩, ⟨35, true, (743103/1000000)⟩, ⟨37, true, (234977/1000000)⟩, ⟨367, true, (143253/1000000)⟩, ⟨237, true, (157877/1000000)⟩, ⟨478, true, (32173/250000)⟩, ⟨167, true, (681/6250)⟩, ⟨456, true, (238043/1000000)⟩, ⟨179, true, (104341/500000)⟩, ⟨169, true, (125001/1000000)⟩, ⟨69, true, (97659/1000000)⟩, ⟨236, true, (146709/1000000)⟩, ⟨68, true, (37551/250000)⟩, ⟨679, true, (9993/62500)⟩, ⟨678, true, (5359/50000)⟩, ⟨37, false, (111181/250000)⟩, ⟨135, false, (174163/200000)⟩, ⟨359, true, (329437/1000000)⟩, ⟨57, true, (33619/100000)⟩, ⟨13, true, (176261/500000)⟩, ⟨356, false, (76799/125000)⟩, ⟨25, true, (82189/250000)⟩, ⟨137, true, (447/2500)⟩, ⟨168, true, (130269/1000000)⟩, ⟨78, true, (20999/125000)⟩, ⟨358, true, (20801/200000)⟩, ⟨38, true, (58913/500000)⟩, ⟨59, true, (131611/1000000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 27, 29, 30, 31, 33, 34, 39, 41, 42, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [69, 67, 11], ⟨45, true, (424043/1000000)⟩⟩, ⟨.polynomial 57, [69, 29, 10], ⟨48, true, (97421/250000)⟩⟩, ⟨.polynomial 59, [68, 66, 12], ⟨17, true, (3687/12500)⟩⟩, ⟨.polynomial 60, [69, 19, 30], ⟨18, true, (373473/1000000)⟩⟩, ⟨.polynomial 61, [68, 18, 21], ⟨79, true, (350547/1000000)⟩⟩, ⟨.polynomial 62, [13, 67, 61], ⟨235, true, (343877/1000000)⟩⟩, ⟨.polynomial 63, [21, 67, 61], ⟨123, true, (332709/1000000)⟩⟩, ⟨.polynomial 67, [58, 16, 25], ⟨468, true, (41109/125000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (41109/125000)⟩, ⟨123, true, (332709/1000000)⟩, ⟨235, true, (343877/1000000)⟩, ⟨79, true, (350547/1000000)⟩, ⟨18, true, (373473/1000000)⟩, ⟨17, true, (3687/12500)⟩, ⟨48, true, (97421/250000)⟩, ⟨45, true, (424043/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [57, 20, 56], ⟨189, true, (197341/500000)⟩⟩, ⟨.polynomial 81, [80, 13, 34, 39, 55], ⟨28, true, (23913/200000)⟩⟩, ⟨.polynomial 4, [15, 75, 33, 41, 54], ⟨15, true, (8661/62500)⟩⟩, ⟨.polynomial 82, [16, 75, 17, 78, 12], ⟨36, true, (33323/200000)⟩⟩, ⟨.polynomial 5, [81, 16, 10, 79, 55], ⟨68, true, (75107/500000)⟩⟩, ⟨.polynomial 69, [80, 16, 44, 0, 54], ⟨69, true, (19533/200000)⟩⟩, ⟨.polynomial 83, [19, 67, 13, 43, 55], ⟨345, true, (129283/1000000)⟩⟩, ⟨.polynomial 9, [20, 65, 4, 36, 35], ⟨59, true, (26357/200000)⟩⟩]
def state63 : List Endpoint := [⟨59, true, (26357/200000)⟩, ⟨345, true, (129283/1000000)⟩, ⟨69, true, (19533/200000)⟩, ⟨68, true, (75107/500000)⟩, ⟨36, true, (33323/200000)⟩, ⟨15, true, (8661/62500)⟩, ⟨28, true, (23913/200000)⟩, ⟨189, true, (197341/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 14, [18, 71, 77, 75, 55], ⟨146, true, (11117/62500)⟩⟩, ⟨.polynomial 84, [39, 50, 45, 73, 36], ⟨578, true, (30759/250000)⟩⟩, ⟨.polynomial 16, [40, 72, 13, 74, 37], ⟨579, true, (143609/1000000)⟩⟩, ⟨.polynomial 17, [9, 51, 22, 82, 57], ⟨38, true, (117849/1000000)⟩⟩, ⟨.polynomial 18, [0, 73, 24, 78, 62], ⟨358, true, (104013/1000000)⟩⟩, ⟨.polynomial 70, [26, 81, 42, 91, 5, 36, 65], ⟨256, true, (71433/500000)⟩⟩, ⟨.polynomial 71, [86, 1, 40, 27, 9, 78, 46], ⟨78, true, (33623/200000)⟩⟩, ⟨.polynomial 29, [90, 49, 87, 80, 45, 78, 68], ⟨567, true, (75131/500000)⟩⟩]
def state64 : List Endpoint := [⟨567, true, (75131/500000)⟩, ⟨78, true, (33623/200000)⟩, ⟨256, true, (71433/500000)⟩, ⟨358, true, (104013/1000000)⟩, ⟨38, true, (117849/1000000)⟩, ⟨579, true, (143609/1000000)⟩, ⟨578, true, (30759/250000)⟩, ⟨146, true, (11117/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 72, [23, 57, 77, 30, 22, 80, 65], ⟨347, true, (2453/20000)⟩⟩, ⟨.polynomial 87, [21, 6, 16, 47, 90, 7, 65], ⟨157, true, (2823/12500)⟩⟩, ⟨.polynomial 31, [6, 39, 58, 92, 29, 81, 70], ⟨168, true, (130289/1000000)⟩⟩, ⟨.polynomial 32, [7, 39, 59, 24, 27, 76, 67], ⟨137, true, (44741/250000)⟩⟩, ⟨.polynomial 85, [27, 76, 81, 23, 26, 9, 69], ⟨479, true, (14617/100000)⟩⟩, ⟨.polynomial 36, [99, 96, 7], ⟨25, true, (164433/500000)⟩⟩, ⟨.polynomial 88, [76, 18, 97], ⟨356, false, (614299/1000000)⟩⟩, ⟨.polynomial 37, [19, 97, 86], ⟨13, true, (70523/200000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (70523/200000)⟩, ⟨356, false, (614299/1000000)⟩, ⟨25, true, (164433/500000)⟩, ⟨479, true, (14617/100000)⟩, ⟨137, true, (44741/250000)⟩, ⟨168, true, (130289/1000000)⟩, ⟨157, true, (2823/12500)⟩, ⟨347, true, (2453/20000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 41, [100, 9, 41], ⟨48, true, (389807/1000000)⟩⟩, ⟨.polynomial 42, [100, 97, 9], ⟨57, true, (168131/500000)⟩⟩, ⟨.polynomial 76, [98, 20, 51], ⟨79, true, (350553/1000000)⟩⟩, ⟨.polynomial 46, [91, 89, 16], ⟨359, true, (329609/1000000)⟩⟩, ⟨.polynomial 77, [12, 18, 54], ⟨568, true, (190239/500000)⟩⟩, ⟨.polynomial 86, [22], ⟨135, false, (870717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 98, 24, 108, 43, 32, 2], ⟨356, true, (406641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [85, 95, 5, 45, 85], ⟨37, false, (111163/250000)⟩⟩]
def state66 : List Endpoint := [⟨37, false, (111163/250000)⟩, ⟨356, true, (406641/1000000)⟩, ⟨135, false, (870717/1000000)⟩, ⟨568, true, (190239/500000)⟩, ⟨359, true, (329609/1000000)⟩, ⟨79, true, (350553/1000000)⟩, ⟨57, true, (168131/500000)⟩, ⟨48, true, (389807/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨37, false, (111163/250000)⟩, ⟨356, true, (406641/1000000)⟩, ⟨135, false, (870717/1000000)⟩, ⟨568, true, (190239/500000)⟩, ⟨359, true, (329609/1000000)⟩, ⟨79, true, (350553/1000000)⟩, ⟨57, true, (168131/500000)⟩, ⟨48, true, (389807/1000000)⟩, ⟨13, true, (70523/200000)⟩, ⟨356, false, (614299/1000000)⟩, ⟨25, true, (164433/500000)⟩, ⟨479, true, (14617/100000)⟩, ⟨137, true, (44741/250000)⟩, ⟨168, true, (130289/1000000)⟩, ⟨157, true, (2823/12500)⟩, ⟨347, true, (2453/20000)⟩, ⟨567, true, (75131/500000)⟩, ⟨78, true, (33623/200000)⟩, ⟨38, true, (117849/1000000)⟩, ⟨578, true, (30759/250000)⟩, ⟨146, true, (11117/62500)⟩, ⟨59, true, (26357/200000)⟩, ⟨36, true, (33323/200000)⟩, ⟨189, true, (197341/500000)⟩, ⟨468, true, (41109/125000)⟩, ⟨123, true, (332709/1000000)⟩, ⟨235, true, (343877/1000000)⟩, ⟨45, true, (424043/1000000)⟩, ⟨57, false, (545937/1000000)⟩, ⟨89, true, (70703/100000)⟩, ⟨58, true, (70703/100000)⟩, ⟨35, true, (743103/1000000)⟩, ⟨367, true, (143253/1000000)⟩, ⟨237, true, (157877/1000000)⟩, ⟨456, true, (238043/1000000)⟩, ⟨179, true, (104341/500000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 28, 31, 32, 33, 34, 39, 41, 43, 44, 45, 47, 48, 51, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 59, 70, 22, 17, 37, 53], ⟨678, true, (107197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [50, 60, 71, 23, 6, 59, 36], ⟨679, true, (32013/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [51, 61, 72, 24, 31, 38, 25], ⟨689, true, (384569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 37, 74, 76, 10, 33], ⟨68, true, (150231/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [32, 20, 72, 75, 79, 30, 37], ⟨236, true, (36697/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [50, 8, 1, 76, 26, 34], ⟨69, true, (97697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [51, 9, 2, 77, 75, 60, 29], ⟨169, true, (125039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 26, 24, 13, 76, 61, 30], ⟨179, true, (41769/200000)⟩⟩]
def state67 : List Endpoint := [⟨179, true, (41769/200000)⟩, ⟨169, true, (125039/1000000)⟩, ⟨69, true, (97697/1000000)⟩, ⟨236, true, (36697/250000)⟩, ⟨68, true, (150231/1000000)⟩, ⟨689, true, (384569/1000000)⟩, ⟨679, true, (32013/200000)⟩, ⟨678, true, (107197/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [46, 6, 2, 76, 26, 45, 44], ⟨368, true, (14493/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 6, 3, 5, 36, 66, 65], ⟨456, true, (119191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 21, 68, 25, 69, 30, 3], ⟨167, true, (108973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [20, 27, 43, 71, 73, 68, 35], ⟨478, true, (128709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [52, 65, 31, 26, 38, 37, 79], ⟨237, true, (157961/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 66, 32, 27, 14, 72, 4], ⟨367, true, (143293/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 13, 33, 30, 45, 36, 32], ⟨37, true, (58763/250000)⟩⟩, ⟨.polynomial 52, [83, 1], ⟨35, true, (743143/1000000)⟩⟩]
def state68 : List Endpoint := [⟨35, true, (743143/1000000)⟩, ⟨37, true, (58763/250000)⟩, ⟨367, true, (143293/1000000)⟩, ⟨237, true, (157961/1000000)⟩, ⟨478, true, (128709/1000000)⟩, ⟨167, true, (108973/1000000)⟩, ⟨456, true, (119191/500000)⟩, ⟨368, true, (14493/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 53, [84, 15], ⟨58, true, (707047/1000000)⟩⟩, ⟨.polynomial 54, [85, 16], ⟨89, true, (707047/1000000)⟩⟩, ⟨.polynomial 55, [73, 7], ⟨124, true, (708823/1000000)⟩⟩, ⟨.polynomial 0, [69, 4, 79], ⟨57, false, (272931/500000)⟩⟩, ⟨.polynomial 1, [93, 91, 10], ⟨45, true, (212191/500000)⟩⟩, ⟨.polynomial 57, [93, 38, 9], ⟨48, true, (6091/15625)⟩⟩, ⟨.polynomial 60, [92, 18, 35], ⟨18, true, (4669/12500)⟩⟩, ⟨.polynomial 61, [91, 17, 21], ⟨79, true, (175381/500000)⟩⟩]
def state69 : List Endpoint := [⟨79, true, (175381/500000)⟩, ⟨18, true, (4669/12500)⟩, ⟨48, true, (6091/15625)⟩, ⟨45, true, (212191/500000)⟩, ⟨57, false, (272931/500000)⟩, ⟨124, true, (708823/1000000)⟩, ⟨89, true, (707047/1000000)⟩, ⟨58, true, (707047/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 62, [11, 90, 84], ⟨235, true, (343961/1000000)⟩⟩, ⟨.polynomial 67, [80, 13, 24], ⟨468, true, (164453/500000)⟩⟩, ⟨.polynomial 68, [79, 18, 78], ⟨189, true, (78969/200000)⟩⟩, ⟨.polynomial 81, [102, 10, 37, 45, 77], ⟨28, true, (11959/100000)⟩⟩, ⟨.polynomial 4, [12, 97, 36, 49, 76], ⟨15, true, (34667/250000)⟩⟩, ⟨.polynomial 82, [13, 97, 14, 100, 9], ⟨36, true, (166657/1000000)⟩⟩, ⟨.polynomial 5, [103, 13, 8, 101, 77], ⟨68, true, (37559/250000)⟩⟩, ⟨.polynomial 69, [102, 13, 52, 0, 76], ⟨69, true, (97699/1000000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (97699/1000000)⟩, ⟨68, true, (37559/250000)⟩, ⟨36, true, (166657/1000000)⟩, ⟨15, true, (34667/250000)⟩, ⟨28, true, (11959/100000)⟩, ⟨189, true, (78969/200000)⟩, ⟨468, true, (164453/500000)⟩, ⟨235, true, (343961/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨69, true, (97699/1000000)⟩, ⟨68, true, (37559/250000)⟩, ⟨36, true, (166657/1000000)⟩, ⟨15, true, (34667/250000)⟩, ⟨28, true, (11959/100000)⟩, ⟨189, true, (78969/200000)⟩, ⟨468, true, (164453/500000)⟩, ⟨235, true, (343961/1000000)⟩, ⟨79, true, (175381/500000)⟩, ⟨18, true, (4669/12500)⟩, ⟨48, true, (6091/15625)⟩, ⟨45, true, (212191/500000)⟩, ⟨57, false, (272931/500000)⟩, ⟨124, true, (708823/1000000)⟩, ⟨89, true, (707047/1000000)⟩, ⟨58, true, (707047/1000000)⟩, ⟨35, true, (743143/1000000)⟩, ⟨37, true, (58763/250000)⟩, ⟨367, true, (143293/1000000)⟩, ⟨237, true, (157961/1000000)⟩, ⟨478, true, (128709/1000000)⟩, ⟨456, true, (119191/500000)⟩, ⟨179, true, (41769/200000)⟩, ⟨236, true, (36697/250000)⟩, ⟨679, true, (32013/200000)⟩, ⟨678, true, (107197/1000000)⟩, ⟨37, false, (111163/250000)⟩, ⟨135, false, (870717/1000000)⟩, ⟨359, true, (329609/1000000)⟩, ⟨57, true, (168131/500000)⟩, ⟨356, false, (614299/1000000)⟩, ⟨137, true, (44741/250000)⟩, ⟨78, true, (33623/200000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨123, false, (128902308849/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨39, false, (833508364343/1000000000000)⟩, ⟨13, false, (161136195933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨29, false, (517294713079/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (105283328923/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (261944405987/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 30, 31, 32, 34, 36, 38, 41, 44, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 9, [16, 51, 3, 28, 27], ⟨59, true, (65933/500000)⟩⟩, ⟨.polynomial 14, [14, 57, 63, 61, 41], ⟨146, true, (88937/500000)⟩⟩, ⟨.polynomial 84, [31, 36, 34, 59, 28], ⟨578, true, (1231/10000)⟩⟩, ⟨.polynomial 16, [32, 58, 11, 60, 29], ⟨579, true, (35923/250000)⟩⟩, ⟨.polynomial 17, [8, 37, 18, 67, 43], ⟨38, true, (5893/50000)⟩⟩, ⟨.polynomial 18, [0, 59, 20, 64, 48], ⟨358, true, (6501/62500)⟩⟩, ⟨.polynomial 70, [22, 67, 34, 76, 5, 29, 51], ⟨256, true, (35729/250000)⟩⟩, ⟨.polynomial 71, [71, 1, 32, 23, 8, 64, 37], ⟨78, true, (42043/250000)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (42043/250000)⟩, ⟨256, true, (35729/250000)⟩, ⟨358, true, (6501/62500)⟩, ⟨38, true, (5893/50000)⟩, ⟨579, true, (35923/250000)⟩, ⟨578, true, (1231/10000)⟩, ⟨146, true, (88937/500000)⟩, ⟨59, true, (65933/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 29, [75, 39, 72, 66, 37, 64, 54], ⟨567, true, (18787/125000)⟩⟩, ⟨.polynomial 72, [20, 43, 63, 26, 19, 66, 51], ⟨347, true, (61359/500000)⟩⟩, ⟨.polynomial 87, [19, 6, 15, 39, 75, 7, 51], ⟨157, true, (45197/200000)⟩⟩, ⟨.polynomial 85, [22, 60, 65, 19, 21, 7, 53], ⟨479, true, (146289/1000000)⟩⟩, ⟨.polynomial 36, [82, 79, 5], ⟨25, true, (82229/250000)⟩⟩, ⟨.polynomial 88, [60, 15, 80], ⟨356, false, (614257/1000000)⟩⟩, ⟨.polynomial 41, [82, 6, 34], ⟨48, true, (389881/1000000)⟩⟩, ⟨.polynomial 42, [82, 79, 6], ⟨57, true, (42037/125000)⟩⟩]
def state72 : List Endpoint := [⟨57, true, (42037/125000)⟩, ⟨48, true, (389881/1000000)⟩, ⟨356, false, (614257/1000000)⟩, ⟨25, true, (82229/250000)⟩, ⟨479, true, (146289/1000000)⟩, ⟨157, true, (45197/200000)⟩, ⟨347, true, (61359/500000)⟩, ⟨567, true, (18787/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 76, [80, 16, 40], ⟨79, true, (87691/250000)⟩⟩, ⟨.polynomial 46, [74, 72, 13], ⟨359, true, (82423/250000)⟩⟩, ⟨.polynomial 77, [9, 15, 43], ⟨568, true, (380593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 80, 19, 89, 35, 26, 1], ⟨356, true, (406717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 77, 4, 37, 67], ⟨37, false, (222309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 87, 23, 13, 55, 71], ⟨678, true, (53603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 78, 88, 24, 5, 77, 44], ⟨679, true, (32029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 79, 89, 25, 37, 56, 28], ⟨689, true, (19231/50000)⟩⟩]
def state73 : List Endpoint := [⟨689, true, (19231/50000)⟩, ⟨679, true, (32029/200000)⟩, ⟨678, true, (53603/500000)⟩, ⟨37, false, (222309/500000)⟩, ⟨356, true, (406717/1000000)⟩, ⟨568, true, (380593/1000000)⟩, ⟨359, true, (82423/250000)⟩, ⟨79, true, (87691/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨689, true, (19231/50000)⟩, ⟨679, true, (32029/200000)⟩, ⟨678, true, (53603/500000)⟩, ⟨37, false, (222309/500000)⟩, ⟨356, true, (406717/1000000)⟩, ⟨568, true, (380593/1000000)⟩, ⟨57, true, (42037/125000)⟩, ⟨48, true, (389881/1000000)⟩, ⟨356, false, (614257/1000000)⟩, ⟨25, true, (82229/250000)⟩, ⟨479, true, (146289/1000000)⟩, ⟨157, true, (45197/200000)⟩, ⟨347, true, (61359/500000)⟩, ⟨567, true, (18787/125000)⟩, ⟨78, true, (42043/250000)⟩, ⟨38, true, (5893/50000)⟩, ⟨578, true, (1231/10000)⟩, ⟨146, true, (88937/500000)⟩, ⟨59, true, (65933/500000)⟩, ⟨36, true, (166657/1000000)⟩, ⟨189, true, (78969/200000)⟩, ⟨468, true, (164453/500000)⟩, ⟨235, true, (343961/1000000)⟩, ⟨45, true, (212191/500000)⟩, ⟨57, false, (272931/500000)⟩, ⟨89, true, (707047/1000000)⟩, ⟨58, true, (707047/1000000)⟩, ⟨35, true, (743143/1000000)⟩, ⟨367, true, (143293/1000000)⟩, ⟨237, true, (157961/1000000)⟩, ⟨456, true, (119191/500000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨79, false, (612601/1000000)⟩, ⟨568, false, (77883/125000)⟩, ⟨158, false, (81315884389/100000000000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨89, false, (875683/1000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 26, 29, 30, 31, 35, 36, 38, 39, 40, 42, 43, 45, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [41, 30, 59, 61, 7, 26], ⟨68, true, (150243/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [25, 14, 57, 60, 63, 23, 30], ⟨236, true, (18353/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [41, 7, 1, 61, 20, 27], ⟨69, true, (48857/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [42, 8, 2, 62, 60, 48, 23], ⟨169, true, (1954/15625)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [37, 5, 1, 60, 19, 36, 35], ⟨368, true, (144933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [43, 5, 2, 4, 28, 53, 52], ⟨456, true, (4771/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 16, 55, 18, 56, 23, 2], ⟨167, true, (108979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [15, 20, 35, 58, 59, 55, 28], ⟨478, true, (32179/250000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (32179/250000)⟩, ⟨167, true, (108979/1000000)⟩, ⟨456, true, (4771/20000)⟩, ⟨368, true, (144933/1000000)⟩, ⟨169, true, (1954/15625)⟩, ⟨69, true, (48857/500000)⟩, ⟨236, true, (18353/125000)⟩, ⟨68, true, (150243/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 52, 24, 19, 12, 58, 3], ⟨367, true, (8957/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 11, 25, 22, 36, 28, 24], ⟨37, true, (14693/62500)⟩⟩, ⟨.polynomial 52, [66, 1], ⟨35, true, (371581/500000)⟩⟩, ⟨.polynomial 53, [67, 13], ⟨58, true, (44191/62500)⟩⟩, ⟨.polynomial 54, [68, 14], ⟨89, true, (44191/62500)⟩⟩, ⟨.polynomial 55, [59, 6], ⟨124, true, (708829/1000000)⟩⟩, ⟨.polynomial 0, [56, 4, 65], ⟨57, false, (272913/500000)⟩⟩, ⟨.polynomial 1, [76, 74, 9], ⟨45, true, (8491/20000)⟩⟩]
def state75 : List Endpoint := [⟨45, true, (8491/20000)⟩, ⟨57, false, (272913/500000)⟩, ⟨124, true, (708829/1000000)⟩, ⟨89, true, (44191/62500)⟩, ⟨58, true, (44191/62500)⟩, ⟨35, true, (371581/500000)⟩, ⟨37, true, (14693/62500)⟩, ⟨367, true, (8957/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨45, true, (8491/20000)⟩, ⟨57, false, (272913/500000)⟩, ⟨124, true, (708829/1000000)⟩, ⟨89, true, (44191/62500)⟩, ⟨58, true, (44191/62500)⟩, ⟨35, true, (371581/500000)⟩, ⟨37, true, (14693/62500)⟩, ⟨478, true, (32179/250000)⟩, ⟨456, true, (4771/20000)⟩, ⟨169, true, (1954/15625)⟩, ⟨69, true, (48857/500000)⟩, ⟨236, true, (18353/125000)⟩, ⟨679, true, (32029/200000)⟩, ⟨678, true, (53603/500000)⟩, ⟨37, false, (222309/500000)⟩, ⟨57, true, (42037/125000)⟩, ⟨356, false, (614257/1000000)⟩, ⟨25, true, (82229/250000)⟩, ⟨78, true, (42043/250000)⟩, ⟨38, true, (5893/50000)⟩, ⟨389, true, (60457/200000)⟩, ⟨378, true, (23257/200000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨289, false, (172925817409/200000000000)⟩, ⟨58, false, (875683/1000000)⟩, ⟨48, false, (368769/500000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨35, false, (436957/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 17, 18, 19, 22, 24, 25, 30, 31, 47, 48, 52, 53, 55, 56, 57, 58, 59, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 57, [41, 18, 7], ⟨48, true, (6092/15625)⟩⟩, ⟨.polynomial 61, [39, 11, 13], ⟨79, true, (350859/1000000)⟩⟩, ⟨.polynomial 63, [13, 38, 34], ⟨123, true, (41603/125000)⟩⟩, ⟨.polynomial 64, [39, 38, 12], ⟨129, true, (19441/62500)⟩⟩, ⟨.polynomial 81, [47, 8, 21, 23, 31], ⟨28, true, (59801/500000)⟩⟩, ⟨.polynomial 82, [10, 43, 11, 45, 6], ⟨36, true, (83339/500000)⟩⟩, ⟨.polynomial 5, [48, 10, 5, 46, 32], ⟨68, true, (75123/500000)⟩⟩, ⟨.polynomial 16, [22, 38, 5, 40, 21], ⟨579, true, (143731/1000000)⟩⟩]
def state76 : List Endpoint := [⟨579, true, (143731/1000000)⟩, ⟨68, true, (75123/500000)⟩, ⟨36, true, (83339/500000)⟩, ⟨28, true, (59801/500000)⟩, ⟨129, true, (19441/62500)⟩, ⟨123, true, (41603/125000)⟩, ⟨79, true, (350859/1000000)⟩, ⟨48, true, (6092/15625)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 17, [3, 28, 11, 45, 31], ⟨38, true, (23573/200000)⟩⟩, ⟨.polynomial 18, [0, 39, 13, 43, 34], ⟨358, true, (52009/500000)⟩⟩, ⟨.polynomial 71, [48, 0, 23, 15, 3, 43, 26], ⟨78, true, (168199/1000000)⟩⟩, ⟨.polynomial 72, [11, 32, 41, 17, 10, 44, 35], ⟨347, true, (122751/1000000)⟩⟩, ⟨.polynomial 85, [12, 40, 42, 10, 11, 4, 36], ⟨479, true, (29269/200000)⟩⟩, ⟨.polynomial 37, [7, 52, 45], ⟨13, true, (176339/500000)⟩⟩, ⟨.polynomial 41, [55, 3, 21], ⟨48, true, (77983/200000)⟩⟩, ⟨.polynomial 46, [48, 46, 7], ⟨359, true, (329731/1000000)⟩⟩]
def state77 : List Endpoint := [⟨359, true, (329731/1000000)⟩, ⟨48, true, (77983/200000)⟩, ⟨13, true, (176339/500000)⟩, ⟨479, true, (29269/200000)⟩, ⟨347, true, (122751/1000000)⟩, ⟨78, true, (168199/1000000)⟩, ⟨358, true, (52009/500000)⟩, ⟨38, true, (23573/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨359, true, (329731/1000000)⟩, ⟨48, true, (77983/200000)⟩, ⟨13, true, (176339/500000)⟩, ⟨479, true, (29269/200000)⟩, ⟨347, true, (122751/1000000)⟩, ⟨78, true, (168199/1000000)⟩, ⟨129, true, (19441/62500)⟩, ⟨123, true, (41603/125000)⟩, ⟨124, true, (708829/1000000)⟩, ⟨89, true, (44191/62500)⟩, ⟨58, true, (44191/62500)⟩, ⟨35, true, (371581/500000)⟩, ⟨456, true, (4771/20000)⟩, ⟨349, false, (14802809107/20000000000)⟩, ⟨45, false, (169747734933/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 12, 13, 18, 19, 20, 21, 24, 38, 42, 45, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [14, 12, 23, 25, 1, 10], ⟨68, true, (150249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [14, 4, 17, 5, 8, 9, 7], ⟨127, true, (365341/1000000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (365341/1000000)⟩, ⟨68, true, (150249/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-371581/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-176339/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-77983/200000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-44191/62500),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-44191/62500),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-41603/125000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-19441/62500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-329731/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-150249/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-168199/1000000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-365341/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (371581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((371581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (176339/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((176339/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (77983/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((77983/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (44191/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((44191/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (44191/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((44191/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨123, true, (41603/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((41603/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (19441/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((19441/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (329731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((329731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (150249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((150249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (168199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((168199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (365341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((365341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((124391/1000000),(457739/1000000)), ((63097/500000),(30463/62500)), ((316429/500000),(436903/500000)), ((257153/500000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(17227/20000)), ((28883/200000),(214561/500000)), ((3433/12500),(153147/250000)), ((56341/125000),(390403/500000)), ((29259/100000),(679881/1000000)), ((807501/1000000),1), ((124391/1000000),(22607/50000)), ((203097/1000000),(21763/40000)), ((831447/1000000),1)]

def box0 : Box := [((124361/1000000),(229147/500000)), ((25219/200000),(245061/500000)), ((315361/500000),(436957/500000)), ((64279/125000),(172371/200000)), ((509993/1000000),(436957/500000)), ((310101/500000),(172371/200000)), ((17941/125000),(433449/1000000)), ((68123/250000),(309053/500000)), ((221669/500000),(78113/100000)), ((72301/250000),(682023/1000000)), ((403723/500000),1), ((124361/1000000),(454921/1000000)), ((20071/100000),(548893/1000000)), ((25981/31250),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124361/1000000)⟩, ⟨1,2,true,(315361/500000)⟩, ⟨2,0,false,(229147/500000)⟩, ⟨3,3,true,(64279/125000)⟩, ⟨4,11,false,(454921/1000000)⟩, ⟨5,10,true,(403723/500000)⟩, ⟨5,13,true,(25981/31250)⟩, ⟨6,11,true,(124361/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124361/1000000),(229147/500000)), ((25219/200000),(487743/1000000)), ((315361/500000),(436949/500000)), ((64279/125000),(172371/200000)), ((509993/1000000),(436957/500000)), ((310101/500000),(861413/1000000)), ((17941/125000),(433449/1000000)), ((27461/100000),(153379/250000)), ((221669/500000),(78113/100000)), ((3657/12500),(682023/1000000)), ((403723/500000),1), ((124361/1000000),(454921/1000000)), ((25357/125000),(544183/1000000)), ((25981/31250),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(487743/1000000)⟩, ⟨8,12,true,(25357/125000)⟩, ⟨9,2,false,(436949/500000)⟩, ⟨10,12,false,(544183/1000000)⟩, ⟨11,5,false,(861413/1000000)⟩, ⟨12,7,false,(153379/250000)⟩, ⟨13,7,true,(27461/100000)⟩, ⟨14,9,true,(3657/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124361/1000000),(229147/500000)), ((25219/200000),(487743/1000000)), ((315361/500000),(436911/500000)), ((64279/125000),(861413/1000000)), ((509993/1000000),(436949/500000)), ((310101/500000),(861413/1000000)), ((144249/1000000),(42937/100000)), ((27461/100000),(153379/250000)), ((450377/1000000),(780909/1000000)), ((3657/12500),(680439/1000000)), ((403723/500000),1), ((124361/1000000),(454921/1000000)), ((25357/125000),(544183/1000000)), ((25981/31250),1)]
def cutGroup2 : List Cut := [⟨15,6,true,(144249/1000000)⟩, ⟨16,6,false,(42937/100000)⟩, ⟨17,8,false,(780909/1000000)⟩, ⟨18,8,true,(450377/1000000)⟩, ⟨19,9,false,(680439/1000000)⟩, ⟨20,3,false,(861413/1000000)⟩, ⟨21,4,false,(436949/500000)⟩, ⟨22,2,false,(436911/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124391/1000000),(229147/500000)), ((126181/1000000),(487743/1000000)), ((632621/1000000),(436911/500000)), ((64279/125000),(430697/500000)), ((64279/125000),(436911/500000)), ((155067/250000),(430697/500000)), ((144249/1000000),(42937/100000)), ((27461/100000),(153379/250000)), ((450377/1000000),(780909/1000000)), ((3657/12500),(680439/1000000)), ((403723/500000),1), ((124361/1000000),(454921/1000000)), ((25357/125000),(544183/1000000)), ((25981/31250),1)]
def cutGroup3 : List Cut := [⟨23,4,false,(436911/500000)⟩, ⟨24,3,false,(430697/500000)⟩, ⟨25,5,false,(430697/500000)⟩, ⟨26,1,true,(126181/1000000)⟩, ⟨27,5,true,(155067/250000)⟩, ⟨28,4,true,(64279/125000)⟩, ⟨0,0,true,(124391/1000000)⟩, ⟨1,2,true,(632621/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124391/1000000),(457791/1000000)), ((126181/1000000),(121861/250000)), ((632621/1000000),(436911/500000)), ((128569/250000),(430697/500000)), ((64279/125000),(436911/500000)), ((155067/250000),(430697/500000)), ((144249/1000000),(42937/100000)), ((27461/100000),(153379/250000)), ((450377/1000000),(780909/1000000)), ((3657/12500),(680439/1000000)), ((807483/1000000),1), ((124391/1000000),(56521/125000)), ((20307/100000),(544183/1000000)), ((83143/100000),1)]
def cutGroup4 : List Cut := [⟨2,0,false,(457791/1000000)⟩, ⟨3,3,true,(128569/250000)⟩, ⟨4,11,false,(56521/125000)⟩, ⟨5,10,true,(807483/1000000)⟩, ⟨5,13,true,(83143/100000)⟩, ⟨6,11,true,(124391/1000000)⟩, ⟨7,1,false,(121861/250000)⟩, ⟨8,12,true,(20307/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124391/1000000),(457791/1000000)), ((126181/1000000),(121861/250000)), ((632621/1000000),(436911/500000)), ((128569/250000),(430697/500000)), ((64279/125000),(436911/500000)), ((155067/250000),(17227/20000)), ((14439/100000),(214577/500000)), ((3433/12500),(612731/1000000)), ((450377/1000000),(390411/500000)), ((29259/100000),(680439/1000000)), ((807483/1000000),1), ((124391/1000000),(56521/125000)), ((20307/100000),(544091/1000000)), ((83143/100000),1)]
def cutGroup5 : List Cut := [⟨10,12,false,(544091/1000000)⟩, ⟨11,5,false,(17227/20000)⟩, ⟨12,7,false,(612731/1000000)⟩, ⟨13,7,true,(3433/12500)⟩, ⟨14,9,true,(29259/100000)⟩, ⟨15,6,true,(14439/100000)⟩, ⟨16,6,false,(214577/500000)⟩, ⟨17,8,false,(390411/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124391/1000000),(457791/1000000)), ((63097/500000),(121861/250000)), ((632621/1000000),(436903/500000)), ((128569/250000),(17227/20000)), ((128569/250000),(436903/500000)), ((620279/1000000),(17227/20000)), ((14439/100000),(214577/500000)), ((3433/12500),(612731/1000000)), ((450651/1000000),(390411/500000)), ((29259/100000),(339967/500000)), ((807483/1000000),1), ((124391/1000000),(56521/125000)), ((20307/100000),(544091/1000000)), ((83143/100000),1)]
def cutGroup6 : List Cut := [⟨18,8,true,(450651/1000000)⟩, ⟨19,9,false,(339967/500000)⟩, ⟨20,3,false,(17227/20000)⟩, ⟨22,2,false,(436903/500000)⟩, ⟨23,4,false,(436903/500000)⟩, ⟨26,1,true,(63097/500000)⟩, ⟨27,5,true,(620279/1000000)⟩, ⟨28,4,true,(128569/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124391/1000000),(457739/1000000)), ((63097/500000),(30463/62500)), ((316429/500000),(436903/500000)), ((257153/500000),(17227/20000)), ((128569/250000),(436903/500000)), ((620279/1000000),(17227/20000)), ((14439/100000),(214577/500000)), ((3433/12500),(612731/1000000)), ((450651/1000000),(390411/500000)), ((29259/100000),(339967/500000)), ((807501/1000000),1), ((124391/1000000),(22607/50000)), ((203097/1000000),(544091/1000000)), ((831447/1000000),1)]
def cutGroup7 : List Cut := [⟨1,2,true,(316429/500000)⟩, ⟨2,0,false,(457739/1000000)⟩, ⟨3,3,true,(257153/500000)⟩, ⟨4,11,false,(22607/50000)⟩, ⟨5,10,true,(807501/1000000)⟩, ⟨5,13,true,(831447/1000000)⟩, ⟨7,1,false,(30463/62500)⟩, ⟨8,12,true,(203097/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨10,12,false,(21763/40000)⟩, ⟨12,7,false,(153147/250000)⟩, ⟨15,6,true,(28883/200000)⟩, ⟨16,6,false,(214561/500000)⟩, ⟨17,8,false,(390403/500000)⟩, ⟨18,8,true,(56341/125000)⟩, ⟨19,9,false,(679881/1000000)⟩, ⟨28,4,true,(257153/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppmmppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppmp
