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

/-! The scalar contradiction of the HA/RE route Rmpppmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨148, false, (748853/1000000)⟩, ⟨138, false, (158810059749/250000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨14, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (297260634569/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (49774711853/500000000000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (163721374071/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (86674286577/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (168497569653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((168497569653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (164921095551/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((164921095551/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (134129354419/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((134129354419/200000000000))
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
    cap_seed hs (3,1,8) false (158810059749/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((158810059749/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (182463/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((182463/250000))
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
    cap_seed hs (2,4,5) true (343635126983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((343635126983/500000000000))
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
    cap_seed hs (2,3,5) true (75163/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((75163/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65585505051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65585505051/100000000000))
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
    cap_seed hs (0,5,9) true (39971986947/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((39971986947/62500000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (297260634569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-297260634569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (163721374071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-163721374071/500000000000))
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
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 5 8 9
def clause : Clause := [[(-1,[58, 129]), (-1,[589, 12]), (1,[89, 125]), (-1,[59, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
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
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 8 2 5 1 9
def clause : Clause := [[(-1,[125, 789]), (-1,[159, 278]), (-1,[129, 578]), (1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(1,[36, 567]), (-1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (-1,[127, 378]), (1,[278, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(-1,[25, 67]), (1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.supportPent (6,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(1,[37, 567]), (-1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(-1,[367, 789]), (-1,[378, 679]), (1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    signed_clause hs C104.terms (by
      have h := p.upper_area.2
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 82, 45], ⟨45, true, (285549/1000000)⟩⟩, ⟨.polynomial 1, [22, 82, 36], ⟨78, false, (126069/250000)⟩⟩, ⟨.polynomial 2, [99, 82, 97, 90, 29], ⟨28, true, (103319/1000000)⟩⟩, ⟨.polynomial 3, [94, 85, 93, 89, 27], ⟨36, true, (140777/1000000)⟩⟩, ⟨.polynomial 4, [94, 80, 93, 83, 29], ⟨15, true, (54101/500000)⟩⟩, ⟨.polynomial 5, [91, 85, 89, 87, 29], ⟨68, true, (6581/50000)⟩⟩, ⟨.polynomial 6, [103, 57, 96, 76, 22], ⟨38, true, (3043/31250)⟩⟩, ⟨.polynomial 7, [78, 61, 77, 63, 11], ⟨234, true, (114863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (114863/1000000)⟩, ⟨38, true, (3043/31250)⟩, ⟨68, true, (6581/50000)⟩, ⟨15, true, (54101/500000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨28, true, (103319/1000000)⟩, ⟨78, false, (126069/250000)⟩, ⟨45, true, (285549/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [79, 62, 78, 64, 25], ⟨138, true, (111253/1000000)⟩⟩, ⟨.polynomial 8, [96, 76, 94, 78, 40], ⟨147, true, (133483/1000000)⟩⟩, ⟨.polynomial 9, [2, 52, 79, 64, 18], ⟨248, true, (110693/1000000)⟩⟩, ⟨.polynomial 10, [92, 62, 91, 63, 38], ⟨578, true, (103319/1000000)⟩⟩, ⟨.polynomial 11, [7, 46, 92, 49, 13], ⟨59, true, (114879/1000000)⟩⟩, ⟨.polynomial 12, [82, 62, 76, 69, 28], ⟨146, true, (170099/1000000)⟩⟩, ⟨.polynomial 13, [80, 63, 77, 67, 29], ⟨156, true, (119073/1000000)⟩⟩, ⟨.polynomial 14, [86, 52, 75, 68, 26], ⟨139, true, (25501/125000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (25501/125000)⟩, ⟨156, true, (119073/1000000)⟩, ⟨146, true, (170099/1000000)⟩, ⟨59, true, (114879/1000000)⟩, ⟨578, true, (103319/1000000)⟩, ⟨248, true, (110693/1000000)⟩, ⟨147, true, (133483/1000000)⟩, ⟨138, true, (111253/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [85, 53, 76, 62, 27], ⟨149, true, (120917/1000000)⟩⟩, ⟨.polynomial 16, [78, 54, 77, 55, 28], ⟨189, true, (26307/200000)⟩⟩, ⟨.polynomial 17, [99, 50, 91, 6, 16], ⟨579, true, (108617/1000000)⟩⟩, ⟨.polynomial 18, [12, 63, 99, 73, 41], ⟨358, true, (2457/25000)⟩⟩, ⟨.polynomial 19, [91, 106, 69, 116, 83, 111, 43], ⟨236, true, (56177/500000)⟩⟩, ⟨.polynomial 20, [69, 8, 53, 111, 68, 102, 42], ⟨379, true, (115457/1000000)⟩⟩, ⟨.polynomial 21, [55, 14, 0, 91, 6, 89, 34], ⟨137, true, (7933/62500)⟩⟩, ⟨.polynomial 22, [55, 92, 5, 90, 56, 12, 35], ⟨178, true, (25167/250000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (25167/250000)⟩, ⟨137, true, (7933/62500)⟩, ⟨379, true, (115457/1000000)⟩, ⟨236, true, (56177/500000)⟩, ⟨358, true, (2457/25000)⟩, ⟨579, true, (108617/1000000)⟩, ⟨189, true, (26307/200000)⟩, ⟨149, true, (120917/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [104, 84, 58, 118, 11, 85, 35], ⟨89, true, (151987/500000)⟩⟩, ⟨.polynomial 24, [115, 83, 75, 118, 12, 4, 50], ⟨256, true, (30909/250000)⟩⟩, ⟨.polynomial 25, [111, 76, 99, 83, 109, 78, 53], ⟨479, true, (24703/250000)⟩⟩, ⟨.polynomial 26, [59, 117, 2, 79, 100, 7, 32], ⟨78, true, (82367/500000)⟩⟩, ⟨.polynomial 27, [27, 77, 110, 84, 114, 81, 54], ⟨456, true, (184823/1000000)⟩⟩, ⟨.polynomial 28, [111, 6, 104, 82, 110, 78, 55], ⟨567, true, (130201/1000000)⟩⟩, ⟨.polynomial 29, [10, 108, 110, 79, 23, 15, 57], ⟨168, true, (12171/125000)⟩⟩, ⟨.polynomial 30, [127, 7, 98, 108, 116, 92, 34], ⟨27, true, (106803/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (106803/1000000)⟩, ⟨168, true, (12171/125000)⟩, ⟨567, true, (130201/1000000)⟩, ⟨456, true, (184823/1000000)⟩, ⟨78, true, (82367/500000)⟩, ⟨479, true, (24703/250000)⟩, ⟨256, true, (30909/250000)⟩, ⟨89, true, (151987/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [129, 68, 104, 106, 122, 90, 62], ⟨369, true, (72751/500000)⟩⟩, ⟨.polynomial 32, [97, 107, 113, 91, 30, 69, 63], ⟨689, true, (14691/100000)⟩⟩, ⟨.polynomial 33, [26, 10, 103, 82, 105, 73, 42], ⟨278, true, (58477/500000)⟩⟩, ⟨.polynomial 34, [104, 67, 18, 0, 95, 74, 47], ⟨178, true, (30243/250000)⟩⟩, ⟨.polynomial 35, [133, 17, 108, 109, 131, 14, 63], ⟨279, true, (17149/125000)⟩⟩, ⟨.polynomial 36, [127, 69, 17, 110, 30, 18, 58], ⟨379, true, (14627/125000)⟩⟩, ⟨.polynomial 37, [128, 70, 90, 13, 119, 85, 38], ⟨37, true, (88101/500000)⟩⟩, ⟨.polynomial 38, [7, 124, 106], ⟨24, true, (292803/1000000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (292803/1000000)⟩, ⟨37, true, (88101/500000)⟩, ⟨379, true, (14627/125000)⟩, ⟨279, true, (17149/125000)⟩, ⟨178, true, (30243/250000)⟩, ⟨278, true, (58477/500000)⟩, ⟨689, true, (14691/100000)⟩, ⟨369, true, (72751/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (292803/1000000)⟩, ⟨37, true, (88101/500000)⟩, ⟨379, true, (14627/125000)⟩, ⟨279, true, (17149/125000)⟩, ⟨178, true, (30243/250000)⟩, ⟨278, true, (58477/500000)⟩, ⟨689, true, (14691/100000)⟩, ⟨369, true, (72751/500000)⟩, ⟨27, true, (106803/1000000)⟩, ⟨168, true, (12171/125000)⟩, ⟨567, true, (130201/1000000)⟩, ⟨456, true, (184823/1000000)⟩, ⟨78, true, (82367/500000)⟩, ⟨479, true, (24703/250000)⟩, ⟨256, true, (30909/250000)⟩, ⟨236, true, (56177/500000)⟩, ⟨358, true, (2457/25000)⟩, ⟨579, true, (108617/1000000)⟩, ⟨149, true, (120917/1000000)⟩, ⟨139, true, (25501/125000)⟩, ⟨146, true, (170099/1000000)⟩, ⟨59, true, (114879/1000000)⟩, ⟨578, true, (103319/1000000)⟩, ⟨147, true, (133483/1000000)⟩, ⟨138, true, (111253/1000000)⟩, ⟨38, true, (3043/31250)⟩, ⟨68, true, (6581/50000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨28, true, (103319/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨148, false, (748853/1000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨18, false, (748853/1000000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨14, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34, 36, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 77, 79, 80, 81, 83, 84, 86, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 120, 122, 125, 126, 130, 132, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [97, 92, 14], ⟨25, true, (77409/250000)⟩⟩, ⟨.polynomial 40, [2, 94, 73], ⟨34, true, (181101/500000)⟩⟩, ⟨.polynomial 41, [29, 92, 70], ⟨13, true, (326777/1000000)⟩⟩, ⟨.polynomial 42, [30, 90, 10], ⟨39, true, (379279/1000000)⟩⟩, ⟨.polynomial 43, [98, 96, 15], ⟨45, true, (370823/1000000)⟩⟩, ⟨.polynomial 44, [99, 95, 25], ⟨14, true, (356099/1000000)⟩⟩, ⟨.polynomial 45, [99, 18, 68], ⟨48, true, (175367/500000)⟩⟩, ⟨.polynomial 46, [99, 95, 17], ⟨57, true, (316201/1000000)⟩⟩]
def state5 : List Endpoint := [⟨57, true, (316201/1000000)⟩, ⟨48, true, (175367/500000)⟩, ⟨14, true, (356099/1000000)⟩, ⟨45, true, (370823/1000000)⟩, ⟨39, true, (379279/1000000)⟩, ⟨13, true, (326777/1000000)⟩, ⟨34, true, (181101/500000)⟩, ⟨25, true, (77409/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [98, 34, 17], ⟨18, true, (80497/250000)⟩⟩, ⟨.polynomial 48, [24, 88, 77], ⟨123, true, (149177/500000)⟩⟩, ⟨.polynomial 49, [51, 91, 33], ⟨127, false, (323047/500000)⟩⟩, ⟨.polynomial 50, [92, 14, 24], ⟨249, true, (82251/250000)⟩⟩, ⟨.polynomial 51, [92, 17, 34], ⟨258, true, (313273/1000000)⟩⟩, ⟨.polynomial 52, [85, 15, 26], ⟨349, true, (77207/250000)⟩⟩, ⟨.polynomial 53, [83, 16, 31], ⟨359, true, (318633/1000000)⟩⟩, ⟨.polynomial 54, [37, 32, 75], ⟨589, true, (38117/125000)⟩⟩]
def state6 : List Endpoint := [⟨589, true, (38117/125000)⟩, ⟨359, true, (318633/1000000)⟩, ⟨349, true, (77207/250000)⟩, ⟨258, true, (313273/1000000)⟩, ⟨249, true, (82251/250000)⟩, ⟨127, false, (323047/500000)⟩, ⟨123, true, (149177/500000)⟩, ⟨18, true, (80497/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [9, 75], ⟨248, true, (59157/500000)⟩⟩, ⟨.polynomial 56, [11, 69], ⟨15, true, (23357/200000)⟩⟩, ⟨.polynomial 57, [8, 7], ⟨237, true, (109923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [78, 100, 112, 27, 77, 71], ⟨57, false, (592341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [79, 101, 113, 28, 14, 103], ⟨147, true, (7203/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [79, 35, 113, 118, 80, 63], ⟨246, false, (147941/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [80, 36, 114, 119, 111, 99, 83], ⟨169, true, (118387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 98, 110, 120, 118, 108, 8], ⟨356, true, (14371/40000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (14371/40000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨246, false, (147941/250000)⟩, ⟨147, true, (7203/50000)⟩, ⟨57, false, (592341/1000000)⟩, ⟨237, true, (109923/1000000)⟩, ⟨15, true, (23357/200000)⟩, ⟨248, true, (59157/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 99, 111, 121, 25, 5, 26], ⟨367, true, (61439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 100, 112, 122, 17, 105, 42], ⟨567, true, (2112/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [83, 101, 113, 123, 38, 31, 86], ⟨678, true, (21979/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [82, 96, 19, 28, 52, 76], ⟨78, false, (53963/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [83, 97, 20, 29, 25, 62], ⟨137, false, (86383/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 98, 21, 30, 11, 99], ⟨157, true, (98677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 99, 22, 31, 121, 46], ⟨578, true, (13647/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [86, 100, 23, 32, 22, 55, 61], ⟨178, false, (182487/500000)⟩⟩]
def state8 : List Endpoint := [⟨178, false, (182487/500000)⟩, ⟨578, true, (13647/125000)⟩, ⟨157, true, (98677/500000)⟩, ⟨137, false, (86383/200000)⟩, ⟨78, false, (53963/125000)⟩, ⟨678, true, (21979/200000)⟩, ⟨567, true, (2112/15625)⟩, ⟨367, true, (61439/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 101, 24, 33, 121, 51, 93], ⟨179, true, (133077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 101, 123, 60, 119, 35, 0], ⟨679, true, (17929/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [86, 45, 126, 128, 32, 129], ⟨36, true, (1143/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [87, 46, 127, 129, 28, 126], ⟨68, true, (141323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [88, 47, 128, 130, 91, 110], ⟨356, false, (622069/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [17, 11, 125, 129, 65, 24, 42], ⟨268, true, (138423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 47, 2, 128, 137, 28, 122], ⟨236, true, (65877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 107, 118, 0, 27, 25, 57], ⟨469, true, (177069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (177069/1000000)⟩, ⟨236, true, (65877/500000)⟩, ⟨268, true, (138423/1000000)⟩, ⟨356, false, (622069/1000000)⟩, ⟨68, true, (141323/1000000)⟩, ⟨36, true, (1143/8000)⟩, ⟨679, true, (17929/125000)⟩, ⟨179, true, (133077/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 60, 119, 122, 124, 111, 64], ⟨368, true, (24709/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 20, 119, 122, 125, 112, 65], ⟨378, true, (18989/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [20, 106, 118, 123, 119, 60, 19], ⟨179, true, (72013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [78, 56, 45, 115, 33, 126, 120], ⟨127, true, (85577/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 18, 19, 113, 115, 110, 107], ⟨478, true, (120807/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [77, 49, 0, 24, 110, 106, 29], ⟨579, true, (133771/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [77, 106, 59, 1, 46, 74, 142], ⟨27, true, (161241/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [78, 107, 60, 2, 129, 9, 122], ⟨267, true, (25097/200000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (25097/200000)⟩, ⟨27, true, (161241/1000000)⟩, ⟨579, true, (133771/1000000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨127, true, (85577/250000)⟩, ⟨179, true, (72013/500000)⟩, ⟨378, true, (18989/200000)⟩, ⟨368, true, (24709/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨267, true, (25097/200000)⟩, ⟨27, true, (161241/1000000)⟩, ⟨579, true, (133771/1000000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨127, true, (85577/250000)⟩, ⟨179, true, (72013/500000)⟩, ⟨378, true, (18989/200000)⟩, ⟨368, true, (24709/250000)⟩, ⟨469, true, (177069/1000000)⟩, ⟨236, true, (65877/500000)⟩, ⟨268, true, (138423/1000000)⟩, ⟨68, true, (141323/1000000)⟩, ⟨36, true, (1143/8000)⟩, ⟨679, true, (17929/125000)⟩, ⟨178, false, (182487/500000)⟩, ⟨578, true, (13647/125000)⟩, ⟨157, true, (98677/500000)⟩, ⟨137, false, (86383/200000)⟩, ⟨78, false, (53963/125000)⟩, ⟨678, true, (21979/200000)⟩, ⟨567, true, (2112/15625)⟩, ⟨356, true, (14371/40000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨248, true, (59157/500000)⟩, ⟨123, true, (149177/500000)⟩, ⟨14, true, (356099/1000000)⟩, ⟨45, true, (370823/1000000)⟩, ⟨39, true, (379279/1000000)⟩, ⟨25, true, (77409/250000)⟩, ⟨379, true, (14627/125000)⟩, ⟨178, true, (30243/250000)⟩, ⟨689, true, (14691/100000)⟩, ⟨369, true, (72751/500000)⟩, ⟨168, true, (12171/125000)⟩, ⟨78, true, (82367/500000)⟩, ⟨479, true, (24703/250000)⟩, ⟨358, true, (2457/25000)⟩, ⟨139, true, (25501/125000)⟩, ⟨146, true, (170099/1000000)⟩, ⟨59, true, (114879/1000000)⟩, ⟨138, true, (111253/1000000)⟩, ⟨38, true, (3043/31250)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨14, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 31, 38, 42, 43, 44, 47, 50, 52, 54, 55, 57, 60, 61, 64, 67, 68, 69, 72, 73, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 127, 128, 129, 131, 132, 133, 135, 136, 137, 138, 140, 141, 142, 143, 144, 145, 146, 147] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [44, 71, 35, 3, 81, 40, 37], ⟨137, true, (182643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [45, 72, 36, 4, 39, 34, 23], ⟨167, true, (2781/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 32, 17, 18, 91, 26, 90], ⟨237, true, (5899/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 74, 5, 18, 100, 44, 30], ⟨37, true, (56341/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 75, 6, 19, 25, 11, 36], ⟨367, true, (142331/1000000)⟩⟩, ⟨.polynomial 58, [92, 54], ⟨249, true, (398737/1000000)⟩⟩, ⟨.polynomial 59, [97, 1], ⟨35, true, (742181/1000000)⟩⟩, ⟨.polynomial 60, [98, 26], ⟨58, true, (141949/200000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (141949/200000)⟩, ⟨35, true, (742181/1000000)⟩, ⟨249, true, (398737/1000000)⟩, ⟨367, true, (142331/1000000)⟩, ⟨37, true, (56341/250000)⟩, ⟨237, true, (5899/40000)⟩, ⟨167, true, (2781/25000)⟩, ⟨137, true, (182643/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [81, 6], ⟨124, true, (71109/100000)⟩⟩, ⟨.polynomial 62, [10, 104, 95], ⟨24, true, (347241/1000000)⟩⟩, ⟨.polynomial 63, [6, 105, 90], ⟨34, true, (102841/250000)⟩⟩, ⟨.polynomial 64, [77, 7, 88], ⟨57, false, (557451/1000000)⟩⟩, ⟨.polynomial 65, [24, 105, 88], ⟨13, true, (2631/8000)⟩⟩, ⟨.polynomial 66, [108, 47, 16], ⟨48, true, (378541/1000000)⟩⟩, ⟨.polynomial 67, [110, 104, 22], ⟨49, true, (363069/1000000)⟩⟩, ⟨.polynomial 68, [109, 106, 35], ⟨57, true, (20073/62500)⟩⟩]
def state12 : List Endpoint := [⟨57, true, (20073/62500)⟩, ⟨49, true, (363069/1000000)⟩, ⟨48, true, (378541/1000000)⟩, ⟨13, true, (2631/8000)⟩, ⟨57, false, (557451/1000000)⟩, ⟨34, true, (102841/250000)⟩, ⟨24, true, (347241/1000000)⟩, ⟨124, true, (71109/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [109, 107, 14], ⟨17, true, (7431/25000)⟩⟩, ⟨.polynomial 70, [108, 107, 30], ⟨79, true, (41179/125000)⟩⟩, ⟨.polynomial 71, [29, 108, 49], ⟨89, true, (381233/1000000)⟩⟩, ⟨.polynomial 72, [16, 104, 96], ⟨235, true, (13339/40000)⟩⟩, ⟨.polynomial 73, [29, 104, 96], ⟨123, true, (158877/500000)⟩⟩, ⟨.polynomial 74, [107, 21, 94], ⟨246, true, (62297/200000)⟩⟩, ⟨.polynomial 75, [106, 105, 44], ⟨129, true, (304387/1000000)⟩⟩, ⟨.polynomial 76, [103, 18, 96], ⟨346, true, (328331/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (328331/1000000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨246, true, (62297/200000)⟩, ⟨123, true, (158877/500000)⟩, ⟨235, true, (13339/40000)⟩, ⟨89, true, (381233/1000000)⟩, ⟨79, true, (41179/125000)⟩, ⟨17, true, (7431/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [101, 53, 26], ⟨359, true, (343787/1000000)⟩⟩, ⟨.polynomial 78, [98, 28, 44], ⟨468, true, (161851/500000)⟩⟩, ⟨.polynomial 79, [41, 28, 97], ⟨589, true, (335947/1000000)⟩⟩, ⟨.polynomial 2, [128, 19, 55, 68, 93], ⟨28, true, (109791/1000000)⟩⟩, ⟨.polynomial 4, [21, 120, 15, 67, 92], ⟨15, true, (12771/100000)⟩⟩, ⟨.polynomial 80, [22, 120, 25, 123, 17], ⟨36, true, (20177/125000)⟩⟩, ⟨.polynomial 5, [126, 22, 16, 124, 93], ⟨68, true, (29443/200000)⟩⟩, ⟨.polynomial 81, [10, 54, 119, 22, 81], ⟨234, true, (126073/1000000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (126073/1000000)⟩, ⟨68, true, (29443/200000)⟩, ⟨36, true, (20177/125000)⟩, ⟨15, true, (12771/100000)⟩, ⟨28, true, (109791/1000000)⟩, ⟨589, true, (335947/1000000)⟩, ⟨468, true, (161851/500000)⟩, ⟨359, true, (343787/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨234, true, (126073/1000000)⟩, ⟨68, true, (29443/200000)⟩, ⟨36, true, (20177/125000)⟩, ⟨15, true, (12771/100000)⟩, ⟨28, true, (109791/1000000)⟩, ⟨589, true, (335947/1000000)⟩, ⟨468, true, (161851/500000)⟩, ⟨359, true, (343787/1000000)⟩, ⟨346, true, (328331/1000000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨246, true, (62297/200000)⟩, ⟨123, true, (158877/500000)⟩, ⟨235, true, (13339/40000)⟩, ⟨89, true, (381233/1000000)⟩, ⟨79, true, (41179/125000)⟩, ⟨17, true, (7431/25000)⟩, ⟨57, true, (20073/62500)⟩, ⟨49, true, (363069/1000000)⟩, ⟨48, true, (378541/1000000)⟩, ⟨57, false, (557451/1000000)⟩, ⟨34, true, (102841/250000)⟩, ⟨24, true, (347241/1000000)⟩, ⟨124, true, (71109/100000)⟩, ⟨58, true, (141949/200000)⟩, ⟨35, true, (742181/1000000)⟩, ⟨249, true, (398737/1000000)⟩, ⟨37, true, (56341/250000)⟩, ⟨237, true, (5899/40000)⟩, ⟨137, true, (182643/1000000)⟩, ⟨267, true, (25097/200000)⟩, ⟨27, true, (161241/1000000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨127, true, (85577/250000)⟩, ⟨179, true, (72013/500000)⟩, ⟨378, true, (18989/200000)⟩, ⟨368, true, (24709/250000)⟩, ⟨268, true, (138423/1000000)⟩, ⟨178, false, (182487/500000)⟩, ⟨137, false, (86383/200000)⟩, ⟨78, false, (53963/125000)⟩, ⟨169, true, (118387/1000000)⟩, ⟨14, true, (356099/1000000)⟩, ⟨45, true, (370823/1000000)⟩, ⟨25, true, (77409/250000)⟩, ⟨178, true, (30243/250000)⟩, ⟨358, true, (2457/25000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨14, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 42, 46, 49, 50, 54, 57, 58, 60, 62, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [101, 45, 24, 90, 60], ⟨38, true, (103991/1000000)⟩⟩, ⟨.polynomial 82, [25, 84, 0, 86, 72], ⟨358, true, (99397/1000000)⟩⟩, ⟨.polynomial 7, [13, 85, 92, 86, 63], ⟨138, true, (29187/250000)⟩⟩, ⟨.polynomial 8, [44, 92, 99, 25, 77], ⟨147, true, (36601/250000)⟩⟩, ⟨.polynomial 10, [20, 2, 27, 85, 74], ⟨578, true, (22363/200000)⟩⟩, ⟨.polynomial 11, [8, 10, 28, 81, 52], ⟨59, true, (5283/40000)⟩⟩, ⟨.polynomial 12, [28, 86, 93, 90, 65], ⟨146, true, (172523/1000000)⟩⟩, ⟨.polynomial 14, [18, 83, 16, 89, 62], ⟨139, true, (224073/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (224073/1000000)⟩, ⟨146, true, (172523/1000000)⟩, ⟨59, true, (5283/40000)⟩, ⟨578, true, (22363/200000)⟩, ⟨147, true, (36601/250000)⟩, ⟨138, true, (29187/250000)⟩, ⟨358, true, (99397/1000000)⟩, ⟨38, true, (103991/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [30, 84, 17, 87, 63], ⟨149, true, (25349/200000)⟩⟩, ⟨.polynomial 17, [25, 84, 23, 4, 48], ⟨579, true, (154513/1000000)⟩⟩, ⟨.polynomial 18, [9, 88, 33, 93, 75], ⟨358, true, (101057/1000000)⟩⟩, ⟨.polynomial 83, [10, 86, 24, 45, 50], ⟨389, true, (106247/1000000)⟩⟩, ⟨.polynomial 19, [23, 109, 92, 33, 99, 32, 78], ⟨236, true, (16709/125000)⟩⟩, ⟨.polynomial 84, [93, 36, 48, 16, 10, 108, 83], ⟨168, true, (51087/500000)⟩⟩, ⟨.polynomial 20, [48, 8, 89, 38, 2, 30, 78], ⟨379, true, (132019/1000000)⟩⟩, ⟨.polynomial 85, [39, 24, 22, 115, 9, 26, 83], ⟨125, true, (179273/500000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (179273/500000)⟩, ⟨379, true, (132019/1000000)⟩, ⟨168, true, (51087/500000)⟩, ⟨236, true, (16709/125000)⟩, ⟨389, true, (106247/1000000)⟩, ⟨358, true, (101057/1000000)⟩, ⟨579, true, (154513/1000000)⟩, ⟨149, true, (25349/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [40, 102, 23, 115, 10, 3, 84], ⟨256, true, (227/1600)⟩⟩, ⟨.polynomial 25, [113, 24, 31, 102, 34, 98, 87], ⟨479, true, (12177/100000)⟩⟩, ⟨.polynomial 26, [93, 42, 31, 99, 32, 7, 67], ⟨78, true, (94381/500000)⟩⟩, ⟨.polynomial 27, [61, 99, 114, 103, 116, 101, 88], ⟨456, true, (98457/500000)⟩⟩, ⟨.polynomial 28, [115, 48, 112, 102, 36, 100, 89], ⟨567, true, (144081/1000000)⟩⟩, ⟨.polynomial 86, [12, 8, 30, 29, 46, 101, 78], ⟨369, true, (2757/15625)⟩⟩, ⟨.polynomial 87, [64, 56, 100, 48, 40, 103, 86], ⟨347, true, (104271/1000000)⟩⟩, ⟨.polynomial 88, [47, 63, 30, 117, 17, 103, 91], ⟨156, true, (78991/500000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (78991/500000)⟩, ⟨347, true, (104271/1000000)⟩, ⟨369, true, (2757/15625)⟩, ⟨567, true, (144081/1000000)⟩, ⟨456, true, (98457/500000)⟩, ⟨78, true, (94381/500000)⟩, ⟨479, true, (12177/100000)⟩, ⟨256, true, (227/1600)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [24, 68, 107, 56, 114, 20, 62], ⟨248, true, (7027/50000)⟩⟩, ⟨.polynomial 90, [16, 61, 34, 31, 50, 11, 82], ⟨689, true, (35943/200000)⟩⟩, ⟨.polynomial 33, [26, 70, 48, 60, 37, 57, 78], ⟨278, true, (34711/250000)⟩⟩, ⟨.polynomial 34, [49, 102, 18, 0, 36, 58, 83], ⟨178, true, (69661/500000)⟩⟩, ⟨.polynomial 91, [12, 103, 104, 1, 37, 23, 65], ⟨259, true, (109997/500000)⟩⟩, ⟨.polynomial 35, [130, 19, 41, 43, 72, 14, 99], ⟨279, true, (37703/200000)⟩⟩, ⟨.polynomial 36, [54, 105, 19, 44, 29, 20, 94], ⟨379, true, (16887/125000)⟩⟩, ⟨.polynomial 39, [130, 126, 14], ⟨25, true, (2623/8000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (2623/8000)⟩, ⟨379, true, (16887/125000)⟩, ⟨279, true, (37703/200000)⟩, ⟨259, true, (109997/500000)⟩, ⟨178, true, (69661/500000)⟩, ⟨278, true, (34711/250000)⟩, ⟨689, true, (35943/200000)⟩, ⟨248, true, (7027/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 92, [102, 34, 127], ⟨356, false, (621399/1000000)⟩⟩, ⟨.polynomial 41, [35, 127, 113], ⟨13, true, (43427/125000)⟩⟩, ⟨.polynomial 42, [36, 125, 12], ⟨39, true, (26929/62500)⟩⟩, ⟨.polynomial 43, [132, 130, 15], ⟨45, true, (191457/500000)⟩⟩, ⟨.polynomial 44, [133, 130, 29], ⟨14, true, (358523/1000000)⟩⟩, ⟨.polynomial 45, [133, 18, 68], ⟨48, true, (402569/1000000)⟩⟩, ⟨.polynomial 46, [133, 130, 17], ⟨57, true, (330081/1000000)⟩⟩, ⟨.polynomial 47, [133, 40, 25], ⟨18, true, (342389/1000000)⟩⟩]
def state19 : List Endpoint := [⟨18, true, (342389/1000000)⟩, ⟨57, true, (330081/1000000)⟩, ⟨48, true, (402569/1000000)⟩, ⟨14, true, (358523/1000000)⟩, ⟨45, true, (191457/500000)⟩, ⟨39, true, (26929/62500)⟩, ⟨13, true, (43427/125000)⟩, ⟨356, false, (621399/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨18, true, (342389/1000000)⟩, ⟨57, true, (330081/1000000)⟩, ⟨48, true, (402569/1000000)⟩, ⟨14, true, (358523/1000000)⟩, ⟨45, true, (191457/500000)⟩, ⟨39, true, (26929/62500)⟩, ⟨13, true, (43427/125000)⟩, ⟨356, false, (621399/1000000)⟩, ⟨25, true, (2623/8000)⟩, ⟨379, true, (16887/125000)⟩, ⟨279, true, (37703/200000)⟩, ⟨259, true, (109997/500000)⟩, ⟨178, true, (69661/500000)⟩, ⟨278, true, (34711/250000)⟩, ⟨689, true, (35943/200000)⟩, ⟨248, true, (7027/50000)⟩, ⟨156, true, (78991/500000)⟩, ⟨347, true, (104271/1000000)⟩, ⟨369, true, (2757/15625)⟩, ⟨456, true, (98457/500000)⟩, ⟨78, true, (94381/500000)⟩, ⟨479, true, (12177/100000)⟩, ⟨256, true, (227/1600)⟩, ⟨168, true, (51087/500000)⟩, ⟨236, true, (16709/125000)⟩, ⟨358, true, (101057/1000000)⟩, ⟨579, true, (154513/1000000)⟩, ⟨149, true, (25349/200000)⟩, ⟨139, true, (224073/1000000)⟩, ⟨146, true, (172523/1000000)⟩, ⟨59, true, (5283/40000)⟩, ⟨578, true, (22363/200000)⟩, ⟨138, true, (29187/250000)⟩, ⟨38, true, (103991/1000000)⟩, ⟨36, true, (20177/125000)⟩, ⟨28, true, (109791/1000000)⟩, ⟨468, true, (161851/500000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨246, true, (62297/200000)⟩, ⟨235, true, (13339/40000)⟩, ⟨79, true, (41179/125000)⟩, ⟨17, true, (7431/25000)⟩, ⟨57, false, (557451/1000000)⟩, ⟨24, true, (347241/1000000)⟩, ⟨124, true, (71109/100000)⟩, ⟨58, true, (141949/200000)⟩, ⟨35, true, (742181/1000000)⟩, ⟨37, true, (56341/250000)⟩, ⟨237, true, (5899/40000)⟩, ⟨267, true, (25097/200000)⟩, ⟨27, true, (161241/1000000)⟩, ⟨127, true, (85577/250000)⟩, ⟨179, true, (72013/500000)⟩, ⟨378, true, (18989/200000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨135, false, (175163/200000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 39, 42, 44, 46, 49, 50, 52, 54, 55, 59, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [24, 94, 87], ⟨123, true, (39959/125000)⟩⟩, ⟨.polynomial 50, [97, 11, 22], ⟨249, true, (80657/200000)⟩⟩, ⟨.polynomial 93, [24, 96, 18], ⟨125, true, (392857/1000000)⟩⟩, ⟨.polynomial 51, [98, 16, 34], ⟨258, true, (343659/1000000)⟩⟩, ⟨.polynomial 52, [21, 13, 25], ⟨349, true, (361137/1000000)⟩⟩, ⟨.polynomial 53, [93, 14, 31], ⟨359, true, (382609/1000000)⟩⟩, ⟨.polynomial 54, [37, 32, 88], ⟨589, true, (11229/31250)⟩⟩, ⟨.polynomial 94, [48, 49], ⟨15, true, (33817/250000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (33817/250000)⟩, ⟨589, true, (11229/31250)⟩, ⟨359, true, (382609/1000000)⟩, ⟨349, true, (361137/1000000)⟩, ⟨258, true, (343659/1000000)⟩, ⟨125, true, (392857/1000000)⟩, ⟨249, true, (80657/200000)⟩, ⟨123, true, (39959/125000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 104, 111, 58, 11, 52], ⟨147, true, (146737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [89, 31, 111, 115, 90, 75], ⟨246, false, (591513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [90, 32, 112, 116, 110, 47, 93], ⟨169, true, (30463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 104, 109, 117, 57, 50, 5], ⟨356, true, (103579/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 105, 110, 118, 59, 60, 21], ⟨367, true, (7661/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 106, 111, 119, 14, 108, 39], ⟨567, true, (145723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [93, 107, 112, 120, 59, 10, 7], ⟨568, true, (82213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [92, 103, 16, 62, 92], ⟨37, false, (226367/500000)⟩⟩]
def state21 : List Endpoint := [⟨37, false, (226367/500000)⟩, ⟨568, true, (82213/200000)⟩, ⟨567, true, (145723/1000000)⟩, ⟨367, true, (7661/50000)⟩, ⟨356, true, (103579/250000)⟩, ⟨169, true, (30463/250000)⟩, ⟨246, false, (591513/1000000)⟩, ⟨147, true, (146737/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [93, 104, 17, 63, 49, 88], ⟨78, false, (20689/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [94, 105, 18, 64, 23, 75], ⟨137, false, (103961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 106, 19, 65, 10, 107], ⟨157, true, (51859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [96, 107, 20, 66, 64, 44], ⟨578, true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [97, 108, 21, 67, 50, 14], ⟨579, true, (158223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [98, 109, 22, 68, 21, 53, 76], ⟨178, false, (69181/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 109, 123, 56, 42, 75, 34], ⟨678, true, (11917/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [99, 110, 124, 57, 63, 32, 75], ⟨679, true, (3297/20000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (3297/20000)⟩, ⟨678, true, (11917/100000)⟩, ⟨178, false, (69181/200000)⟩, ⟨579, true, (158223/1000000)⟩, ⟨578, true, (28363/250000)⟩, ⟨157, true, (51859/250000)⟩, ⟨137, false, (103961/250000)⟩, ⟨78, false, (20689/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [98, 43, 126, 128, 26, 69], ⟨68, true, (30093/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [67, 11, 124, 127, 132, 64, 73], ⟨236, true, (71103/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [68, 12, 125, 128, 61, 22, 39], ⟨268, true, (76827/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [69, 13, 126, 129, 102, 21, 36], ⟨369, false, (94177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [95, 115, 122, 2, 26, 23, 55], ⟨469, true, (99597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 58, 123, 67, 126, 119, 61], ⟨368, true, (101477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [95, 21, 81, 126, 127, 120, 62], ⟨378, true, (95531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [21, 115, 80, 127, 68, 58, 20], ⟨179, true, (37897/250000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (37897/250000)⟩, ⟨378, true, (95531/1000000)⟩, ⟨368, true, (101477/1000000)⟩, ⟨469, true, (99597/500000)⟩, ⟨369, false, (94177/200000)⟩, ⟨268, true, (76827/500000)⟩, ⟨236, true, (71103/500000)⟩, ⟨68, true, (30093/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨179, true, (37897/250000)⟩, ⟨378, true, (95531/1000000)⟩, ⟨368, true, (101477/1000000)⟩, ⟨469, true, (99597/500000)⟩, ⟨369, false, (94177/200000)⟩, ⟨268, true, (76827/500000)⟩, ⟨236, true, (71103/500000)⟩, ⟨68, true, (30093/200000)⟩, ⟨679, true, (3297/20000)⟩, ⟨678, true, (11917/100000)⟩, ⟨178, false, (69181/200000)⟩, ⟨579, true, (158223/1000000)⟩, ⟨578, true, (28363/250000)⟩, ⟨157, true, (51859/250000)⟩, ⟨137, false, (103961/250000)⟩, ⟨78, false, (20689/50000)⟩, ⟨37, false, (226367/500000)⟩, ⟨568, true, (82213/200000)⟩, ⟨567, true, (145723/1000000)⟩, ⟨367, true, (7661/50000)⟩, ⟨356, true, (103579/250000)⟩, ⟨169, true, (30463/250000)⟩, ⟨125, true, (392857/1000000)⟩, ⟨123, true, (39959/125000)⟩, ⟨14, true, (358523/1000000)⟩, ⟨45, true, (191457/500000)⟩, ⟨39, true, (26929/62500)⟩, ⟨13, true, (43427/125000)⟩, ⟨356, false, (621399/1000000)⟩, ⟨25, true, (2623/8000)⟩, ⟨379, true, (16887/125000)⟩, ⟨259, true, (109997/500000)⟩, ⟨178, true, (69661/500000)⟩, ⟨689, true, (35943/200000)⟩, ⟨248, true, (7027/50000)⟩, ⟨156, true, (78991/500000)⟩, ⟨347, true, (104271/1000000)⟩, ⟨369, true, (2757/15625)⟩, ⟨78, true, (94381/500000)⟩, ⟨479, true, (12177/100000)⟩, ⟨168, true, (51087/500000)⟩, ⟨358, true, (101057/1000000)⟩, ⟨139, true, (224073/1000000)⟩, ⟨146, true, (172523/1000000)⟩, ⟨59, true, (5283/40000)⟩, ⟨138, true, (29187/250000)⟩, ⟨38, true, (103991/1000000)⟩, ⟨28, true, (109791/1000000)⟩, ⟨468, true, (161851/500000)⟩, ⟨129, true, (304387/1000000)⟩, ⟨246, true, (62297/200000)⟩, ⟨235, true, (13339/40000)⟩, ⟨24, true, (347241/1000000)⟩, ⟨124, true, (71109/100000)⟩, ⟨35, true, (742181/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 29, 31, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 52, 53, 55, 57, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 75, 76, 78, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [59, 39, 30, 36, 23, 53, 49], ⟨127, true, (93909/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [60, 40, 31, 37, 7, 51, 94], ⟨267, true, (137537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [30, 20, 21, 90, 92, 87, 50], ⟨478, true, (127527/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [60, 85, 42, 0, 55, 50, 108], ⟨27, true, (87447/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [61, 86, 43, 1, 95, 49, 46], ⟨137, true, (47769/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 87, 44, 2, 48, 45, 26], ⟨167, true, (115671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 38, 18, 19, 57, 29, 103], ⟨237, true, (32963/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 89, 18, 19, 61, 53, 33], ⟨37, true, (247073/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (247073/1000000)⟩, ⟨237, true, (32963/200000)⟩, ⟨167, true, (115671/1000000)⟩, ⟨137, true, (47769/250000)⟩, ⟨27, true, (87447/500000)⟩, ⟨478, true, (127527/1000000)⟩, ⟨267, true, (137537/1000000)⟩, ⟨127, true, (93909/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 90, 19, 20, 28, 10, 45], ⟨367, true, (157263/1000000)⟩⟩, ⟨.polynomial 59, [108, 0], ⟨35, true, (757113/1000000)⟩⟩, ⟨.polynomial 60, [109, 19], ⟨58, true, (35951/50000)⟩⟩, ⟨.polynomial 61, [95, 5], ⟨124, true, (715521/1000000)⟩⟩, ⟨.polynomial 62, [8, 115, 108], ⟨24, true, (180447/500000)⟩⟩, ⟨.polynomial 64, [90, 5, 101], ⟨57, false, (267871/500000)⟩⟩, ⟨.polynomial 66, [117, 52, 11], ⟨48, true, (409289/1000000)⟩⟩, ⟨.polynomial 67, [119, 113, 18], ⟨49, true, (192597/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (192597/500000)⟩, ⟨48, true, (409289/1000000)⟩, ⟨57, false, (267871/500000)⟩, ⟨24, true, (180447/500000)⟩, ⟨124, true, (715521/1000000)⟩, ⟨58, true, (35951/50000)⟩, ⟨35, true, (757113/1000000)⟩, ⟨367, true, (157263/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [118, 115, 34], ⟨57, true, (331723/1000000)⟩⟩, ⟨.polynomial 70, [116, 115, 25], ⟨79, true, (7017/20000)⟩⟩, ⟨.polynomial 71, [25, 116, 51], ⟨89, true, (21159/50000)⟩⟩, ⟨.polynomial 72, [12, 114, 107], ⟨235, true, (70163/200000)⟩⟩, ⟨.polynomial 73, [26, 114, 107], ⟨123, true, (164103/500000)⟩⟩, ⟨.polynomial 74, [117, 19, 105], ⟨246, true, (323537/1000000)⟩⟩, ⟨.polynomial 75, [116, 115, 43], ⟨129, true, (76963/250000)⟩⟩, ⟨.polynomial 77, [111, 53, 34], ⟨359, true, (386319/1000000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (386319/1000000)⟩, ⟨129, true, (76963/250000)⟩, ⟨246, true, (323537/1000000)⟩, ⟨123, true, (164103/500000)⟩, ⟨235, true, (70163/200000)⟩, ⟨89, true, (21159/50000)⟩, ⟨79, true, (7017/20000)⟩, ⟨57, true, (331723/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [108, 21, 33], ⟨468, true, (339697/1000000)⟩⟩, ⟨.polynomial 79, [37, 36, 107], ⟨589, true, (14587/40000)⟩⟩, ⟨.polynomial 2, [132, 15, 55, 72, 103], ⟨28, true, (115281/1000000)⟩⟩, ⟨.polynomial 95, [14, 129, 56, 131, 101], ⟨26, true, (93171/1000000)⟩⟩, ⟨.polynomial 4, [18, 128, 55, 72, 103], ⟨15, true, (69531/500000)⟩⟩, ⟨.polynomial 80, [19, 128, 21, 131, 15], ⟨36, true, (174317/1000000)⟩⟩, ⟨.polynomial 96, [132, 68, 19, 129, 16], ⟨68, true, (78791/500000)⟩⟩, ⟨.polynomial 81, [10, 65, 128, 19, 93], ⟨234, true, (136943/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (136943/1000000)⟩, ⟨68, true, (78791/500000)⟩, ⟨36, true, (174317/1000000)⟩, ⟨15, true, (69531/500000)⟩, ⟨26, true, (93171/1000000)⟩, ⟨28, true, (115281/1000000)⟩, ⟨589, true, (14587/40000)⟩, ⟨468, true, (339697/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨234, true, (136943/1000000)⟩, ⟨68, true, (78791/500000)⟩, ⟨36, true, (174317/1000000)⟩, ⟨15, true, (69531/500000)⟩, ⟨26, true, (93171/1000000)⟩, ⟨28, true, (115281/1000000)⟩, ⟨589, true, (14587/40000)⟩, ⟨468, true, (339697/1000000)⟩, ⟨359, true, (386319/1000000)⟩, ⟨129, true, (76963/250000)⟩, ⟨246, true, (323537/1000000)⟩, ⟨123, true, (164103/500000)⟩, ⟨235, true, (70163/200000)⟩, ⟨89, true, (21159/50000)⟩, ⟨79, true, (7017/20000)⟩, ⟨57, true, (331723/1000000)⟩, ⟨49, true, (192597/500000)⟩, ⟨48, true, (409289/1000000)⟩, ⟨57, false, (267871/500000)⟩, ⟨24, true, (180447/500000)⟩, ⟨124, true, (715521/1000000)⟩, ⟨58, true, (35951/50000)⟩, ⟨35, true, (757113/1000000)⟩, ⟨37, true, (247073/1000000)⟩, ⟨237, true, (32963/200000)⟩, ⟨137, true, (47769/250000)⟩, ⟨478, true, (127527/1000000)⟩, ⟨267, true, (137537/1000000)⟩, ⟨127, true, (93909/250000)⟩, ⟨179, true, (37897/250000)⟩, ⟨378, true, (95531/1000000)⟩, ⟨369, false, (94177/200000)⟩, ⟨268, true, (76827/500000)⟩, ⟨236, true, (71103/500000)⟩, ⟨178, false, (69181/200000)⟩, ⟨137, false, (103961/250000)⟩, ⟨78, false, (20689/50000)⟩, ⟨37, false, (226367/500000)⟩, ⟨568, true, (82213/200000)⟩, ⟨356, true, (103579/250000)⟩, ⟨169, true, (30463/250000)⟩, ⟨125, true, (392857/1000000)⟩, ⟨14, true, (358523/1000000)⟩, ⟨45, true, (191457/500000)⟩, ⟨39, true, (26929/62500)⟩, ⟨25, true, (2623/8000)⟩, ⟨379, true, (16887/125000)⟩, ⟨259, true, (109997/500000)⟩, ⟨178, true, (69661/500000)⟩, ⟨156, true, (78991/500000)⟩, ⟨358, true, (101057/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨234, false, (65585505051/100000000000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨345, true, (24837/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 36, 37, 38, 42, 46, 47, 48, 49, 52, 53, 54, 56, 57, 58, 61, 62, 63, 64, 67, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [101, 50, 22, 93, 64], ⟨38, true, (53091/500000)⟩⟩, ⟨.polynomial 82, [23, 87, 0, 89, 75], ⟨358, true, (25353/250000)⟩⟩, ⟨.polynomial 97, [1, 48, 46, 32, 39], ⟨389, true, (613/5000)⟩⟩, ⟨.polynomial 7, [14, 89, 96, 90, 68], ⟨138, true, (11823/100000)⟩⟩, ⟨.polynomial 8, [46, 96, 103, 24, 81], ⟨147, true, (9209/62500)⟩⟩, ⟨.polynomial 98, [27, 86, 48, 3, 73], ⟨345, true, (31167/250000)⟩⟩, ⟨.polynomial 10, [21, 4, 27, 90, 79], ⟨578, true, (114761/1000000)⟩⟩, ⟨.polynomial 11, [10, 13, 28, 86, 59], ⟨59, true, (14259/100000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (14259/100000)⟩, ⟨578, true, (114761/1000000)⟩, ⟨345, true, (31167/250000)⟩, ⟨147, true, (9209/62500)⟩, ⟨138, true, (11823/100000)⟩, ⟨389, true, (613/5000)⟩, ⟨358, true, (25353/250000)⟩, ⟨38, true, (53091/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 12, [28, 91, 98, 95, 71], ⟨146, true, (173151/1000000)⟩⟩, ⟨.polynomial 14, [20, 88, 18, 94, 68], ⟨139, true, (3553/15625)⟩⟩, ⟨.polynomial 15, [30, 89, 19, 92, 69], ⟨149, true, (3993/31250)⟩⟩, ⟨.polynomial 17, [26, 89, 25, 4, 47], ⟨579, true, (21483/125000)⟩⟩, ⟨.polynomial 18, [11, 93, 33, 98, 81], ⟨358, true, (102481/1000000)⟩⟩, ⟨.polynomial 20, [43, 5, 91, 35, 10, 28, 81], ⟨379, true, (142309/1000000)⟩⟩, ⟨.polynomial 24, [36, 103, 22, 18, 6, 47, 85], ⟨256, true, (151481/1000000)⟩⟩, ⟨.polynomial 25, [114, 23, 29, 9, 31, 99, 88], ⟨479, true, (65933/500000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (65933/500000)⟩, ⟨256, true, (151481/1000000)⟩, ⟨379, true, (142309/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨579, true, (21483/125000)⟩, ⟨149, true, (3993/31250)⟩, ⟨139, true, (3553/15625)⟩, ⟨146, true, (173151/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [94, 38, 29, 100, 30, 3, 70], ⟨78, true, (9983/50000)⟩⟩, ⟨.polynomial 27, [60, 100, 115, 104, 117, 102, 89], ⟨456, true, (198629/1000000)⟩⟩, ⟨.polynomial 28, [116, 43, 113, 103, 33, 101, 90], ⟨567, true, (73387/500000)⟩⟩, ⟨.polynomial 99, [98, 21, 115, 58, 11, 102, 50], ⟨15, true, (4513/31250)⟩⟩, ⟨.polynomial 100, [99, 53, 29, 59, 67, 103, 79], ⟨369, true, (24347/125000)⟩⟩, ⟨.polynomial 87, [64, 51, 102, 44, 38, 105, 89], ⟨347, true, (22281/200000)⟩⟩, ⟨.polynomial 101, [63, 8, 101, 46, 31, 106, 57], ⟨259, true, (4803/20000)⟩⟩, ⟨.polynomial 29, [10, 120, 44, 106, 22, 72, 96], ⟨168, true, (21277/200000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (21277/200000)⟩, ⟨259, true, (4803/20000)⟩, ⟨347, true, (22281/200000)⟩, ⟨369, true, (24347/125000)⟩, ⟨15, true, (4513/31250)⟩, ⟨567, true, (73387/500000)⟩, ⟨456, true, (198629/1000000)⟩, ⟨78, true, (9983/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 88, [46, 64, 32, 121, 16, 107, 95], ⟨156, true, (42283/250000)⟩⟩, ⟨.polynomial 89, [25, 73, 111, 53, 118, 20, 60], ⟨248, true, (4071/25000)⟩⟩, ⟨.polynomial 102, [105, 58, 35, 64, 3, 2, 85], ⟨689, true, (201001/1000000)⟩⟩, ⟨.polynomial 33, [27, 75, 47, 57, 38, 53, 83], ⟨278, true, (18521/125000)⟩⟩, ⟨.polynomial 34, [48, 106, 17, 0, 37, 54, 88], ⟨178, true, (144217/1000000)⟩⟩, ⟨.polynomial 91, [70, 107, 108, 1, 38, 22, 63], ⟨259, true, (61899/250000)⟩⟩, ⟨.polynomial 35, [131, 18, 42, 44, 75, 16, 103], ⟨279, true, (212061/1000000)⟩⟩, ⟨.polynomial 39, [35, 129, 16], ⟨25, true, (84413/250000)⟩⟩]
def state31 : List Endpoint := [⟨25, true, (84413/250000)⟩, ⟨279, true, (212061/1000000)⟩, ⟨259, true, (61899/250000)⟩, ⟨178, true, (144217/1000000)⟩, ⟨278, true, (18521/125000)⟩, ⟨689, true, (201001/1000000)⟩, ⟨248, true, (4071/25000)⟩, ⟨156, true, (42283/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨25, true, (84413/250000)⟩, ⟨279, true, (212061/1000000)⟩, ⟨259, true, (61899/250000)⟩, ⟨178, true, (144217/1000000)⟩, ⟨278, true, (18521/125000)⟩, ⟨689, true, (201001/1000000)⟩, ⟨248, true, (4071/25000)⟩, ⟨156, true, (42283/250000)⟩, ⟨168, true, (21277/200000)⟩, ⟨347, true, (22281/200000)⟩, ⟨369, true, (24347/125000)⟩, ⟨15, true, (4513/31250)⟩, ⟨567, true, (73387/500000)⟩, ⟨456, true, (198629/1000000)⟩, ⟨78, true, (9983/50000)⟩, ⟨479, true, (65933/500000)⟩, ⟨256, true, (151481/1000000)⟩, ⟨379, true, (142309/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨579, true, (21483/125000)⟩, ⟨149, true, (3993/31250)⟩, ⟨139, true, (3553/15625)⟩, ⟨146, true, (173151/1000000)⟩, ⟨59, true, (14259/100000)⟩, ⟨578, true, (114761/1000000)⟩, ⟨345, true, (31167/250000)⟩, ⟨138, true, (11823/100000)⟩, ⟨389, true, (613/5000)⟩, ⟨38, true, (53091/500000)⟩, ⟨68, true, (78791/500000)⟩, ⟨36, true, (174317/1000000)⟩, ⟨26, true, (93171/1000000)⟩, ⟨28, true, (115281/1000000)⟩, ⟨468, true, (339697/1000000)⟩, ⟨129, true, (76963/250000)⟩, ⟨246, true, (323537/1000000)⟩, ⟨123, true, (164103/500000)⟩, ⟨235, true, (70163/200000)⟩, ⟨79, true, (7017/20000)⟩, ⟨57, false, (267871/500000)⟩, ⟨24, true, (180447/500000)⟩, ⟨58, true, (35951/50000)⟩, ⟨35, true, (757113/1000000)⟩, ⟨37, true, (247073/1000000)⟩, ⟨237, true, (32963/200000)⟩, ⟨267, true, (137537/1000000)⟩, ⟨179, true, (37897/250000)⟩, ⟨378, true, (95531/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 36, 37, 39, 41, 42, 43, 44, 46, 50, 51, 53, 54, 55, 56, 59, 61, 62, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 103, [31, 89, 84], ⟨29, true, (279171/1000000)⟩⟩, ⟨.polynomial 92, [70, 31, 94], ⟨356, false, (304249/500000)⟩⟩, ⟨.polynomial 41, [32, 94, 81], ⟨13, true, (360317/1000000)⟩⟩, ⟨.polynomial 42, [33, 92, 13], ⟨39, true, (462093/1000000)⟩⟩, ⟨.polynomial 43, [99, 97, 17], ⟨45, true, (384629/1000000)⟩⟩, ⟨.polynomial 46, [98, 95, 17], ⟨57, true, (166387/500000)⟩⟩, ⟨.polynomial 47, [98, 35, 14], ⟨18, true, (356967/1000000)⟩⟩, ⟨.polynomial 50, [94, 8, 22], ⟨249, true, (436927/1000000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (436927/1000000)⟩, ⟨18, true, (356967/1000000)⟩, ⟨57, true, (166387/500000)⟩, ⟨45, true, (384629/1000000)⟩, ⟨39, true, (462093/1000000)⟩, ⟨13, true, (360317/1000000)⟩, ⟨356, false, (304249/500000)⟩, ⟨29, true, (279171/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [24, 93, 15], ⟨125, true, (413613/1000000)⟩⟩, ⟨.polynomial 51, [95, 13, 33], ⟨258, true, (355929/1000000)⟩⟩, ⟨.polynomial 52, [19, 27, 25], ⟨349, true, (19279/50000)⟩⟩, ⟨.polynomial 53, [91, 28, 30], ⟨359, true, (407173/1000000)⟩⟩, ⟨.polynomial 54, [36, 31, 86], ⟨589, true, (3037/8000)⟩⟩, ⟨.polynomial 104, [38], ⟨135, false, (218833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [86, 30, 107, 45, 87, 73], ⟨246, false, (591381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [87, 31, 108, 46, 106, 49, 90], ⟨169, true, (4893/40000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (4893/40000)⟩, ⟨246, false, (591381/1000000)⟩, ⟨135, false, (218833/250000)⟩, ⟨589, true, (3037/8000)⟩, ⟨359, true, (407173/1000000)⟩, ⟨349, true, (19279/50000)⟩, ⟨258, true, (355929/1000000)⟩, ⟨125, true, (413613/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 100, 105, 47, 58, 53, 4], ⟨356, true, (17301/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 101, 106, 48, 60, 61, 34], ⟨367, true, (164781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [89, 102, 107, 49, 12, 104, 37], ⟨567, true, (149287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 103, 108, 50, 60, 9, 6], ⟨568, true, (53029/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [89, 3, 113, 50, 89], ⟨36, false, (35029/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [90, 4, 114, 51, 16, 46], ⟨456, true, (50797/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [91, 102, 16, 65, 91], ⟨37, false, (450041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [92, 103, 17, 66, 20, 9], ⟨137, false, (102883/250000)⟩⟩]
def state34 : List Endpoint := [⟨137, false, (102883/250000)⟩, ⟨37, false, (450041/1000000)⟩, ⟨456, true, (50797/250000)⟩, ⟨36, false, (35029/100000)⟩, ⟨568, true, (53029/125000)⟩, ⟨567, true, (149287/1000000)⟩, ⟨367, true, (164781/1000000)⟩, ⟨356, true, (17301/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [93, 104, 18, 67, 35, 105], ⟨157, true, (104991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [94, 105, 19, 68, 66, 43], ⟨578, true, (115289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [95, 106, 20, 69, 19, 52, 75], ⟨178, false, (3409/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [95, 106, 119, 57, 41, 74, 30], ⟨678, true, (30809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [96, 107, 120, 58, 66, 45, 74], ⟨679, true, (87173/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [95, 7, 122, 124, 69, 29], ⟨26, true, (47247/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [69, 11, 120, 123, 71, 44], ⟨68, true, (79737/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [70, 12, 121, 124, 127, 68, 75], ⟨236, true, (7511/50000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (7511/50000)⟩, ⟨68, true, (79737/500000)⟩, ⟨26, true, (47247/500000)⟩, ⟨679, true, (87173/500000)⟩, ⟨678, true, (30809/250000)⟩, ⟨178, false, (3409/10000)⟩, ⟨578, true, (115289/1000000)⟩, ⟨157, true, (104991/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [71, 13, 122, 125, 104, 118], ⟨256, false, (85731/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [72, 14, 123, 126, 65, 23, 37], ⟨268, true, (40691/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [73, 15, 124, 127, 101, 22, 51], ⟨369, false, (225281/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [95, 114, 120, 3, 27, 24, 55], ⟨469, true, (20817/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [21, 112, 81, 123, 70, 56, 20], ⟨179, true, (2387/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [94, 52, 38, 124, 125, 119, 64], ⟨378, true, (48091/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [90, 53, 55, 47, 6, 73, 122], ⟨267, true, (143613/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [37, 20, 21, 119, 121, 116, 72], ⟨478, true, (8169/62500)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (8169/62500)⟩, ⟨267, true, (143613/1000000)⟩, ⟨378, true, (48091/500000)⟩, ⟨179, true, (2387/15625)⟩, ⟨469, true, (20817/100000)⟩, ⟨369, false, (225281/500000)⟩, ⟨268, true, (40691/250000)⟩, ⟨256, false, (85731/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨478, true, (8169/62500)⟩, ⟨267, true, (143613/1000000)⟩, ⟨378, true, (48091/500000)⟩, ⟨179, true, (2387/15625)⟩, ⟨469, true, (20817/100000)⟩, ⟨369, false, (225281/500000)⟩, ⟨268, true, (40691/250000)⟩, ⟨256, false, (85731/200000)⟩, ⟨236, true, (7511/50000)⟩, ⟨68, true, (79737/500000)⟩, ⟨26, true, (47247/500000)⟩, ⟨679, true, (87173/500000)⟩, ⟨678, true, (30809/250000)⟩, ⟨178, false, (3409/10000)⟩, ⟨578, true, (115289/1000000)⟩, ⟨157, true, (104991/500000)⟩, ⟨137, false, (102883/250000)⟩, ⟨37, false, (450041/1000000)⟩, ⟨456, true, (50797/250000)⟩, ⟨36, false, (35029/100000)⟩, ⟨568, true, (53029/125000)⟩, ⟨567, true, (149287/1000000)⟩, ⟨367, true, (164781/1000000)⟩, ⟨356, true, (17301/40000)⟩, ⟨169, true, (4893/40000)⟩, ⟨135, false, (218833/250000)⟩, ⟨359, true, (407173/1000000)⟩, ⟨125, true, (413613/1000000)⟩, ⟨39, true, (462093/1000000)⟩, ⟨13, true, (360317/1000000)⟩, ⟨29, true, (279171/1000000)⟩, ⟨259, true, (61899/250000)⟩, ⟨178, true, (144217/1000000)⟩, ⟨689, true, (201001/1000000)⟩, ⟨248, true, (4071/25000)⟩, ⟨156, true, (42283/250000)⟩, ⟨168, true, (21277/200000)⟩, ⟨347, true, (22281/200000)⟩, ⟨78, true, (9983/50000)⟩, ⟨479, true, (65933/500000)⟩, ⟨256, true, (151481/1000000)⟩, ⟨379, true, (142309/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨579, true, (21483/125000)⟩, ⟨139, true, (3553/15625)⟩, ⟨146, true, (173151/1000000)⟩, ⟨59, true, (14259/100000)⟩, ⟨345, true, (31167/250000)⟩, ⟨138, true, (11823/100000)⟩, ⟨38, true, (53091/500000)⟩, ⟨28, true, (115281/1000000)⟩, ⟨123, true, (164103/500000)⟩, ⟨235, true, (70163/200000)⟩, ⟨24, true, (180447/500000)⟩, ⟨35, true, (757113/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨128, false, (164548585107/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 36, 37, 39, 42, 43, 45, 46, 47, 48, 49, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 68, 72, 76, 77, 80, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [57, 81, 39, 0, 53, 50, 30], ⟨27, true, (181281/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [58, 82, 40, 1, 91, 49, 45], ⟨137, true, (193219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 83, 41, 2, 47, 38, 26], ⟨167, true, (19/160)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [59, 35, 17, 18, 55, 54, 98], ⟨237, true, (85487/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 85, 47, 18, 58, 53, 32], ⟨37, true, (3211/12500)⟩⟩, ⟨.polynomial 59, [102, 27], ⟨35, true, (764631/1000000)⟩⟩, ⟨.polynomial 60, [103, 18], ⟨58, true, (361543/500000)⟩⟩, ⟨.polynomial 61, [90, 4], ⟨124, true, (3593/5000)⟩⟩]
def state37 : List Endpoint := [⟨124, true, (3593/5000)⟩, ⟨58, true, (361543/500000)⟩, ⟨35, true, (764631/1000000)⟩, ⟨37, true, (3211/12500)⟩, ⟨237, true, (85487/500000)⟩, ⟨167, true, (19/160)⟩, ⟨137, true, (193219/1000000)⟩, ⟨27, true, (181281/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [7, 109, 102], ⟨24, true, (367281/1000000)⟩⟩, ⟨.polynomial 105, [19, 109, 49], ⟨25, true, (13559/40000)⟩⟩, ⟨.polynomial 64, [86, 5, 97], ⟨57, false, (105187/200000)⟩⟩, ⟨.polynomial 0, [113, 111, 29], ⟨45, true, (97297/250000)⟩⟩, ⟨.polynomial 66, [113, 50, 12], ⟨48, true, (105841/250000)⟩⟩, ⟨.polynomial 67, [115, 109, 17], ⟨49, true, (39417/100000)⟩⟩, ⟨.polynomial 68, [114, 111, 35], ⟨57, true, (335287/1000000)⟩⟩, ⟨.polynomial 70, [112, 111, 26], ⟨79, true, (180173/500000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (180173/500000)⟩, ⟨57, true, (335287/1000000)⟩, ⟨49, true, (39417/100000)⟩, ⟨48, true, (105841/250000)⟩, ⟨45, true, (97297/250000)⟩, ⟨57, false, (105187/200000)⟩, ⟨25, true, (13559/40000)⟩, ⟨24, true, (367281/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [25, 112, 49], ⟨89, true, (18139/40000)⟩⟩, ⟨.polynomial 72, [13, 110, 104], ⟨235, true, (178487/500000)⟩⟩, ⟨.polynomial 73, [26, 110, 104], ⟨123, true, (16811/50000)⟩⟩, ⟨.polynomial 74, [113, 20, 102], ⟨246, true, (329613/1000000)⟩⟩, ⟨.polynomial 75, [112, 111, 44], ⟨129, true, (12333/40000)⟩⟩, ⟨.polynomial 76, [58, 43, 104], ⟨346, true, (184593/500000)⟩⟩, ⟨.polynomial 78, [105, 22, 34], ⟨468, true, (17347/50000)⟩⟩, ⟨.polynomial 2, [126, 16, 13, 72, 99], ⟨28, true, (58939/500000)⟩⟩]
def state39 : List Endpoint := [⟨28, true, (58939/500000)⟩, ⟨468, true, (17347/50000)⟩, ⟨346, true, (184593/500000)⟩, ⟨129, true, (12333/40000)⟩, ⟨246, true, (329613/1000000)⟩, ⟨123, true, (16811/50000)⟩, ⟨235, true, (178487/500000)⟩, ⟨89, true, (18139/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 95, [15, 124, 14, 126, 97], ⟨26, true, (95537/1000000)⟩⟩, ⟨.polynomial 4, [19, 123, 54, 71, 99], ⟨15, true, (29293/200000)⟩⟩, ⟨.polynomial 80, [20, 123, 21, 126, 15], ⟨36, true, (180631/1000000)⟩⟩, ⟨.polynomial 96, [127, 65, 20, 124, 16], ⟨68, true, (163167/1000000)⟩⟩, ⟨.polynomial 81, [9, 62, 123, 20, 90], ⟨234, true, (147773/1000000)⟩⟩, ⟨.polynomial 6, [132, 71, 23, 124, 97], ⟨38, true, (13411/125000)⟩⟩, ⟨.polynomial 82, [24, 119, 0, 77, 107], ⟨358, true, (102489/1000000)⟩⟩, ⟨.polynomial 106, [60, 33, 1, 29, 48], ⟨138, true, (30767/250000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (30767/250000)⟩, ⟨358, true, (102489/1000000)⟩, ⟨38, true, (13411/125000)⟩, ⟨234, true, (147773/1000000)⟩, ⟨68, true, (163167/1000000)⟩, ⟨36, true, (180631/1000000)⟩, ⟨15, true, (29293/200000)⟩, ⟨26, true, (95537/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨138, true, (30767/250000)⟩, ⟨358, true, (102489/1000000)⟩, ⟨38, true, (13411/125000)⟩, ⟨234, true, (147773/1000000)⟩, ⟨68, true, (163167/1000000)⟩, ⟨36, true, (180631/1000000)⟩, ⟨15, true, (29293/200000)⟩, ⟨26, true, (95537/1000000)⟩, ⟨28, true, (58939/500000)⟩, ⟨468, true, (17347/50000)⟩, ⟨346, true, (184593/500000)⟩, ⟨129, true, (12333/40000)⟩, ⟨246, true, (329613/1000000)⟩, ⟨123, true, (16811/50000)⟩, ⟨235, true, (178487/500000)⟩, ⟨89, true, (18139/40000)⟩, ⟨79, true, (180173/500000)⟩, ⟨57, true, (335287/1000000)⟩, ⟨49, true, (39417/100000)⟩, ⟨48, true, (105841/250000)⟩, ⟨45, true, (97297/250000)⟩, ⟨57, false, (105187/200000)⟩, ⟨25, true, (13559/40000)⟩, ⟨24, true, (367281/1000000)⟩, ⟨124, true, (3593/5000)⟩, ⟨58, true, (361543/500000)⟩, ⟨35, true, (764631/1000000)⟩, ⟨37, true, (3211/12500)⟩, ⟨237, true, (85487/500000)⟩, ⟨478, true, (8169/62500)⟩, ⟨267, true, (143613/1000000)⟩, ⟨378, true, (48091/500000)⟩, ⟨179, true, (2387/15625)⟩, ⟨369, false, (225281/500000)⟩, ⟨268, true, (40691/250000)⟩, ⟨256, false, (85731/200000)⟩, ⟨236, true, (7511/50000)⟩, ⟨178, false, (3409/10000)⟩, ⟨137, false, (102883/250000)⟩, ⟨37, false, (450041/1000000)⟩, ⟨36, false, (35029/100000)⟩, ⟨568, true, (53029/125000)⟩, ⟨367, true, (164781/1000000)⟩, ⟨356, true, (17301/40000)⟩, ⟨169, true, (4893/40000)⟩, ⟨135, false, (218833/250000)⟩, ⟨359, true, (407173/1000000)⟩, ⟨125, true, (413613/1000000)⟩, ⟨39, true, (462093/1000000)⟩, ⟨259, true, (61899/250000)⟩, ⟨178, true, (144217/1000000)⟩, ⟨156, true, (42283/250000)⟩, ⟨379, true, (142309/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨134, false, (872577/1000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨123, false, (65585505051/100000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨48, false, (748853/1000000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 37, 38, 39, 40, 45, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 73, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [2, 52, 48, 31, 39], ⟨389, true, (132683/1000000)⟩⟩, ⟨.polynomial 98, [27, 82, 21, 2, 69], ⟨345, true, (12667/100000)⟩⟩, ⟨.polynomial 107, [28, 81, 8, 48, 47], ⟨59, true, (18671/125000)⟩⟩, ⟨.polynomial 10, [20, 4, 28, 87, 76], ⟨578, true, (116017/1000000)⟩⟩, ⟨.polynomial 12, [28, 87, 93, 91, 68], ⟨146, true, (43397/250000)⟩⟩, ⟨.polynomial 15, [29, 84, 16, 87, 65], ⟨149, true, (25639/200000)⟩⟩, ⟨.polynomial 108, [105, 49, 103, 16, 46], ⟨456, true, (212849/1000000)⟩⟩, ⟨.polynomial 109, [104, 49, 101, 50, 47], ⟨567, true, (158581/1000000)⟩⟩]
def state41 : List Endpoint := [⟨567, true, (158581/1000000)⟩, ⟨456, true, (212849/1000000)⟩, ⟨149, true, (25639/200000)⟩, ⟨146, true, (43397/250000)⟩, ⟨578, true, (116017/1000000)⟩, ⟨59, true, (18671/125000)⟩, ⟨345, true, (12667/100000)⟩, ⟨389, true, (132683/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 110, [25, 60, 24, 92, 47], ⟨579, true, (90243/500000)⟩⟩, ⟨.polynomial 18, [11, 90, 34, 95, 78], ⟨358, true, (25781/250000)⟩⟩, ⟨.polynomial 20, [41, 7, 88, 36, 9, 27, 78], ⟨379, true, (74157/500000)⟩⟩, ⟨.polynomial 24, [37, 99, 57, 18, 8, 47, 82], ⟨256, true, (19797/125000)⟩⟩, ⟨.polynomial 111, [97, 100, 91, 48, 58, 101, 47], ⟨139, true, (116037/500000)⟩⟩, ⟨.polynomial 25, [111, 59, 29, 11, 31, 97, 86], ⟨479, true, (137209/1000000)⟩⟩, ⟨.polynomial 26, [92, 40, 29, 98, 30, 4, 70], ⟨78, true, (206129/1000000)⟩⟩, ⟨.polynomial 99, [94, 20, 110, 58, 12, 98, 48], ⟨15, true, (157391/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (157391/1000000)⟩, ⟨78, true, (206129/1000000)⟩, ⟨479, true, (137209/1000000)⟩, ⟨139, true, (116037/500000)⟩, ⟨256, true, (19797/125000)⟩, ⟨379, true, (74157/500000)⟩, ⟨358, true, (25781/250000)⟩, ⟨579, true, (90243/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 100, [95, 52, 27, 59, 65, 99, 76], ⟨369, true, (205797/1000000)⟩⟩, ⟨.polynomial 87, [37, 48, 98, 44, 36, 101, 85], ⟨347, true, (114913/1000000)⟩⟩, ⟨.polynomial 101, [65, 7, 97, 46, 29, 102, 56], ⟨259, true, (128689/500000)⟩⟩, ⟨.polynomial 29, [9, 115, 44, 102, 21, 70, 92], ⟨168, true, (108451/1000000)⟩⟩, ⟨.polynomial 88, [46, 64, 66, 116, 17, 103, 91], ⟨156, true, (173733/1000000)⟩⟩, ⟨.polynomial 102, [100, 55, 32, 62, 2, 1, 81], ⟨689, true, (10501/50000)⟩⟩, ⟨.polynomial 33, [25, 72, 46, 53, 35, 51, 80], ⟨278, true, (30799/200000)⟩⟩, ⟨.polynomial 34, [47, 101, 17, 0, 34, 52, 84], ⟨178, true, (73343/500000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (73343/500000)⟩, ⟨278, true, (30799/200000)⟩, ⟨689, true, (10501/50000)⟩, ⟨156, true, (173733/1000000)⟩, ⟨168, true, (108451/1000000)⟩, ⟨259, true, (128689/500000)⟩, ⟨347, true, (114913/1000000)⟩, ⟨369, true, (205797/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨178, true, (73343/500000)⟩, ⟨278, true, (30799/200000)⟩, ⟨689, true, (10501/50000)⟩, ⟨156, true, (173733/1000000)⟩, ⟨168, true, (108451/1000000)⟩, ⟨347, true, (114913/1000000)⟩, ⟨369, true, (205797/1000000)⟩, ⟨15, true, (157391/1000000)⟩, ⟨78, true, (206129/1000000)⟩, ⟨479, true, (137209/1000000)⟩, ⟨139, true, (116037/500000)⟩, ⟨256, true, (19797/125000)⟩, ⟨379, true, (74157/500000)⟩, ⟨358, true, (25781/250000)⟩, ⟨579, true, (90243/500000)⟩, ⟨567, true, (158581/1000000)⟩, ⟨456, true, (212849/1000000)⟩, ⟨149, true, (25639/200000)⟩, ⟨146, true, (43397/250000)⟩, ⟨578, true, (116017/1000000)⟩, ⟨59, true, (18671/125000)⟩, ⟨345, true, (12667/100000)⟩, ⟨389, true, (132683/1000000)⟩, ⟨138, true, (30767/250000)⟩, ⟨38, true, (13411/125000)⟩, ⟨68, true, (163167/1000000)⟩, ⟨36, true, (180631/1000000)⟩, ⟨26, true, (95537/1000000)⟩, ⟨28, true, (58939/500000)⟩, ⟨468, true, (17347/50000)⟩, ⟨129, true, (12333/40000)⟩, ⟨246, true, (329613/1000000)⟩, ⟨123, true, (16811/50000)⟩, ⟨235, true, (178487/500000)⟩, ⟨79, true, (180173/500000)⟩, ⟨57, false, (105187/200000)⟩, ⟨25, true, (13559/40000)⟩, ⟨24, true, (367281/1000000)⟩, ⟨124, true, (3593/5000)⟩, ⟨58, true, (361543/500000)⟩, ⟨35, true, (764631/1000000)⟩, ⟨37, true, (3211/12500)⟩, ⟨237, true, (85487/500000)⟩, ⟨267, true, (143613/1000000)⟩, ⟨378, true, (48091/500000)⟩, ⟨179, true, (2387/15625)⟩, ⟨178, false, (3409/10000)⟩, ⟨125, true, (413613/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨245, false, (343635126983/500000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨24, false, (33895311123/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 37, 38, 40, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 61, 71, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 91, [47, 70, 71, 1, 30, 19, 46], ⟨259, true, (129889/500000)⟩⟩, ⟨.polynomial 35, [93, 15, 34, 35, 37, 13, 66], ⟨279, true, (111721/500000)⟩⟩, ⟨.polynomial 39, [29, 91, 13], ⟨25, true, (346913/1000000)⟩⟩, ⟨.polynomial 103, [30, 88, 83], ⟨29, true, (281537/1000000)⟩⟩, ⟨.polynomial 92, [69, 30, 93], ⟨356, false, (75273/125000)⟩⟩, ⟨.polynomial 41, [31, 93, 80], ⟨13, true, (366631/1000000)⟩⟩, ⟨.polynomial 42, [32, 91, 12], ⟨39, true, (119857/250000)⟩⟩, ⟨.polynomial 43, [98, 96, 23], ⟨45, true, (398849/1000000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (398849/1000000)⟩, ⟨39, true, (119857/250000)⟩, ⟨13, true, (366631/1000000)⟩, ⟨356, false, (75273/125000)⟩, ⟨29, true, (281537/1000000)⟩, ⟨25, true, (346913/1000000)⟩, ⟨279, true, (111721/500000)⟩, ⟨259, true, (129889/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [97, 94, 23], ⟨57, true, (344581/1000000)⟩⟩, ⟨.polynomial 47, [97, 34, 13], ⟨18, true, (182309/500000)⟩⟩, ⟨.polynomial 93, [21, 91, 13], ⟨125, true, (425109/1000000)⟩⟩, ⟨.polynomial 51, [93, 12, 30], ⟨258, true, (90753/250000)⟩⟩, ⟨.polynomial 53, [88, 24, 26], ⟨359, true, (2109/5000)⟩⟩, ⟨.polynomial 54, [32, 27, 83], ⟨589, true, (389503/1000000)⟩⟩, ⟨.polynomial 112, [1, 9], ⟨569, true, (173509/1000000)⟩⟩, ⟨.polynomial 104, [36], ⟨135, false, (87333/100000)⟩⟩]
def state45 : List Endpoint := [⟨135, false, (87333/100000)⟩, ⟨569, true, (173509/1000000)⟩, ⟨589, true, (389503/1000000)⟩, ⟨359, true, (2109/5000)⟩, ⟨258, true, (90753/250000)⟩, ⟨125, true, (425109/1000000)⟩, ⟨18, true, (182309/500000)⟩, ⟨57, true, (344581/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [84, 27, 105, 43, 85, 73], ⟨246, false, (295643/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [85, 28, 106, 44, 104, 47, 88], ⟨169, true, (12239/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 98, 103, 45, 58, 51, 5], ⟨356, true, (440713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [86, 99, 104, 46, 60, 61, 31], ⟨367, true, (42871/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [87, 100, 105, 47, 59, 8, 6], ⟨568, true, (86279/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [86, 2, 110, 47, 86], ⟨36, false, (171051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [87, 3, 111, 48, 14, 43], ⟨456, true, (26769/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [88, 99, 14, 64, 88], ⟨37, false, (219117/500000)⟩⟩]
def state46 : List Endpoint := [⟨37, false, (219117/500000)⟩, ⟨456, true, (26769/125000)⟩, ⟨36, false, (171051/500000)⟩, ⟨568, true, (86279/200000)⟩, ⟨367, true, (42871/250000)⟩, ⟨356, true, (440713/1000000)⟩, ⟨169, true, (12239/100000)⟩, ⟨246, false, (295643/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [89, 100, 15, 65, 48, 85], ⟨78, false, (198127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [90, 101, 16, 66, 19, 9], ⟨137, false, (19903/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [91, 102, 17, 67, 33, 103], ⟨157, true, (109133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [92, 103, 18, 68, 66, 40], ⟨578, true, (23471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [93, 104, 19, 69, 48, 15], ⟨579, true, (90907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [94, 105, 20, 70, 19, 52, 78], ⟨178, false, (325473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 105, 118, 56, 38, 74, 30], ⟨678, true, (125681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [95, 106, 119, 57, 65, 43, 76], ⟨679, true, (89803/500000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (89803/500000)⟩, ⟨678, true, (125681/1000000)⟩, ⟨178, false, (325473/1000000)⟩, ⟨579, true, (90907/500000)⟩, ⟨578, true, (23471/200000)⟩, ⟨157, true, (109133/500000)⟩, ⟨137, false, (19903/50000)⟩, ⟨78, false, (198127/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [94, 9, 121, 123, 69, 29], ⟨26, true, (9661/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [68, 48, 119, 122, 72, 41], ⟨68, true, (164311/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [69, 49, 120, 123, 126, 67, 76], ⟨236, true, (30693/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [70, 50, 121, 124, 103, 117], ⟨256, false, (423943/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [71, 51, 122, 125, 64, 24, 37], ⟨268, true, (167611/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [72, 52, 123, 126, 100, 24, 49], ⟨369, false, (439721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [21, 110, 81, 121, 68, 55, 20], ⟨179, true, (38261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [94, 48, 37, 122, 123, 117, 61], ⟨378, true, (48633/500000)⟩⟩]
def state48 : List Endpoint := [⟨378, true, (48633/500000)⟩, ⟨179, true, (38261/250000)⟩, ⟨369, false, (439721/1000000)⟩, ⟨268, true, (167611/1000000)⟩, ⟨256, false, (423943/1000000)⟩, ⟨236, true, (30693/200000)⟩, ⟨68, true, (164311/1000000)⟩, ⟨26, true, (9661/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨378, true, (48633/500000)⟩, ⟨179, true, (38261/250000)⟩, ⟨369, false, (439721/1000000)⟩, ⟨268, true, (167611/1000000)⟩, ⟨256, false, (423943/1000000)⟩, ⟨236, true, (30693/200000)⟩, ⟨68, true, (164311/1000000)⟩, ⟨26, true, (9661/100000)⟩, ⟨679, true, (89803/500000)⟩, ⟨678, true, (125681/1000000)⟩, ⟨178, false, (325473/1000000)⟩, ⟨579, true, (90907/500000)⟩, ⟨578, true, (23471/200000)⟩, ⟨157, true, (109133/500000)⟩, ⟨137, false, (19903/50000)⟩, ⟨78, false, (198127/500000)⟩, ⟨37, false, (219117/500000)⟩, ⟨456, true, (26769/125000)⟩, ⟨36, false, (171051/500000)⟩, ⟨568, true, (86279/200000)⟩, ⟨367, true, (42871/250000)⟩, ⟨356, true, (440713/1000000)⟩, ⟨169, true, (12239/100000)⟩, ⟨135, false, (87333/100000)⟩, ⟨569, true, (173509/1000000)⟩, ⟨125, true, (425109/1000000)⟩, ⟨57, true, (344581/1000000)⟩, ⟨39, true, (119857/250000)⟩, ⟨13, true, (366631/1000000)⟩, ⟨356, false, (75273/125000)⟩, ⟨29, true, (281537/1000000)⟩, ⟨259, true, (129889/500000)⟩, ⟨178, true, (73343/500000)⟩, ⟨689, true, (10501/50000)⟩, ⟨168, true, (108451/1000000)⟩, ⟨347, true, (114913/1000000)⟩, ⟨15, true, (157391/1000000)⟩, ⟨78, true, (206129/1000000)⟩, ⟨479, true, (137209/1000000)⟩, ⟨139, true, (116037/500000)⟩, ⟨256, true, (19797/125000)⟩, ⟨379, true, (74157/500000)⟩, ⟨358, true, (25781/250000)⟩, ⟨567, true, (158581/1000000)⟩, ⟨146, true, (43397/250000)⟩, ⟨345, true, (12667/100000)⟩, ⟨389, true, (132683/1000000)⟩, ⟨138, true, (30767/250000)⟩, ⟨38, true, (13411/125000)⟩, ⟨28, true, (58939/500000)⟩, ⟨468, true, (17347/50000)⟩, ⟨129, true, (12333/40000)⟩, ⟨246, true, (329613/1000000)⟩, ⟨123, true, (16811/50000)⟩, ⟨235, true, (178487/500000)⟩, ⟨24, true, (367281/1000000)⟩, ⟨124, true, (3593/5000)⟩, ⟨35, true, (764631/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 31, 33, 34, 35, 36, 39, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 58, 61, 62, 63, 64, 68, 69, 70, 71, 72, 73, 77, 78, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [63, 22, 88, 89, 92, 47, 46], ⟨368, true, (52407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 39, 42, 36, 54, 57, 52], ⟨127, true, (389447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 40, 43, 37, 7, 54, 90], ⟨267, true, (73711/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 46, 23, 87, 89, 84, 53], ⟨478, true, (132217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [64, 82, 42, 0, 59, 53, 34], ⟨27, true, (23091/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 83, 43, 1, 92, 52, 44], ⟨137, true, (98801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 84, 44, 2, 50, 40, 28], ⟨167, true, (120231/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [66, 39, 19, 20, 61, 60, 99], ⟨237, true, (174571/1000000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (174571/1000000)⟩, ⟨167, true, (120231/1000000)⟩, ⟨137, true, (98801/500000)⟩, ⟨27, true, (23091/125000)⟩, ⟨478, true, (132217/1000000)⟩, ⟨267, true, (73711/500000)⟩, ⟨127, true, (389447/1000000)⟩, ⟨368, true, (52407/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [66, 86, 19, 20, 65, 56, 35], ⟨37, true, (262787/1000000)⟩⟩, ⟨.polynomial 59, [103, 29], ⟨35, true, (385667/500000)⟩⟩, ⟨.polynomial 60, [104, 19], ⟨58, true, (725531/1000000)⟩⟩, ⟨.polynomial 61, [91, 4], ⟨124, true, (720081/1000000)⟩⟩, ⟨.polynomial 62, [7, 110, 103], ⟨24, true, (46341/125000)⟩⟩, ⟨.polynomial 105, [20, 110, 53], ⟨25, true, (173993/500000)⟩⟩, ⟨.polynomial 64, [88, 5, 98], ⟨57, false, (130007/250000)⟩⟩, ⟨.polynomial 0, [114, 112, 32], ⟨45, true, (50019/125000)⟩⟩]
def state50 : List Endpoint := [⟨45, true, (50019/125000)⟩, ⟨57, false, (130007/250000)⟩, ⟨25, true, (173993/500000)⟩, ⟨24, true, (46341/125000)⟩, ⟨124, true, (720081/1000000)⟩, ⟨58, true, (725531/1000000)⟩, ⟨35, true, (385667/500000)⟩, ⟨37, true, (262787/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [114, 53, 12], ⟨48, true, (215673/500000)⟩⟩, ⟨.polynomial 68, [2, 114, 111], ⟨567, false, (83507/250000)⟩⟩, ⟨.polynomial 70, [112, 111, 26], ⟨79, true, (182803/500000)⟩⟩, ⟨.polynomial 71, [25, 112, 52], ⟨89, true, (467331/1000000)⟩⟩, ⟨.polynomial 72, [12, 110, 104], ⟨235, true, (360571/1000000)⟩⟩, ⟨.polynomial 73, [26, 110, 104], ⟨123, true, (67893/200000)⟩⟩, ⟨.polynomial 74, [113, 19, 102], ⟨246, true, (166711/500000)⟩⟩, ⟨.polynomial 75, [112, 111, 45], ⟨129, true, (30839/100000)⟩⟩]
def state51 : List Endpoint := [⟨129, true, (30839/100000)⟩, ⟨246, true, (166711/500000)⟩, ⟨123, true, (67893/200000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨89, true, (467331/1000000)⟩, ⟨79, true, (182803/500000)⟩, ⟨567, false, (83507/250000)⟩, ⟨48, true, (215673/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 76, [59, 44, 104], ⟨346, true, (379397/1000000)⟩⟩, ⟨.polynomial 77, [109, 66, 36], ⟨359, true, (52891/125000)⟩⟩, ⟨.polynomial 78, [106, 22, 35], ⟨468, true, (175449/500000)⟩⟩, ⟨.polynomial 2, [127, 16, 13, 75, 101], ⟨28, true, (11967/100000)⟩⟩, ⟨.polynomial 95, [15, 125, 14, 127, 99], ⟨26, true, (48611/500000)⟩⟩, ⟨.polynomial 80, [19, 123, 20, 126, 14], ⟨36, true, (92469/500000)⟩⟩, ⟨.polynomial 96, [127, 67, 19, 124, 15], ⟨68, true, (83307/500000)⟩⟩, ⟨.polynomial 6, [131, 73, 21, 123, 98], ⟨38, true, (108197/1000000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (108197/1000000)⟩, ⟨68, true, (83307/500000)⟩, ⟨36, true, (92469/500000)⟩, ⟨26, true, (48611/500000)⟩, ⟨28, true, (11967/100000)⟩, ⟨468, true, (175449/500000)⟩, ⟨359, true, (52891/125000)⟩, ⟨346, true, (379397/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨38, true, (108197/1000000)⟩, ⟨68, true, (83307/500000)⟩, ⟨36, true, (92469/500000)⟩, ⟨26, true, (48611/500000)⟩, ⟨28, true, (11967/100000)⟩, ⟨468, true, (175449/500000)⟩, ⟨359, true, (52891/125000)⟩, ⟨346, true, (379397/1000000)⟩, ⟨129, true, (30839/100000)⟩, ⟨246, true, (166711/500000)⟩, ⟨123, true, (67893/200000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨89, true, (467331/1000000)⟩, ⟨79, true, (182803/500000)⟩, ⟨567, false, (83507/250000)⟩, ⟨48, true, (215673/500000)⟩, ⟨45, true, (50019/125000)⟩, ⟨57, false, (130007/250000)⟩, ⟨25, true, (173993/500000)⟩, ⟨24, true, (46341/125000)⟩, ⟨124, true, (720081/1000000)⟩, ⟨58, true, (725531/1000000)⟩, ⟨35, true, (385667/500000)⟩, ⟨37, true, (262787/1000000)⟩, ⟨237, true, (174571/1000000)⟩, ⟨137, true, (98801/500000)⟩, ⟨478, true, (132217/1000000)⟩, ⟨127, true, (389447/1000000)⟩, ⟨368, true, (52407/500000)⟩, ⟨378, true, (48633/500000)⟩, ⟨179, true, (38261/250000)⟩, ⟨369, false, (439721/1000000)⟩, ⟨268, true, (167611/1000000)⟩, ⟨256, false, (423943/1000000)⟩, ⟨236, true, (30693/200000)⟩, ⟨679, true, (89803/500000)⟩, ⟨178, false, (325473/1000000)⟩, ⟨137, false, (19903/50000)⟩, ⟨78, false, (198127/500000)⟩, ⟨37, false, (219117/500000)⟩, ⟨36, false, (171051/500000)⟩, ⟨568, true, (86279/200000)⟩, ⟨367, true, (42871/250000)⟩, ⟨356, true, (440713/1000000)⟩, ⟨169, true, (12239/100000)⟩, ⟨135, false, (87333/100000)⟩, ⟨569, true, (173509/1000000)⟩, ⟨125, true, (425109/1000000)⟩, ⟨57, true, (344581/1000000)⟩, ⟨39, true, (119857/250000)⟩, ⟨13, true, (366631/1000000)⟩, ⟨259, true, (129889/500000)⟩, ⟨178, true, (73343/500000)⟩, ⟨15, true, (157391/1000000)⟩, ⟨78, true, (206129/1000000)⟩, ⟨379, true, (74157/500000)⟩, ⟨345, true, (12667/100000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 40, 42, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 68, 69, 73, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 82, [22, 85, 0, 56, 74], ⟨358, true, (51823/500000)⟩⟩, ⟨.polynomial 106, [51, 30, 1, 26, 40], ⟨138, true, (1627/12500)⟩⟩, ⟨.polynomial 97, [2, 57, 51, 31, 41], ⟨389, true, (71513/500000)⟩⟩, ⟨.polynomial 98, [25, 83, 19, 2, 72], ⟨345, true, (16149/125000)⟩⟩, ⟨.polynomial 107, [26, 82, 57, 10, 49], ⟨59, true, (79197/500000)⟩⟩, ⟨.polynomial 15, [25, 83, 13, 86, 68], ⟨149, true, (128371/1000000)⟩⟩, ⟨.polynomial 108, [103, 49, 101, 13, 46], ⟨456, true, (44589/200000)⟩⟩, ⟨.polynomial 109, [102, 49, 99, 50, 47], ⟨567, true, (20803/125000)⟩⟩]
def state53 : List Endpoint := [⟨567, true, (20803/125000)⟩, ⟨456, true, (44589/200000)⟩, ⟨149, true, (128371/1000000)⟩, ⟨59, true, (79197/500000)⟩, ⟨345, true, (16149/125000)⟩, ⟨389, true, (71513/500000)⟩, ⟨138, true, (1627/12500)⟩, ⟨358, true, (51823/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 113, [103, 43, 100, 54, 22], ⟨69, true, (49157/500000)⟩⟩, ⟨.polynomial 114, [57, 38, 63, 92, 48], ⟨578, true, (120223/1000000)⟩⟩, ⟨.polynomial 110, [58, 65, 23, 93, 49], ⟨579, true, (38841/200000)⟩⟩, ⟨.polynomial 115, [107, 88, 24, 37, 49], ⟨479, true, (143817/1000000)⟩⟩, ⟨.polynomial 116, [36, 64, 39, 41, 49], ⟨278, true, (159491/1000000)⟩⟩, ⟨.polynomial 84, [95, 34, 41, 66, 11, 108, 86], ⟨168, true, (109699/1000000)⟩⟩, ⟨.polynomial 20, [43, 9, 91, 36, 11, 62, 83], ⟨379, true, (77843/500000)⟩⟩, ⟨.polynomial 24, [37, 102, 21, 18, 10, 49, 86], ⟨256, true, (2563/15625)⟩⟩]
def state54 : List Endpoint := [⟨256, true, (2563/15625)⟩, ⟨379, true, (77843/500000)⟩, ⟨168, true, (109699/1000000)⟩, ⟨278, true, (159491/1000000)⟩, ⟨479, true, (143817/1000000)⟩, ⟨579, true, (38841/200000)⟩, ⟨578, true, (120223/1000000)⟩, ⟨69, true, (49157/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 111, [100, 103, 94, 50, 22, 104, 49], ⟨139, true, (119433/500000)⟩⟩, ⟨.polynomial 26, [94, 39, 29, 100, 30, 16, 77], ⟨78, true, (104877/500000)⟩⟩, ⟨.polynomial 99, [96, 20, 111, 61, 13, 100, 49], ⟨15, true, (165823/1000000)⟩⟩, ⟨.polynomial 100, [97, 53, 27, 62, 70, 101, 82], ⟨369, true, (105307/500000)⟩⟩, ⟨.polynomial 87, [36, 49, 100, 43, 35, 103, 89], ⟨347, true, (23617/200000)⟩⟩, ⟨.polynomial 101, [68, 6, 99, 45, 29, 104, 58], ⟨259, true, (2791/10000)⟩⟩, ⟨.polynomial 88, [44, 66, 28, 116, 17, 104, 93], ⟨156, true, (177551/1000000)⟩⟩, ⟨.polynomial 102, [101, 55, 31, 64, 1, 9, 86], ⟨689, true, (216533/1000000)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (216533/1000000)⟩, ⟨156, true, (177551/1000000)⟩, ⟨259, true, (2791/10000)⟩, ⟨347, true, (23617/200000)⟩, ⟨369, true, (105307/500000)⟩, ⟨15, true, (165823/1000000)⟩, ⟨78, true, (104877/500000)⟩, ⟨139, true, (119433/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨689, true, (216533/1000000)⟩, ⟨156, true, (177551/1000000)⟩, ⟨347, true, (23617/200000)⟩, ⟨369, true, (105307/500000)⟩, ⟨15, true, (165823/1000000)⟩, ⟨78, true, (104877/500000)⟩, ⟨139, true, (119433/500000)⟩, ⟨256, true, (2563/15625)⟩, ⟨379, true, (77843/500000)⟩, ⟨168, true, (109699/1000000)⟩, ⟨278, true, (159491/1000000)⟩, ⟨479, true, (143817/1000000)⟩, ⟨579, true, (38841/200000)⟩, ⟨578, true, (120223/1000000)⟩, ⟨69, true, (49157/500000)⟩, ⟨567, true, (20803/125000)⟩, ⟨456, true, (44589/200000)⟩, ⟨149, true, (128371/1000000)⟩, ⟨59, true, (79197/500000)⟩, ⟨345, true, (16149/125000)⟩, ⟨389, true, (71513/500000)⟩, ⟨138, true, (1627/12500)⟩, ⟨358, true, (51823/500000)⟩, ⟨38, true, (108197/1000000)⟩, ⟨68, true, (83307/500000)⟩, ⟨36, true, (92469/500000)⟩, ⟨26, true, (48611/500000)⟩, ⟨28, true, (11967/100000)⟩, ⟨468, true, (175449/500000)⟩, ⟨129, true, (30839/100000)⟩, ⟨246, true, (166711/500000)⟩, ⟨123, true, (67893/200000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨79, true, (182803/500000)⟩, ⟨57, false, (130007/250000)⟩, ⟨25, true, (173993/500000)⟩, ⟨24, true, (46341/125000)⟩, ⟨124, true, (720081/1000000)⟩, ⟨58, true, (725531/1000000)⟩, ⟨35, true, (385667/500000)⟩, ⟨37, true, (262787/1000000)⟩, ⟨237, true, (174571/1000000)⟩, ⟨478, true, (132217/1000000)⟩, ⟨378, true, (48633/500000)⟩, ⟨179, true, (38261/250000)⟩, ⟨679, true, (89803/500000)⟩, ⟨178, false, (325473/1000000)⟩, ⟨125, true, (425109/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (512285412907/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50557940469/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 41, 42, 43, 44, 45, 46, 47, 48, 50, 53, 54, 59, 60, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 34, [37, 68, 17, 10, 29, 42, 55], ⟨178, true, (148241/1000000)⟩⟩, ⟨.polynomial 91, [48, 69, 70, 11, 30, 14, 47], ⟨259, true, (56191/200000)⟩⟩, ⟨.polynomial 35, [91, 14, 34, 35, 37, 10, 66], ⟨279, true, (232999/1000000)⟩⟩, ⟨.polynomial 39, [29, 89, 10], ⟨25, true, (177127/500000)⟩⟩, ⟨.polynomial 103, [30, 18, 82], ⟨29, true, (36067/125000)⟩⟩, ⟨.polynomial 92, [69, 30, 91], ⟨356, false, (597877/1000000)⟩⟩, ⟨.polynomial 41, [31, 91, 79], ⟨13, true, (185469/500000)⟩⟩, ⟨.polynomial 42, [32, 21, 10], ⟨39, true, (246933/500000)⟩⟩]
def state56 : List Endpoint := [⟨39, true, (246933/500000)⟩, ⟨13, true, (185469/500000)⟩, ⟨356, false, (597877/1000000)⟩, ⟨29, true, (36067/125000)⟩, ⟨25, true, (177127/500000)⟩, ⟨279, true, (232999/1000000)⟩, ⟨259, true, (56191/200000)⟩, ⟨178, true, (148241/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 43, [96, 94, 24], ⟨45, true, (81789/200000)⟩⟩, ⟨.polynomial 46, [95, 92, 24], ⟨57, true, (44053/125000)⟩⟩, ⟨.polynomial 47, [95, 34, 19], ⟨18, true, (369313/1000000)⟩⟩, ⟨.polynomial 117, [94, 25, 56], ⟨79, true, (9273/25000)⟩⟩, ⟨.polynomial 93, [19, 91, 13], ⟨125, true, (434583/1000000)⟩⟩, ⟨.polynomial 51, [93, 23, 26], ⟨258, true, (186357/500000)⟩⟩, ⟨.polynomial 53, [88, 22, 26], ⟨359, true, (442891/1000000)⟩⟩, ⟨.polynomial 54, [28, 27, 83], ⟨589, true, (101857/250000)⟩⟩]
def state57 : List Endpoint := [⟨589, true, (101857/250000)⟩, ⟨359, true, (442891/1000000)⟩, ⟨258, true, (186357/500000)⟩, ⟨125, true, (434583/1000000)⟩, ⟨79, true, (9273/25000)⟩, ⟨18, true, (369313/1000000)⟩, ⟨57, true, (44053/125000)⟩, ⟨45, true, (81789/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 112, [1, 10], ⟨569, true, (3681/20000)⟩⟩, ⟨.polynomial 104, [36], ⟨135, false, (108851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [85, 25, 104, 44, 102, 47, 87], ⟨169, true, (122399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 97, 33, 45, 58, 51, 4], ⟨356, true, (89659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [86, 98, 34, 46, 60, 61, 28], ⟨367, true, (89061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [87, 99, 35, 47, 59, 7, 5], ⟨568, true, (441419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [86, 2, 108, 47, 86], ⟨36, false, (8363/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [87, 3, 109, 48, 14, 42], ⟨456, true, (223041/1000000)⟩⟩]
def state58 : List Endpoint := [⟨456, true, (223041/1000000)⟩, ⟨36, false, (8363/25000)⟩, ⟨568, true, (441419/1000000)⟩, ⟨367, true, (89061/500000)⟩, ⟨356, true, (89659/200000)⟩, ⟨169, true, (122399/1000000)⟩, ⟨135, false, (108851/125000)⟩, ⟨569, true, (3681/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [88, 98, 14, 64, 88], ⟨37, false, (430391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [89, 99, 15, 65, 48, 85], ⟨78, false, (9677/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [90, 100, 16, 66, 19, 8], ⟨137, false, (194271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [91, 101, 17, 67, 31, 102], ⟨157, true, (223749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [92, 102, 18, 68, 46, 13], ⟨579, true, (48759/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [93, 103, 19, 69, 18, 50, 78], ⟨178, false, (156817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [93, 103, 115, 55, 35, 73, 29], ⟨678, true, (12759/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 104, 116, 56, 19, 39, 75], ⟨679, true, (184313/1000000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (184313/1000000)⟩, ⟨678, true, (12759/100000)⟩, ⟨178, false, (156817/500000)⟩, ⟨579, true, (48759/250000)⟩, ⟨157, true, (223749/1000000)⟩, ⟨137, false, (194271/500000)⟩, ⟨78, false, (9677/25000)⟩, ⟨37, false, (430391/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [93, 8, 118, 120, 68, 28], ⟨26, true, (9807/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [67, 48, 116, 119, 71, 38], ⟨68, true, (167263/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [68, 49, 117, 120, 123, 66, 75], ⟨236, true, (155439/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [69, 50, 118, 121, 102, 115], ⟨256, false, (421019/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [70, 51, 119, 122, 63, 22, 46], ⟨268, true, (43011/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [71, 52, 120, 123, 99, 22, 45], ⟨369, false, (215063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 49, 35, 119, 120, 114, 58], ⟨378, true, (98379/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [92, 20, 117, 118, 121, 60, 59], ⟨368, true, (13471/125000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (13471/125000)⟩, ⟨378, true, (98379/1000000)⟩, ⟨369, false, (215063/500000)⟩, ⟨268, true, (43011/250000)⟩, ⟨256, false, (421019/1000000)⟩, ⟨236, true, (155439/1000000)⟩, ⟨68, true, (167263/1000000)⟩, ⟨26, true, (9807/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [92, 51, 48, 42, 71, 77, 69], ⟨127, true, (394387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [93, 52, 49, 43, 6, 71, 119], ⟨267, true, (151211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [36, 57, 21, 116, 118, 113, 70], ⟨478, true, (33279/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,6, true⟩, [37, 58, 22, 117, 37], ⟨567, false, (65351/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [94, 112, 55, 1, 80, 71, 39], ⟨27, true, (94001/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [95, 113, 56, 2, 122, 66, 51], ⟨137, true, (203797/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [95, 45, 59, 18, 78, 77, 128], ⟨237, true, (35407/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [95, 115, 18, 60, 86, 70, 39], ⟨37, true, (268493/1000000)⟩⟩]
def state61 : List Endpoint := [⟨37, true, (268493/1000000)⟩, ⟨237, true, (35407/200000)⟩, ⟨137, true, (203797/1000000)⟩, ⟨27, true, (94001/500000)⟩, ⟨567, false, (65351/200000)⟩, ⟨478, true, (33279/250000)⟩, ⟨267, true, (151211/1000000)⟩, ⟨127, true, (394387/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨37, true, (268493/1000000)⟩, ⟨237, true, (35407/200000)⟩, ⟨137, true, (203797/1000000)⟩, ⟨27, true, (94001/500000)⟩, ⟨567, false, (65351/200000)⟩, ⟨478, true, (33279/250000)⟩, ⟨267, true, (151211/1000000)⟩, ⟨127, true, (394387/1000000)⟩, ⟨368, true, (13471/125000)⟩, ⟨378, true, (98379/1000000)⟩, ⟨369, false, (215063/500000)⟩, ⟨268, true, (43011/250000)⟩, ⟨256, false, (421019/1000000)⟩, ⟨236, true, (155439/1000000)⟩, ⟨68, true, (167263/1000000)⟩, ⟨26, true, (9807/100000)⟩, ⟨679, true, (184313/1000000)⟩, ⟨678, true, (12759/100000)⟩, ⟨178, false, (156817/500000)⟩, ⟨579, true, (48759/250000)⟩, ⟨157, true, (223749/1000000)⟩, ⟨137, false, (194271/500000)⟩, ⟨78, false, (9677/25000)⟩, ⟨37, false, (430391/1000000)⟩, ⟨456, true, (223041/1000000)⟩, ⟨36, false, (8363/25000)⟩, ⟨568, true, (441419/1000000)⟩, ⟨367, true, (89061/500000)⟩, ⟨356, true, (89659/200000)⟩, ⟨169, true, (122399/1000000)⟩, ⟨135, false, (108851/125000)⟩, ⟨569, true, (3681/20000)⟩, ⟨125, true, (434583/1000000)⟩, ⟨57, true, (44053/125000)⟩, ⟨39, true, (246933/500000)⟩, ⟨13, true, (185469/500000)⟩, ⟨259, true, (56191/200000)⟩, ⟨178, true, (148241/1000000)⟩, ⟨689, true, (216533/1000000)⟩, ⟨156, true, (177551/1000000)⟩, ⟨347, true, (23617/200000)⟩, ⟨15, true, (165823/1000000)⟩, ⟨78, true, (104877/500000)⟩, ⟨256, true, (2563/15625)⟩, ⟨379, true, (77843/500000)⟩, ⟨168, true, (109699/1000000)⟩, ⟨578, true, (120223/1000000)⟩, ⟨69, true, (49157/500000)⟩, ⟨345, true, (16149/125000)⟩, ⟨358, true, (51823/500000)⟩, ⟨38, true, (108197/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (127423/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 38, 40, 41, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 61, 62, 67, 70, 71, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [51, 71, 19, 46, 39, 45, 29], ⟨167, true, (60663/500000)⟩⟩, ⟨.polynomial 59, [85, 28], ⟨35, true, (194493/250000)⟩⟩, ⟨.polynomial 60, [86, 19], ⟨58, true, (9093/12500)⟩⟩, ⟨.polynomial 61, [76, 2], ⟨124, true, (90147/125000)⟩⟩, ⟨.polynomial 62, [7, 92, 86], ⟨24, true, (187001/500000)⟩⟩, ⟨.polynomial 105, [20, 92, 48], ⟨25, true, (177551/500000)⟩⟩, ⟨.polynomial 64, [73, 6, 83], ⟨57, false, (257161/500000)⟩⟩, ⟨.polynomial 0, [96, 94, 31], ⟨45, true, (409041/1000000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (409041/1000000)⟩, ⟨57, false, (257161/500000)⟩, ⟨25, true, (177551/500000)⟩, ⟨24, true, (187001/500000)⟩, ⟨124, true, (90147/125000)⟩, ⟨58, true, (9093/12500)⟩, ⟨35, true, (194493/250000)⟩, ⟨167, true, (60663/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [96, 50, 13], ⟨48, true, (43587/100000)⟩⟩, ⟨.polynomial 69, [95, 93, 8], ⟨17, true, (153663/500000)⟩⟩, ⟨.polynomial 70, [94, 57, 26], ⟨79, true, (375627/1000000)⟩⟩, ⟨.polynomial 71, [25, 58, 49], ⟨89, true, (48211/100000)⟩⟩, ⟨.polynomial 72, [13, 93, 89], ⟨235, true, (72607/200000)⟩⟩, ⟨.polynomial 73, [26, 93, 89], ⟨123, true, (341439/1000000)⟩⟩, ⟨.polynomial 74, [96, 20, 87], ⟨246, true, (337211/1000000)⟩⟩, ⟨.polynomial 75, [95, 94, 44], ⟨129, true, (308399/1000000)⟩⟩]
def state63 : List Endpoint := [⟨129, true, (308399/1000000)⟩, ⟨246, true, (337211/1000000)⟩, ⟨123, true, (341439/1000000)⟩, ⟨235, true, (72607/200000)⟩, ⟨89, true, (48211/100000)⟩, ⟨79, true, (375627/1000000)⟩, ⟨17, true, (153663/500000)⟩, ⟨48, true, (43587/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 76, [56, 43, 89], ⟨346, true, (389207/1000000)⟩⟩, ⟨.polynomial 118, [94, 19, 37], ⟨135, true, (260273/500000)⟩⟩, ⟨.polynomial 77, [95, 62, 37], ⟨359, true, (221861/500000)⟩⟩, ⟨.polynomial 78, [92, 24, 36], ⟨468, true, (176853/500000)⟩⟩, ⟨.polynomial 119, [40, 66, 57], ⟨158, true, (492213/1000000)⟩⟩, ⟨.polynomial 79, [67, 40, 92], ⟨589, true, (408259/1000000)⟩⟩, ⟨.polynomial 2, [112, 19, 16, 72, 89], ⟨28, true, (121113/1000000)⟩⟩, ⟨.polynomial 95, [18, 110, 17, 112, 87], ⟨26, true, (98627/1000000)⟩⟩]
def state64 : List Endpoint := [⟨26, true, (98627/1000000)⟩, ⟨28, true, (121113/1000000)⟩, ⟨589, true, (408259/1000000)⟩, ⟨158, true, (492213/1000000)⟩, ⟨468, true, (176853/500000)⟩, ⟨359, true, (221861/500000)⟩, ⟨135, true, (260273/500000)⟩, ⟨346, true, (389207/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 80, [22, 108, 24, 111, 17], ⟨36, true, (94611/500000)⟩⟩, ⟨.polynomial 96, [112, 67, 22, 109, 18], ⟨68, true, (169463/1000000)⟩⟩, ⟨.polynomial 6, [116, 75, 24, 109, 86], ⟨38, true, (109083/1000000)⟩⟩, ⟨.polynomial 82, [25, 105, 0, 75, 95], ⟨358, true, (3277/31250)⟩⟩, ⟨.polynomial 106, [63, 37, 1, 30, 51], ⟨138, true, (136441/1000000)⟩⟩, ⟨.polynomial 97, [2, 73, 63, 38, 52], ⟨389, true, (76173/500000)⟩⟩, ⟨.polynomial 98, [28, 104, 22, 2, 93], ⟨345, true, (32879/250000)⟩⟩, ⟨.polynomial 107, [29, 103, 72, 12, 61], ⟨59, true, (8379/50000)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (8379/50000)⟩, ⟨345, true, (32879/250000)⟩, ⟨389, true, (76173/500000)⟩, ⟨138, true, (136441/1000000)⟩, ⟨358, true, (3277/31250)⟩, ⟨38, true, (109083/1000000)⟩, ⟨68, true, (169463/1000000)⟩, ⟨36, true, (94611/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 15, [28, 104, 16, 107, 89], ⟨149, true, (25699/200000)⟩⟩, ⟨.polynomial 108, [122, 61, 120, 16, 58], ⟨456, true, (116417/500000)⟩⟩, ⟨.polynomial 109, [121, 61, 118, 62, 59], ⟨567, true, (3483/20000)⟩⟩, ⟨.polynomial 113, [122, 51, 119, 66, 39], ⟨69, true, (52421/500000)⟩⟩, ⟨.polynomial 114, [69, 45, 78, 113, 59], ⟨578, true, (125881/1000000)⟩⟩, ⟨.polynomial 110, [70, 81, 26, 114, 60], ⟨579, true, (208649/1000000)⟩⟩, ⟨.polynomial 115, [126, 109, 27, 43, 60], ⟨479, true, (151521/1000000)⟩⟩, ⟨.polynomial 120, [72, 76, 29, 2, 61], ⟨157, true, (234913/1000000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (234913/1000000)⟩, ⟨479, true, (151521/1000000)⟩, ⟨579, true, (208649/1000000)⟩, ⟨578, true, (125881/1000000)⟩, ⟨69, true, (52421/500000)⟩, ⟨567, true, (3483/20000)⟩, ⟨456, true, (116417/500000)⟩, ⟨149, true, (25699/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨157, true, (234913/1000000)⟩, ⟨479, true, (151521/1000000)⟩, ⟨579, true, (208649/1000000)⟩, ⟨578, true, (125881/1000000)⟩, ⟨69, true, (52421/500000)⟩, ⟨567, true, (3483/20000)⟩, ⟨456, true, (116417/500000)⟩, ⟨149, true, (25699/200000)⟩, ⟨59, true, (8379/50000)⟩, ⟨345, true, (32879/250000)⟩, ⟨389, true, (76173/500000)⟩, ⟨138, true, (136441/1000000)⟩, ⟨358, true, (3277/31250)⟩, ⟨38, true, (109083/1000000)⟩, ⟨68, true, (169463/1000000)⟩, ⟨36, true, (94611/500000)⟩, ⟨26, true, (98627/1000000)⟩, ⟨28, true, (121113/1000000)⟩, ⟨589, true, (408259/1000000)⟩, ⟨158, true, (492213/1000000)⟩, ⟨468, true, (176853/500000)⟩, ⟨359, true, (221861/500000)⟩, ⟨135, true, (260273/500000)⟩, ⟨129, true, (308399/1000000)⟩, ⟨246, true, (337211/1000000)⟩, ⟨123, true, (341439/1000000)⟩, ⟨235, true, (72607/200000)⟩, ⟨89, true, (48211/100000)⟩, ⟨79, true, (375627/1000000)⟩, ⟨48, true, (43587/100000)⟩, ⟨45, true, (409041/1000000)⟩, ⟨57, false, (257161/500000)⟩, ⟨24, true, (187001/500000)⟩, ⟨124, true, (90147/125000)⟩, ⟨58, true, (9093/12500)⟩, ⟨35, true, (194493/250000)⟩, ⟨37, true, (268493/1000000)⟩, ⟨237, true, (35407/200000)⟩, ⟨478, true, (33279/250000)⟩, ⟨127, true, (394387/1000000)⟩, ⟨368, true, (13471/125000)⟩, ⟨378, true, (98379/1000000)⟩, ⟨369, false, (215063/500000)⟩, ⟨268, true, (43011/250000)⟩, ⟨256, false, (421019/1000000)⟩, ⟨236, true, (155439/1000000)⟩, ⟨679, true, (184313/1000000)⟩, ⟨178, false, (156817/500000)⟩, ⟨137, false, (194271/500000)⟩, ⟨568, true, (441419/1000000)⟩, ⟨356, true, (89659/200000)⟩, ⟨169, true, (122399/1000000)⟩, ⟨135, false, (108851/125000)⟩, ⟨569, true, (3681/20000)⟩, ⟨125, true, (434583/1000000)⟩, ⟨57, true, (44053/125000)⟩, ⟨259, true, (56191/200000)⟩, ⟨178, true, (148241/1000000)⟩, ⟨15, true, (165823/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 38, 40, 41, 45, 47, 48, 49, 50, 51, 52, 53, 56, 58, 61, 66, 68, 69, 70, 71, 72, 73, 76, 77, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 116, [37, 57, 39, 41, 48], ⟨278, true, (167403/1000000)⟩⟩, ⟨.polynomial 121, [54, 98, 87, 36, 57, 16, 74], ⟨256, true, (170551/1000000)⟩⟩, ⟨.polynomial 84, [85, 36, 42, 60, 13, 96, 77], ⟨168, true, (112137/1000000)⟩⟩, ⟨.polynomial 122, [60, 38, 44, 61, 14, 58, 74], ⟨137, true, (205101/1000000)⟩⟩, ⟨.polynomial 20, [45, 12, 83, 39, 14, 59, 75], ⟨379, true, (40663/250000)⟩⟩, ⟨.polynomial 111, [27, 91, 85, 50, 26, 92, 49], ⟨139, true, (49467/200000)⟩⟩, ⟨.polynomial 123, [25, 92, 24, 93, 86, 49, 50], ⟨189, true, (23691/100000)⟩⟩, ⟨.polynomial 124, [87, 44, 1, 95, 28, 46, 59], ⟨279, true, (123141/500000)⟩⟩]
def state67 : List Endpoint := [⟨279, true, (123141/500000)⟩, ⟨189, true, (23691/100000)⟩, ⟨139, true, (49467/200000)⟩, ⟨379, true, (40663/250000)⟩, ⟨137, true, (205101/1000000)⟩, ⟨168, true, (112137/1000000)⟩, ⟨256, true, (170551/1000000)⟩, ⟨278, true, (167403/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 26, [87, 43, 35, 92, 36, 20, 70], ⟨78, true, (214533/1000000)⟩⟩, ⟨.polynomial 99, [89, 24, 101, 59, 17, 92, 51], ⟨15, true, (87037/500000)⟩⟩, ⟨.polynomial 100, [90, 55, 33, 60, 66, 93, 75], ⟨369, true, (43209/200000)⟩⟩, ⟨.polynomial 87, [41, 52, 93, 47, 40, 95, 82], ⟨347, true, (120677/1000000)⟩⟩, ⟨.polynomial 101, [66, 7, 92, 49, 35, 96, 60], ⟨259, true, (298117/1000000)⟩⟩, ⟨.polynomial 88, [48, 64, 34, 106, 21, 96, 86], ⟨156, true, (181843/1000000)⟩⟩, ⟨.polynomial 102, [94, 57, 37, 63, 1, 11, 79], ⟨689, true, (224169/1000000)⟩⟩, ⟨.polynomial 34, [48, 94, 22, 14, 38, 53, 81], ⟨178, true, (149879/1000000)⟩⟩]
def state68 : List Endpoint := [⟨178, true, (149879/1000000)⟩, ⟨689, true, (224169/1000000)⟩, ⟨156, true, (181843/1000000)⟩, ⟨259, true, (298117/1000000)⟩, ⟨347, true, (120677/1000000)⟩, ⟨369, true, (43209/200000)⟩, ⟨15, true, (87037/500000)⟩, ⟨78, true, (214533/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 91, [70, 95, 96, 15, 39, 19, 63], ⟨259, true, (302283/1000000)⟩⟩, ⟨.polynomial 39, [33, 111, 15], ⟨25, true, (181089/500000)⟩⟩, ⟨.polynomial 103, [34, 22, 104], ⟨29, true, (296469/1000000)⟩⟩, ⟨.polynomial 92, [94, 34, 113], ⟨356, false, (593593/1000000)⟩⟩, ⟨.polynomial 41, [35, 113, 103], ⟨13, true, (187611/500000)⟩⟩, ⟨.polynomial 42, [36, 25, 10], ⟨39, true, (510109/1000000)⟩⟩, ⟨.polynomial 43, [118, 116, 28], ⟨45, true, (209417/500000)⟩⟩, ⟨.polynomial 46, [117, 114, 28], ⟨57, true, (7203/20000)⟩⟩]
def state69 : List Endpoint := [⟨57, true, (7203/20000)⟩, ⟨45, true, (209417/500000)⟩, ⟨39, true, (510109/1000000)⟩, ⟨13, true, (187611/500000)⟩, ⟨356, false, (593593/1000000)⟩, ⟨29, true, (296469/1000000)⟩, ⟨25, true, (181089/500000)⟩, ⟨259, true, (302283/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 47, [117, 38, 21], ⟨18, true, (1873/5000)⟩⟩, ⟨.polynomial 117, [116, 29, 71], ⟨79, true, (76431/200000)⟩⟩, ⟨.polynomial 125, [40, 30, 11], ⟨89, true, (249237/500000)⟩⟩, ⟨.polynomial 126, [94, 51, 114], ⟨146, false, (221183/500000)⟩⟩, ⟨.polynomial 93, [26, 115, 14], ⟨125, true, (222697/500000)⟩⟩, ⟨.polynomial 51, [117, 28, 32], ⟨258, true, (96571/250000)⟩⟩, ⟨.polynomial 127, [114, 26, 30], ⟨135, true, (266507/500000)⟩⟩, ⟨.polynomial 53, [115, 26, 33], ⟨359, true, (464301/1000000)⟩⟩]
def state70 : List Endpoint := [⟨359, true, (464301/1000000)⟩, ⟨135, true, (266507/500000)⟩, ⟨258, true, (96571/250000)⟩, ⟨125, true, (222697/500000)⟩, ⟨146, false, (221183/500000)⟩, ⟨89, true, (249237/500000)⟩, ⟨79, true, (76431/200000)⟩, ⟨18, true, (1873/5000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨359, true, (464301/1000000)⟩, ⟨135, true, (266507/500000)⟩, ⟨258, true, (96571/250000)⟩, ⟨125, true, (222697/500000)⟩, ⟨146, false, (221183/500000)⟩, ⟨89, true, (249237/500000)⟩, ⟨79, true, (76431/200000)⟩, ⟨18, true, (1873/5000)⟩, ⟨57, true, (7203/20000)⟩, ⟨45, true, (209417/500000)⟩, ⟨39, true, (510109/1000000)⟩, ⟨13, true, (187611/500000)⟩, ⟨356, false, (593593/1000000)⟩, ⟨29, true, (296469/1000000)⟩, ⟨25, true, (181089/500000)⟩, ⟨259, true, (302283/1000000)⟩, ⟨178, true, (149879/1000000)⟩, ⟨156, true, (181843/1000000)⟩, ⟨347, true, (120677/1000000)⟩, ⟨15, true, (87037/500000)⟩, ⟨78, true, (214533/1000000)⟩, ⟨279, true, (123141/500000)⟩, ⟨189, true, (23691/100000)⟩, ⟨139, true, (49467/200000)⟩, ⟨379, true, (40663/250000)⟩, ⟨168, true, (112137/1000000)⟩, ⟨256, true, (170551/1000000)⟩, ⟨479, true, (151521/1000000)⟩, ⟨579, true, (208649/1000000)⟩, ⟨578, true, (125881/1000000)⟩, ⟨69, true, (52421/500000)⟩, ⟨567, true, (3483/20000)⟩, ⟨456, true, (116417/500000)⟩, ⟨59, true, (8379/50000)⟩, ⟨345, true, (32879/250000)⟩, ⟨389, true, (76173/500000)⟩, ⟨138, true, (136441/1000000)⟩, ⟨358, true, (3277/31250)⟩, ⟨38, true, (109083/1000000)⟩, ⟨36, true, (94611/500000)⟩, ⟨26, true, (98627/1000000)⟩, ⟨28, true, (121113/1000000)⟩, ⟨468, true, (176853/500000)⟩, ⟨129, true, (308399/1000000)⟩, ⟨246, true, (337211/1000000)⟩, ⟨123, true, (341439/1000000)⟩, ⟨235, true, (72607/200000)⟩, ⟨57, false, (257161/500000)⟩, ⟨24, true, (187001/500000)⟩, ⟨124, true, (90147/125000)⟩, ⟨58, true, (9093/12500)⟩, ⟨35, true, (194493/250000)⟩, ⟨37, true, (268493/1000000)⟩, ⟨237, true, (35407/200000)⟩, ⟨378, true, (98379/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨129, false, (109808253231/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨89, false, (219069/250000)⟩, ⟨59, false, (39971986947/62500000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨45, false, (687500418819/1000000000000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 52, 55, 56, 57, 58, 63, 64, 65, 66, 67, 68, 69, 73, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 54, [29, 28, 75], ⟨589, true, (42753/100000)⟩⟩, ⟨.polynomial 54, [30, 56, 76], ⟨579, false, (45511/100000)⟩⟩, ⟨.polynomial 112, [2, 14], ⟨569, true, (194891/1000000)⟩⟩, ⟨.polynomial 128, [35, 7], ⟨145, true, (132151/1000000)⟩⟩, ⟨.polynomial 104, [38], ⟨135, false, (217121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [79, 31, 95, 45, 93, 48, 81], ⟨169, true, (153/1250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 88, 36, 46, 57, 52, 6], ⟨356, true, (455263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 89, 37, 47, 59, 60, 31], ⟨367, true, (184203/1000000)⟩⟩]
def state71 : List Endpoint := [⟨367, true, (184203/1000000)⟩, ⟨356, true, (455263/1000000)⟩, ⟨169, true, (153/1250)⟩, ⟨135, false, (217121/250000)⟩, ⟨145, true, (132151/1000000)⟩, ⟨569, true, (194891/1000000)⟩, ⟨579, false, (45511/100000)⟩, ⟨589, true, (42753/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [81, 90, 38, 48, 58, 10, 7], ⟨568, true, (90849/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [80, 2, 99, 48, 80], ⟨36, false, (5118/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [81, 3, 100, 49, 81], ⟨56, false, (23133/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [82, 91, 19, 63, 82], ⟨37, false, (84533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [83, 92, 20, 64, 50, 79], ⟨78, false, (378031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [84, 93, 21, 65, 24, 8], ⟨137, false, (94821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [85, 94, 22, 66, 33, 15], ⟨157, true, (59417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [86, 95, 23, 67, 48, 15], ⟨579, true, (208723/1000000)⟩⟩]
def state72 : List Endpoint := [⟨579, true, (208723/1000000)⟩, ⟨157, true, (59417/250000)⟩, ⟨137, false, (94821/250000)⟩, ⟨78, false, (378031/1000000)⟩, ⟨37, false, (84533/200000)⟩, ⟨56, false, (23133/100000)⟩, ⟨36, false, (5118/15625)⟩, ⟨568, true, (90849/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [87, 96, 24, 68, 23, 52, 72], ⟨178, false, (75517/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 97, 25, 69, 105, 40, 93], ⟨179, true, (31293/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 97, 107, 57, 38, 72, 34], ⟨678, true, (129707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 98, 108, 58, 25, 43, 1], ⟨679, true, (5917/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 99, 109, 59, 25, 55, 42], ⟨689, true, (7057/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [89, 53, 111, 113, 69, 35], ⟨26, true, (19917/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [69, 53, 109, 112, 72, 42], ⟨68, true, (21291/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [70, 54, 110, 113, 116, 69, 76], ⟨236, true, (157023/1000000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (157023/1000000)⟩, ⟨68, true, (21291/125000)⟩, ⟨26, true, (19917/200000)⟩, ⟨689, true, (7057/31250)⟩, ⟨679, true, (5917/31250)⟩, ⟨678, true, (129707/1000000)⟩, ⟨179, true, (31293/200000)⟩, ⟨178, false, (75517/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [71, 55, 111, 114, 98, 108], ⟨256, false, (41813/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [72, 56, 112, 115, 13, 105], ⟨367, false, (63249/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [73, 57, 113, 116, 95, 26, 50], ⟨369, false, (420489/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,9, true⟩, [74, 58, 114, 117, 93, 25], ⟨569, false, (490557/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [75, 59, 115, 118, 93, 27, 103], ⟨689, false, (465257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [96, 20, 6, 119, 96], ⟨568, false, (153237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [92, 57, 51, 115, 116, 111, 65], ⟨378, true, (99381/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [91, 25, 113, 114, 117, 67, 66], ⟨368, true, (11041/100000)⟩⟩]
def state74 : List Endpoint := [⟨368, true, (11041/100000)⟩, ⟨378, true, (99381/1000000)⟩, ⟨568, false, (153237/250000)⟩, ⟨689, false, (465257/1000000)⟩, ⟨569, false, (490557/1000000)⟩, ⟨369, false, (420489/1000000)⟩, ⟨367, false, (63249/250000)⟩, ⟨256, false, (41813/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [91, 59, 56, 50, 77, 81, 75], ⟨127, true, (49861/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [92, 60, 57, 51, 9, 77, 115], ⟨267, true, (154989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [46, 65, 26, 114, 105, 23], ⟨57, false, (25153/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 66, 27, 115, 116, 113, 77], ⟨478, true, (26769/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,6, true⟩, [48, 67, 28, 116, 48], ⟨567, false, (31639/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [94, 112, 64, 1, 85, 78, 50], ⟨27, true, (95589/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [94, 54, 67, 23, 84, 83, 124], ⟨237, true, (90003/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 6,9, false⟩, [9, 20, 68, 70, 11, 10], ⟨679, false, (11957/31250)⟩⟩]
def state75 : List Endpoint := [⟨679, false, (11957/31250)⟩, ⟨237, true, (90003/500000)⟩, ⟨27, true, (95589/500000)⟩, ⟨567, false, (31639/100000)⟩, ⟨478, true, (26769/200000)⟩, ⟨57, false, (25153/50000)⟩, ⟨267, true, (154989/1000000)⟩, ⟨127, true, (49861/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨679, false, (11957/31250)⟩, ⟨237, true, (90003/500000)⟩, ⟨27, true, (95589/500000)⟩, ⟨567, false, (31639/100000)⟩, ⟨478, true, (26769/200000)⟩, ⟨57, false, (25153/50000)⟩, ⟨267, true, (154989/1000000)⟩, ⟨127, true, (49861/125000)⟩, ⟨368, true, (11041/100000)⟩, ⟨378, true, (99381/1000000)⟩, ⟨369, false, (420489/1000000)⟩, ⟨367, false, (63249/250000)⟩, ⟨256, false, (41813/100000)⟩, ⟨236, true, (157023/1000000)⟩, ⟨68, true, (21291/125000)⟩, ⟨26, true, (19917/200000)⟩, ⟨689, true, (7057/31250)⟩, ⟨679, true, (5917/31250)⟩, ⟨678, true, (129707/1000000)⟩, ⟨178, false, (75517/250000)⟩, ⟨579, true, (208723/1000000)⟩, ⟨157, true, (59417/250000)⟩, ⟨137, false, (94821/250000)⟩, ⟨78, false, (378031/1000000)⟩, ⟨37, false, (84533/200000)⟩, ⟨36, false, (5118/15625)⟩, ⟨367, true, (184203/1000000)⟩, ⟨356, true, (455263/1000000)⟩, ⟨169, true, (153/1250)⟩, ⟨135, false, (217121/250000)⟩, ⟨145, true, (132151/1000000)⟩, ⟨569, true, (194891/1000000)⟩, ⟨135, true, (266507/500000)⟩, ⟨125, true, (222697/500000)⟩, ⟨57, true, (7203/20000)⟩, ⟨45, true, (209417/500000)⟩, ⟨39, true, (510109/1000000)⟩, ⟨13, true, (187611/500000)⟩, ⟨259, true, (302283/1000000)⟩, ⟨178, true, (149879/1000000)⟩, ⟨156, true, (181843/1000000)⟩, ⟨347, true, (120677/1000000)⟩, ⟨15, true, (87037/500000)⟩, ⟨78, true, (214533/1000000)⟩, ⟨139, true, (49467/200000)⟩, ⟨379, true, (40663/250000)⟩, ⟨168, true, (112137/1000000)⟩, ⟨256, true, (170551/1000000)⟩, ⟨578, true, (125881/1000000)⟩, ⟨69, true, (52421/500000)⟩, ⟨345, true, (32879/250000)⟩, ⟨138, true, (136441/1000000)⟩, ⟨358, true, (3277/31250)⟩, ⟨38, true, (109083/1000000)⟩, ⟨35, true, (194493/250000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨58, false, (219069/250000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨34, false, (41216854419/50000000000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 41, 43, 48, 49, 50, 51, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 74, 76, 77, 78, 91, 95, 96, 97, 98, 99, 101, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 71, 20, 48, 54, 53, 36], ⟨37, true, (138139/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 72, 21, 49, 33, 52, 45], ⟨137, true, (211873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 73, 22, 50, 42, 48, 30], ⟨167, true, (15459/125000)⟩⟩, ⟨.polynomial 59, [86, 29], ⟨35, true, (784053/1000000)⟩⟩, ⟨.polynomial 60, [87, 22], ⟨58, true, (729557/1000000)⟩⟩, ⟨.polynomial 61, [78, 2], ⟨124, true, (361761/500000)⟩⟩, ⟨.polynomial 62, [8, 93, 87], ⟨24, true, (188589/500000)⟩⟩, ⟨.polynomial 105, [22, 93, 54], ⟨25, true, (5674/15625)⟩⟩]
def state76 : List Endpoint := [⟨25, true, (5674/15625)⟩, ⟨24, true, (188589/500000)⟩, ⟨124, true, (361761/500000)⟩, ⟨58, true, (729557/1000000)⟩, ⟨35, true, (784053/1000000)⟩, ⟨167, true, (15459/125000)⟩, ⟨137, true, (211873/1000000)⟩, ⟨37, true, (138139/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 66, [95, 51, 12], ⟨48, true, (220689/500000)⟩⟩, ⟨.polynomial 69, [94, 92, 6], ⟨17, true, (38709/125000)⟩⟩, ⟨.polynomial 70, [93, 59, 27], ⟨79, true, (193593/500000)⟩⟩, ⟨.polynomial 71, [25, 60, 27], ⟨89, true, (250497/500000)⟩⟩, ⟨.polynomial 72, [13, 92, 88], ⟨235, true, (183003/500000)⟩⟩, ⟨.polynomial 73, [26, 92, 88], ⟨123, true, (343023/1000000)⟩⟩, ⟨.polynomial 74, [95, 20, 87], ⟨246, true, (340989/1000000)⟩⟩, ⟨.polynomial 75, [94, 93, 43], ⟨129, true, (771/2500)⟩⟩]
def state77 : List Endpoint := [⟨129, true, (771/2500)⟩, ⟨246, true, (340989/1000000)⟩, ⟨123, true, (343023/1000000)⟩, ⟨235, true, (183003/500000)⟩, ⟨89, true, (250497/500000)⟩, ⟨79, true, (193593/500000)⟩, ⟨17, true, (38709/125000)⟩, ⟨48, true, (220689/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 76, [57, 42, 89], ⟨346, true, (9947/25000)⟩⟩, ⟨.polynomial 118, [93, 15, 38], ⟨135, true, (542541/1000000)⟩⟩, ⟨.polynomial 77, [94, 63, 38], ⟨359, true, (743/1600)⟩⟩, ⟨.polynomial 78, [92, 23, 37], ⟨468, true, (44569/125000)⟩⟩, ⟨.polynomial 2, [109, 15, 12, 73, 87], ⟨28, true, (61349/500000)⟩⟩, ⟨.polynomial 129, [13, 104, 23, 107, 26], ⟨26, true, (4099/40000)⟩⟩, ⟨.polynomial 80, [18, 105, 21, 108, 27], ⟨36, true, (196021/1000000)⟩⟩, ⟨.polynomial 6, [112, 75, 19, 105, 86], ⟨38, true, (54993/500000)⟩⟩]
def state78 : List Endpoint := [⟨38, true, (54993/500000)⟩, ⟨36, true, (196021/1000000)⟩, ⟨26, true, (4099/40000)⟩, ⟨28, true, (61349/500000)⟩, ⟨468, true, (44569/125000)⟩, ⟨359, true, (743/1600)⟩, ⟨135, true, (542541/1000000)⟩, ⟨346, true, (9947/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 82, [20, 101, 0, 74, 92], ⟨358, true, (53001/500000)⟩⟩, ⟨.polynomial 106, [62, 34, 1, 23, 49], ⟨138, true, (143359/1000000)⟩⟩, ⟨.polynomial 97, [2, 71, 62, 35, 50], ⟨389, true, (162267/1000000)⟩⟩, ⟨.polynomial 98, [23, 101, 62, 2, 91], ⟨345, true, (66939/500000)⟩⟩, ⟨.polynomial 107, [24, 100, 70, 9, 57], ⟨59, true, (35407/200000)⟩⟩, ⟨.polynomial 15, [23, 101, 13, 59, 89], ⟨149, true, (130521/1000000)⟩⟩, ⟨.polynomial 108, [118, 57, 116, 13, 55], ⟨456, true, (60557/250000)⟩⟩, ⟨.polynomial 109, [117, 57, 114, 58, 56], ⟨567, true, (181559/1000000)⟩⟩]
def state79 : List Endpoint := [⟨567, true, (181559/1000000)⟩, ⟨456, true, (60557/250000)⟩, ⟨149, true, (130521/1000000)⟩, ⟨59, true, (35407/200000)⟩, ⟨345, true, (66939/500000)⟩, ⟨389, true, (162267/1000000)⟩, ⟨138, true, (143359/1000000)⟩, ⟨358, true, (53001/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 113, [118, 49, 115, 63, 35], ⟨69, true, (56471/500000)⟩⟩, ⟨.polynomial 114, [67, 42, 76, 109, 57], ⟨578, true, (65943/500000)⟩⟩, ⟨.polynomial 110, [68, 79, 23, 110, 58], ⟨579, true, (55947/250000)⟩⟩, ⟨.polynomial 115, [122, 106, 24, 39, 58], ⟨479, true, (31993/200000)⟩⟩, ⟨.polynomial 120, [70, 75, 26, 2, 59], ⟨157, true, (125413/500000)⟩⟩, ⟨.polynomial 116, [38, 76, 44, 46, 59], ⟨278, true, (175649/1000000)⟩⟩, ⟨.polynomial 121, [69, 127, 116, 34, 76, 15, 103], ⟨256, true, (44929/250000)⟩⟩, ⟨.polynomial 84, [114, 34, 47, 81, 13, 125, 106], ⟨168, true, (28659/250000)⟩⟩]
def state80 : List Endpoint := [⟨168, true, (28659/250000)⟩, ⟨256, true, (44929/250000)⟩, ⟨278, true, (175649/1000000)⟩, ⟨157, true, (125413/500000)⟩, ⟨479, true, (31993/200000)⟩, ⟨579, true, (55947/250000)⟩, ⟨578, true, (65943/500000)⟩, ⟨69, true, (56471/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨168, true, (28659/250000)⟩, ⟨256, true, (44929/250000)⟩, ⟨278, true, (175649/1000000)⟩, ⟨157, true, (125413/500000)⟩, ⟨479, true, (31993/200000)⟩, ⟨579, true, (55947/250000)⟩, ⟨578, true, (65943/500000)⟩, ⟨69, true, (56471/500000)⟩, ⟨567, true, (181559/1000000)⟩, ⟨456, true, (60557/250000)⟩, ⟨149, true, (130521/1000000)⟩, ⟨59, true, (35407/200000)⟩, ⟨345, true, (66939/500000)⟩, ⟨389, true, (162267/1000000)⟩, ⟨138, true, (143359/1000000)⟩, ⟨358, true, (53001/500000)⟩, ⟨38, true, (54993/500000)⟩, ⟨36, true, (196021/1000000)⟩, ⟨26, true, (4099/40000)⟩, ⟨28, true, (61349/500000)⟩, ⟨468, true, (44569/125000)⟩, ⟨359, true, (743/1600)⟩, ⟨135, true, (542541/1000000)⟩, ⟨129, true, (771/2500)⟩, ⟨246, true, (340989/1000000)⟩, ⟨123, true, (343023/1000000)⟩, ⟨235, true, (183003/500000)⟩, ⟨89, true, (250497/500000)⟩, ⟨79, true, (193593/500000)⟩, ⟨48, true, (220689/500000)⟩, ⟨24, true, (188589/500000)⟩, ⟨124, true, (361761/500000)⟩, ⟨35, true, (784053/1000000)⟩, ⟨37, true, (138139/500000)⟩, ⟨679, false, (11957/31250)⟩, ⟨237, true, (90003/500000)⟩, ⟨27, true, (95589/500000)⟩, ⟨478, true, (26769/200000)⟩, ⟨57, false, (25153/50000)⟩, ⟨127, true, (49861/125000)⟩, ⟨378, true, (99381/1000000)⟩, ⟨369, false, (420489/1000000)⟩, ⟨367, false, (63249/250000)⟩, ⟨256, false, (41813/100000)⟩, ⟨236, true, (157023/1000000)⟩, ⟨679, true, (5917/31250)⟩, ⟨178, false, (75517/250000)⟩, ⟨356, true, (455263/1000000)⟩, ⟨169, true, (153/1250)⟩, ⟨135, false, (217121/250000)⟩, ⟨125, true, (222697/500000)⟩, ⟨57, true, (7203/20000)⟩, ⟨45, true, (209417/500000)⟩, ⟨259, true, (302283/1000000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨359, false, (182463/250000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨124, false, (872577/1000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨58, false, (219069/250000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 39, 40, 41, 42, 44, 45, 47, 49, 50, 51, 52, 53, 57, 59, 67, 68, 69, 73, 74, 75, 78, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 20, [40, 11, 69, 32, 13, 51, 63], ⟨379, true, (84991/500000)⟩⟩, ⟨.polynomial 111, [23, 77, 71, 45, 22, 78, 44], ⟨139, true, (258881/1000000)⟩⟩, ⟨.polynomial 124, [72, 37, 0, 80, 23, 41, 51], ⟨279, true, (260281/1000000)⟩⟩, ⟨.polynomial 26, [72, 35, 30, 77, 31, 18, 60], ⟨78, true, (109989/500000)⟩⟩, ⟨.polynomial 99, [74, 21, 86, 51, 15, 77, 45], ⟨15, true, (229/1250)⟩⟩, ⟨.polynomial 100, [75, 49, 28, 52, 58, 78, 64], ⟨369, true, (6913/31250)⟩⟩, ⟨.polynomial 87, [58, 46, 78, 39, 35, 80, 69], ⟨347, true, (61833/500000)⟩⟩, ⟨.polynomial 130, [38, 6, 17, 42, 30, 0, 67], ⟨137, true, (106727/500000)⟩⟩]
def state81 : List Endpoint := [⟨137, true, (106727/500000)⟩, ⟨347, true, (61833/500000)⟩, ⟨369, true, (6913/31250)⟩, ⟨15, true, (229/1250)⟩, ⟨78, true, (109989/500000)⟩, ⟨279, true, (260281/1000000)⟩, ⟨139, true, (258881/1000000)⟩, ⟨379, true, (84991/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 88, [40, 56, 29, 91, 19, 81, 72], ⟨156, true, (93041/500000)⟩⟩, ⟨.polynomial 34, [40, 78, 19, 11, 32, 46, 69], ⟨178, true, (38007/250000)⟩⟩, ⟨.polynomial 91, [60, 79, 80, 12, 33, 16, 56], ⟨259, true, (65171/200000)⟩⟩, ⟨.polynomial 39, [29, 95, 12], ⟨25, true, (375191/1000000)⟩⟩, ⟨.polynomial 103, [30, 19, 88], ⟨29, true, (308417/1000000)⟩⟩, ⟨.polynomial 92, [79, 30, 97], ⟨356, false, (293397/500000)⟩⟩, ⟨.polynomial 41, [31, 97, 87], ⟨13, true, (382021/1000000)⟩⟩, ⟨.polynomial 42, [32, 22, 9], ⟨39, true, (530179/1000000)⟩⟩]
def state82 : List Endpoint := [⟨39, true, (530179/1000000)⟩, ⟨13, true, (382021/1000000)⟩, ⟨356, false, (293397/500000)⟩, ⟨29, true, (308417/1000000)⟩, ⟨25, true, (375191/1000000)⟩, ⟨259, true, (65171/200000)⟩, ⟨178, true, (38007/250000)⟩, ⟨156, true, (93041/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 43, [102, 100, 25], ⟨45, true, (107057/250000)⟩⟩, ⟨.polynomial 46, [101, 98, 25], ⟨57, true, (367559/1000000)⟩⟩, ⟨.polynomial 117, [99, 25, 63], ⟨79, true, (197643/500000)⟩⟩, ⟨.polynomial 126, [80, 43, 96], ⟨146, false, (109647/250000)⟩⟩, ⟨.polynomial 127, [94, 12, 23], ⟨135, true, (3483/6250)⟩⟩, ⟨.polynomial 53, [95, 20, 26], ⟨359, true, (48677/100000)⟩⟩, ⟨.polynomial 112, [0, 8], ⟨569, true, (103779/500000)⟩⟩, ⟨.polynomial 131, [65, 57], ⟨369, false, (404161/1000000)⟩⟩]
def state83 : List Endpoint := [⟨369, false, (404161/1000000)⟩, ⟨569, true, (103779/500000)⟩, ⟨359, true, (48677/100000)⟩, ⟨135, true, (3483/6250)⟩, ⟨146, false, (109647/250000)⟩, ⟨79, true, (197643/500000)⟩, ⟨57, true, (367559/1000000)⟩, ⟨45, true, (107057/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 128, [33, 4], ⟨145, true, (69189/500000)⟩⟩, ⟨.polynomial 104, [37], ⟨135, false, (433061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 102, 33, 44, 58, 52, 4], ⟨356, true, (463317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [94, 103, 34, 45, 60, 62, 26], ⟨367, true, (1909/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [94, 1, 112, 45, 94], ⟨36, false, (159749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [95, 2, 113, 46, 95], ⟨56, false, (216477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [96, 104, 12, 63, 96], ⟨37, false, (51907/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [97, 105, 13, 64, 47, 94], ⟨78, false, (369317/1000000)⟩⟩]
def state84 : List Endpoint := [⟨78, false, (369317/1000000)⟩, ⟨37, false, (51907/125000)⟩, ⟨56, false, (216477/1000000)⟩, ⟨36, false, (159749/500000)⟩, ⟨367, true, (1909/10000)⟩, ⟨356, true, (463317/1000000)⟩, ⟨135, false, (433061/500000)⟩, ⟨145, true, (69189/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, false, (369317/1000000)⟩, ⟨37, false, (51907/125000)⟩, ⟨56, false, (216477/1000000)⟩, ⟨36, false, (159749/500000)⟩, ⟨367, true, (1909/10000)⟩, ⟨135, false, (433061/500000)⟩, ⟨145, true, (69189/500000)⟩, ⟨369, false, (404161/1000000)⟩, ⟨569, true, (103779/500000)⟩, ⟨359, true, (48677/100000)⟩, ⟨135, true, (3483/6250)⟩, ⟨146, false, (109647/250000)⟩, ⟨79, true, (197643/500000)⟩, ⟨57, true, (367559/1000000)⟩, ⟨45, true, (107057/250000)⟩, ⟨39, true, (530179/1000000)⟩, ⟨13, true, (382021/1000000)⟩, ⟨356, false, (293397/500000)⟩, ⟨29, true, (308417/1000000)⟩, ⟨25, true, (375191/1000000)⟩, ⟨259, true, (65171/200000)⟩, ⟨178, true, (38007/250000)⟩, ⟨156, true, (93041/500000)⟩, ⟨347, true, (61833/500000)⟩, ⟨15, true, (229/1250)⟩, ⟨78, true, (109989/500000)⟩, ⟨279, true, (260281/1000000)⟩, ⟨139, true, (258881/1000000)⟩, ⟨379, true, (84991/500000)⟩, ⟨168, true, (28659/250000)⟩, ⟨256, true, (44929/250000)⟩, ⟨479, true, (31993/200000)⟩, ⟨579, true, (55947/250000)⟩, ⟨578, true, (65943/500000)⟩, ⟨69, true, (56471/500000)⟩, ⟨567, true, (181559/1000000)⟩, ⟨389, true, (162267/1000000)⟩, ⟨138, true, (143359/1000000)⟩, ⟨358, true, (53001/500000)⟩, ⟨36, true, (196021/1000000)⟩, ⟨28, true, (61349/500000)⟩, ⟨468, true, (44569/125000)⟩, ⟨129, true, (771/2500)⟩, ⟨246, true, (340989/1000000)⟩, ⟨123, true, (343023/1000000)⟩, ⟨235, true, (183003/500000)⟩, ⟨24, true, (188589/500000)⟩, ⟨124, true, (361761/500000)⟩, ⟨35, true, (784053/1000000)⟩, ⟨37, true, (138139/500000)⟩, ⟨237, true, (90003/500000)⟩, ⟨27, true, (95589/500000)⟩, ⟨57, false, (25153/50000)⟩, ⟨169, true, (153/1250)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨489, false, (134129354419/200000000000)⟩, ⟨349, false, (797273493921/1000000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨58, false, (219069/250000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨25, false, (17033769/25000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 45, 46, 47, 49, 51, 52, 55, 56, 57, 58, 62, 63, 64, 65, 67, 68, 70, 80, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [64, 72, 13, 49, 16, 5], ⟨137, false, (74019/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 73, 14, 50, 25, 11], ⟨157, true, (25333/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 74, 15, 51, 82, 29, 70], ⟨179, true, (20327/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 74, 84, 42, 15, 31, 0], ⟨679, true, (49163/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [56, 39, 83, 86, 23, 55], ⟨26, true, (104703/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [57, 40, 84, 87, 89, 50, 55], ⟨236, true, (79777/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [58, 41, 85, 88, 72, 82], ⟨256, false, (206119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 38, 33, 84, 85, 80, 43], ⟨378, true, (100447/1000000)⟩⟩]
def state85 : List Endpoint := [⟨378, true, (100447/1000000)⟩, ⟨256, false, (206119/500000)⟩, ⟨236, true, (79777/500000)⟩, ⟨26, true, (104703/1000000)⟩, ⟨679, true, (49163/250000)⟩, ⟨179, true, (20327/125000)⟩, ⟨157, true, (25333/100000)⟩, ⟨137, false, (74019/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [65, 39, 36, 31, 52, 55, 50], ⟨127, true, (100963/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [66, 40, 37, 32, 3, 52, 83], ⟨267, true, (6369/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [27, 45, 14, 82, 58, 49], ⟨37, true, (14307/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [28, 46, 15, 83, 75, 13], ⟨57, false, (60799/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [29, 47, 16, 84, 85, 82, 53], ⟨478, true, (134769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [69, 80, 44, 0, 59, 53, 31], ⟨27, true, (48827/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [69, 35, 47, 12, 59, 58, 92], ⟨237, true, (4583/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 82, 47, 48, 25, 52, 42], ⟨137, true, (111539/500000)⟩⟩]
def state86 : List Endpoint := [⟨137, true, (111539/500000)⟩, ⟨237, true, (4583/25000)⟩, ⟨27, true, (48827/250000)⟩, ⟨478, true, (134769/1000000)⟩, ⟨57, false, (60799/125000)⟩, ⟨37, true, (14307/50000)⟩, ⟨267, true, (6369/40000)⟩, ⟨127, true, (100963/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [70, 83, 48, 49, 38, 45, 69], ⟨167, true, (126013/1000000)⟩⟩, ⟨.polynomial 59, [96, 21], ⟨35, true, (3163/4000)⟩⟩, ⟨.polynomial 61, [87, 1], ⟨124, true, (725863/1000000)⟩⟩, ⟨.polynomial 105, [14, 101, 49], ⟨25, true, (377419/1000000)⟩⟩, ⟨.polynomial 66, [103, 45, 7], ⟨48, true, (447747/1000000)⟩⟩, ⟨.polynomial 68, [9, 103, 100], ⟨567, false, (37549/125000)⟩⟩, ⟨.polynomial 69, [103, 101, 5], ⟨17, true, (312013/1000000)⟩⟩, ⟨.polynomial 70, [102, 57, 19], ⟨79, true, (201297/500000)⟩⟩]
def state87 : List Endpoint := [⟨79, true, (201297/500000)⟩, ⟨17, true, (312013/1000000)⟩, ⟨567, false, (37549/125000)⟩, ⟨48, true, (447747/1000000)⟩, ⟨25, true, (377419/1000000)⟩, ⟨124, true, (725863/1000000)⟩, ⟨35, true, (3163/4000)⟩, ⟨167, true, (126013/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨79, true, (201297/500000)⟩, ⟨17, true, (312013/1000000)⟩, ⟨567, false, (37549/125000)⟩, ⟨48, true, (447747/1000000)⟩, ⟨25, true, (377419/1000000)⟩, ⟨124, true, (725863/1000000)⟩, ⟨35, true, (3163/4000)⟩, ⟨167, true, (126013/1000000)⟩, ⟨137, true, (111539/500000)⟩, ⟨237, true, (4583/25000)⟩, ⟨27, true, (48827/250000)⟩, ⟨478, true, (134769/1000000)⟩, ⟨57, false, (60799/125000)⟩, ⟨37, true, (14307/50000)⟩, ⟨267, true, (6369/40000)⟩, ⟨127, true, (100963/250000)⟩, ⟨378, true, (100447/1000000)⟩, ⟨256, false, (206119/500000)⟩, ⟨679, true, (49163/250000)⟩, ⟨179, true, (20327/125000)⟩, ⟨157, true, (25333/100000)⟩, ⟨137, false, (74019/200000)⟩, ⟨78, false, (369317/1000000)⟩, ⟨37, false, (51907/125000)⟩, ⟨36, false, (159749/500000)⟩, ⟨367, true, (1909/10000)⟩, ⟨135, false, (433061/500000)⟩, ⟨145, true, (69189/500000)⟩, ⟨369, false, (404161/1000000)⟩, ⟨569, true, (103779/500000)⟩, ⟨359, true, (48677/100000)⟩, ⟨146, false, (109647/250000)⟩, ⟨57, true, (367559/1000000)⟩, ⟨45, true, (107057/250000)⟩, ⟨39, true, (530179/1000000)⟩, ⟨356, false, (293397/500000)⟩, ⟨259, true, (65171/200000)⟩, ⟨178, true, (38007/250000)⟩, ⟨156, true, (93041/500000)⟩, ⟨347, true, (61833/500000)⟩, ⟨15, true, (229/1250)⟩, ⟨78, true, (109989/500000)⟩, ⟨379, true, (84991/500000)⟩, ⟨567, true, (181559/1000000)⟩, ⟨358, true, (53001/500000)⟩, ⟨129, true, (771/2500)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨125, false, (2586817581/3125000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨235, false, (75163/100000)⟩, ⟨58, false, (219069/250000)⟩, ⟨39, false, (41814599341/50000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 41, 44, 45, 46, 47, 48, 49, 52, 59, 62, 66, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 72, [9, 65, 61], ⟨235, true, (9233/25000)⟩⟩, ⟨.polynomial 74, [67, 15, 59], ⟨246, true, (13809/40000)⟩⟩, ⟨.polynomial 76, [41, 27, 60], ⟨346, true, (203783/500000)⟩⟩, ⟨.polynomial 118, [64, 11, 23], ⟨135, true, (8897/15625)⟩⟩, ⟨.polynomial 132, [65, 29, 47], ⟨356, true, (465459/1000000)⟩⟩, ⟨.polynomial 129, [9, 73, 15, 75, 17], ⟨26, true, (109507/1000000)⟩⟩, ⟨.polynomial 80, [12, 74, 19, 76, 18], ⟨36, true, (41181/200000)⟩⟩, ⟨.polynomial 6, [79, 51, 13, 74, 57], ⟨38, true, (27739/250000)⟩⟩]
def state88 : List Endpoint := [⟨38, true, (27739/250000)⟩, ⟨36, true, (41181/200000)⟩, ⟨26, true, (109507/1000000)⟩, ⟨356, true, (465459/1000000)⟩, ⟨135, true, (8897/15625)⟩, ⟨346, true, (203783/500000)⟩, ⟨246, true, (13809/40000)⟩, ⟨235, true, (9233/25000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 133, [14, 33, 1, 69, 43], ⟨37, true, (57977/200000)⟩⟩, ⟨.polynomial 97, [1, 51, 43, 25, 32], ⟨389, true, (5427/31250)⟩⟩, ⟨.polynomial 107, [16, 67, 50, 40, 36], ⟨59, true, (187867/1000000)⟩⟩, ⟨.polynomial 15, [16, 68, 56, 38, 59], ⟨149, true, (133103/1000000)⟩⟩, ⟨.polynomial 109, [82, 37, 80, 7, 36], ⟨567, true, (95527/500000)⟩⟩, ⟨.polynomial 134, [83, 20, 81, 51, 15], ⟨16, true, (96623/1000000)⟩⟩, ⟨.polynomial 113, [84, 32, 82, 43, 16], ⟨69, true, (125141/1000000)⟩⟩, ⟨.polynomial 135, [13, 75, 79, 12, 46], ⟨236, true, (19953/125000)⟩⟩]
def state89 : List Endpoint := [⟨236, true, (19953/125000)⟩, ⟨69, true, (125141/1000000)⟩, ⟨16, true, (96623/1000000)⟩, ⟨567, true, (95527/500000)⟩, ⟨149, true, (133103/1000000)⟩, ⟨59, true, (187867/1000000)⟩, ⟨389, true, (5427/31250)⟩, ⟨37, true, (57977/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 114, [48, 32, 57, 77, 39], ⟨578, true, (5527/40000)⟩⟩, ⟨.polynomial 136, [8, 73, 17, 33, 39], ⟨379, true, (36499/200000)⟩⟩, ⟨.polynomial 115, [89, 74, 18, 29, 40], ⟨479, true, (170331/1000000)⟩⟩, ⟨.polynomial 120, [51, 56, 20, 2, 41], ⟨157, true, (268039/1000000)⟩⟩, ⟨.polynomial 17, [52, 76, 20, 3, 42], ⟨579, true, (121591/500000)⟩⟩, ⟨.polynomial 116, [30, 58, 36, 37, 42], ⟨278, true, (184913/1000000)⟩⟩, ⟨.polynomial 137, [31, 41, 37, 4, 43], ⟨279, true, (279689/1000000)⟩⟩, ⟨.polynomial 121, [52, 95, 86, 29, 59, 16, 75], ⟨256, true, (95623/500000)⟩⟩]
def state90 : List Endpoint := [⟨256, true, (95623/500000)⟩, ⟨279, true, (279689/1000000)⟩, ⟨278, true, (184913/1000000)⟩, ⟨579, true, (121591/500000)⟩, ⟨157, true, (268039/1000000)⟩, ⟨479, true, (170331/1000000)⟩, ⟨379, true, (36499/200000)⟩, ⟨578, true, (5527/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨256, true, (95623/500000)⟩, ⟨279, true, (279689/1000000)⟩, ⟨278, true, (184913/1000000)⟩, ⟨579, true, (121591/500000)⟩, ⟨157, true, (268039/1000000)⟩, ⟨479, true, (170331/1000000)⟩, ⟨379, true, (36499/200000)⟩, ⟨578, true, (5527/40000)⟩, ⟨236, true, (19953/125000)⟩, ⟨69, true, (125141/1000000)⟩, ⟨16, true, (96623/1000000)⟩, ⟨567, true, (95527/500000)⟩, ⟨149, true, (133103/1000000)⟩, ⟨59, true, (187867/1000000)⟩, ⟨389, true, (5427/31250)⟩, ⟨37, true, (57977/200000)⟩, ⟨38, true, (27739/250000)⟩, ⟨36, true, (41181/200000)⟩, ⟨26, true, (109507/1000000)⟩, ⟨356, true, (465459/1000000)⟩, ⟨135, true, (8897/15625)⟩, ⟨235, true, (9233/25000)⟩, ⟨48, true, (447747/1000000)⟩, ⟨124, true, (725863/1000000)⟩, ⟨237, true, (4583/25000)⟩, ⟨27, true, (48827/250000)⟩, ⟨478, true, (134769/1000000)⟩, ⟨57, false, (60799/125000)⟩, ⟨378, true, (100447/1000000)⟩, ⟨256, false, (206119/500000)⟩, ⟨679, true, (49163/250000)⟩, ⟨137, false, (74019/200000)⟩, ⟨367, true, (1909/10000)⟩, ⟨369, false, (404161/1000000)⟩, ⟨359, true, (48677/100000)⟩, ⟨45, true, (107057/250000)⟩, ⟨129, true, (771/2500)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨58, false, (219069/250000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 29, 33, 34, 35, 36, 40, 41, 42, 45, 49, 52, 54, 57, 69, 70, 71, 73, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 111, [20, 50, 45, 8, 34, 51, 29], ⟨139, true, (137141/500000)⟩⟩, ⟨.polynomial 99, [46, 18, 56, 20, 14, 48, 34], ⟨15, true, (98857/500000)⟩⟩, ⟨.polynomial 87, [37, 30, 48, 17, 24, 50, 42], ⟨347, true, (127373/1000000)⟩⟩, ⟨.polynomial 138, [1, 9, 48, 18, 58, 51, 34], ⟨59, true, (193707/1000000)⟩⟩, ⟨.polynomial 130, [27, 10, 16, 28, 40, 1, 43], ⟨137, true, (7087/31250)⟩⟩, ⟨.polynomial 34, [28, 49, 17, 7, 41, 31, 44], ⟨178, true, (154559/1000000)⟩⟩, ⟨.polynomial 39, [24, 62, 6], ⟨25, true, (393753/1000000)⟩⟩, ⟨.polynomial 103, [25, 16, 57], ⟨29, true, (10239/31250)⟩⟩]
def state91 : List Endpoint := [⟨29, true, (10239/31250)⟩, ⟨25, true, (393753/1000000)⟩, ⟨178, true, (154559/1000000)⟩, ⟨137, true, (7087/31250)⟩, ⟨59, true, (193707/1000000)⟩, ⟨347, true, (127373/1000000)⟩, ⟨15, true, (98857/500000)⟩, ⟨139, true, (137141/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 92, [50, 25, 64], ⟨356, false, (57691/100000)⟩⟩, ⟨.polynomial 46, [65, 63, 20], ⟨57, true, (188527/500000)⟩⟩, ⟨.polynomial 139, [0, 50, 17], ⟨78, false, (361047/1000000)⟩⟩, ⟨.polynomial 117, [65, 20, 41], ⟨79, true, (414793/1000000)⟩⟩, ⟨.polynomial 48, [20, 63, 59], ⟨123, true, (43203/125000)⟩⟩, ⟨.polynomial 127, [61, 8, 17], ⟨135, true, (587823/1000000)⟩⟩, ⟨.polynomial 140, [62, 46, 25], ⟨356, true, (237477/500000)⟩⟩, ⟨.polynomial 53, [63, 21, 18], ⟨359, true, (518677/1000000)⟩⟩]
def state92 : List Endpoint := [⟨359, true, (518677/1000000)⟩, ⟨356, true, (237477/500000)⟩, ⟨135, true, (587823/1000000)⟩, ⟨123, true, (43203/125000)⟩, ⟨79, true, (414793/1000000)⟩, ⟨78, false, (361047/1000000)⟩, ⟨57, true, (188527/500000)⟩, ⟨356, false, (57691/100000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 141, [41, 5], ⟨28, true, (63189/500000)⟩⟩, ⟨.polynomial 112, [1, 8], ⟨569, true, (113087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 68, 27, 36, 33, 42, 24], ⟨367, true, (201653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [61, 4, 75, 36, 61], ⟨36, false, (307861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [62, 5, 76, 37, 62], ⟨56, false, (48739/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 69, 11, 36, 63], ⟨37, false, (405761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 70, 12, 37, 38, 62], ⟨78, false, (358207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 71, 13, 38, 21, 9], ⟨157, true, (137031/500000)⟩⟩]
def state93 : List Endpoint := [⟨157, true, (137031/500000)⟩, ⟨78, false, (358207/1000000)⟩, ⟨37, false, (405761/1000000)⟩, ⟨56, false, (48739/250000)⟩, ⟨36, false, (307861/1000000)⟩, ⟨367, true, (201653/1000000)⟩, ⟨569, true, (113087/500000)⟩, ⟨28, true, (63189/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨157, true, (137031/500000)⟩, ⟨78, false, (358207/1000000)⟩, ⟨37, false, (405761/1000000)⟩, ⟨56, false, (48739/250000)⟩, ⟨36, false, (307861/1000000)⟩, ⟨367, true, (201653/1000000)⟩, ⟨569, true, (113087/500000)⟩, ⟨28, true, (63189/500000)⟩, ⟨359, true, (518677/1000000)⟩, ⟨123, true, (43203/125000)⟩, ⟨79, true, (414793/1000000)⟩, ⟨57, true, (188527/500000)⟩, ⟨356, false, (57691/100000)⟩, ⟨29, true, (10239/31250)⟩, ⟨25, true, (393753/1000000)⟩, ⟨178, true, (154559/1000000)⟩, ⟨59, true, (193707/1000000)⟩, ⟨139, true, (137141/500000)⟩, ⟨256, true, (95623/500000)⟩, ⟨279, true, (279689/1000000)⟩, ⟨479, true, (170331/1000000)⟩, ⟨379, true, (36499/200000)⟩, ⟨578, true, (5527/40000)⟩, ⟨16, true, (96623/1000000)⟩, ⟨567, true, (95527/500000)⟩, ⟨389, true, (5427/31250)⟩, ⟨37, true, (57977/200000)⟩, ⟨36, true, (41181/200000)⟩, ⟨235, true, (9233/25000)⟩, ⟨27, true, (48827/250000)⟩, ⟨57, false, (60799/125000)⟩, ⟨589, false, (168497569653/250000000000)⟩, ⟨158, false, (164921095551/200000000000)⟩, ⟨249, false, (432455083697/500000000000)⟩, ⟨13, false, (131171338039/200000000000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 18, 20, 23, 24, 25, 29, 30, 31, 34, 35, 38, 39, 41, 45, 49, 51, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [35, 40, 11, 26, 16, 8], ⟨579, true, (60967/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [36, 41, 12, 27, 47, 18, 39], ⟨179, true, (34209/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [36, 41, 25, 29, 12, 23, 0], ⟨679, true, (41459/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [33, 27, 48, 50, 17, 32], ⟨26, true, (11263/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 7,8, false⟩, [34, 28, 49, 51, 5, 26], ⟨678, false, (194807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [38, 25, 24, 48, 49, 46, 30], ⟨378, true, (101673/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [18, 30, 11, 46, 41, 9], ⟨57, false, (229963/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, false⟩, [19, 31, 12, 47, 11, 54], ⟨67, false, (29529/250000)⟩⟩]
def state94 : List Endpoint := [⟨67, false, (29529/250000)⟩, ⟨57, false, (229963/500000)⟩, ⟨378, true, (101673/1000000)⟩, ⟨678, false, (194807/1000000)⟩, ⟨26, true, (11263/100000)⟩, ⟨679, true, (41459/200000)⟩, ⟨179, true, (34209/200000)⟩, ⟨579, true, (60967/250000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [40, 23, 30, 8, 36, 17, 52], ⟨237, true, (93561/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [40, 46, 8, 31, 23, 16, 22], ⟨27, true, (204533/1000000)⟩⟩, ⟨.polynomial 105, [6, 57, 28], ⟨25, true, (99219/250000)⟩⟩, ⟨.polynomial 68, [4, 58, 56], ⟨567, false, (136963/500000)⟩⟩, ⟨.polynomial 132, [52, 17, 36], ⟨356, true, (485707/1000000)⟩⟩, ⟨.polynomial 129, [2, 58, 3, 60, 6], ⟨26, true, (15201/125000)⟩⟩, ⟨.polynomial 109, [61, 19, 59, 1, 2], ⟨36, true, (58341/250000)⟩⟩, ⟨.polynomial 113, [62, 12, 60, 21, 3], ⟨69, true, (73583/500000)⟩⟩]
def state95 : List Endpoint := [⟨69, true, (73583/500000)⟩, ⟨36, true, (58341/250000)⟩, ⟨26, true, (15201/125000)⟩, ⟨356, true, (485707/1000000)⟩, ⟨567, false, (136963/500000)⟩, ⟨25, true, (99219/250000)⟩, ⟨27, true, (204533/1000000)⟩, ⟨237, true, (93561/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨69, true, (73583/500000)⟩, ⟨36, true, (58341/250000)⟩, ⟨26, true, (15201/125000)⟩, ⟨237, true, (93561/500000)⟩, ⟨67, false, (29529/250000)⟩, ⟨57, false, (229963/500000)⟩, ⟨378, true, (101673/1000000)⟩, ⟨678, false, (194807/1000000)⟩, ⟨679, true, (41459/200000)⟩, ⟨37, false, (405761/1000000)⟩, ⟨367, true, (201653/1000000)⟩, ⟨57, true, (188527/500000)⟩, ⟨35, false, (175163/200000)⟩, ⟨29, false, (842719119/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 21, 27, 51, 52, 53, 56, 58, 61, 63] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 142, [11, 10, 17, 15, 9], ⟨567, true, (208701/1000000)⟩⟩, ⟨.polynomial 143, [11, 15, 7, 9, 8], ⟨379, true, (102229/500000)⟩⟩, ⟨.polynomial 144, [3, 6, 12], ⟨37, true, (316901/1000000)⟩⟩, ⟨.polynomial 46, [21, 20, 2], ⟨57, true, (394701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [17, 20, 4, 6, 1, 7, 2], ⟨367, true, (214039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [17, 20, 1, 2, 17], ⟨37, false, (194057/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,7, true⟩, [11, 5, 23, 24, 0, 21], ⟨367, false, (212351/1000000)⟩⟩]
def state96 : List Endpoint := [⟨367, false, (212351/1000000)⟩, ⟨37, false, (194057/500000)⟩, ⟨367, true, (214039/1000000)⟩, ⟨57, true, (394701/1000000)⟩, ⟨37, true, (316901/1000000)⟩, ⟨379, true, (102229/500000)⟩, ⟨567, true, (208701/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 2) (u := 0) (low := (214039/1000000)) (high := (212351/1000000))
    hstate96 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmmppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmm
