module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRpppmm

/-! The scalar contradiction of the AB/EF route Rpppmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmpp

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17017029629/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((10080118099/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19169819861/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((27459256909/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-154689153/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-162750709/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1465211373/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-28966786719/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((26456086857/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,9,3) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (419988319/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((419988319/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (1724531037/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1724531037/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (86908937327/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86908937327/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (821840859/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((821840859/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (629178210873/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((629178210873/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5083934969/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5083934969/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (378763439841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((378763439841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20645771637/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20645771637/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (10649824243/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((10649824243/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (5443245371/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((5443245371/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (67949375909/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((67949375909/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (36661/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((36661/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (36661/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((36661/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (629311071473/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((629311071473/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3177445531/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3177445531/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (3096001193301/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((3096001193301/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (3100700139201/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((3100700139201/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (510786070349/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-510786070349/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13047290001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13047290001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739975193/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739975193/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8584151379/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8584151379/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3910138141/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3910138141/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (197619237/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-197619237/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 1 7 8
def clause : Clause := [[(-1,[127, 48]), (-1,[178, 24]), (1,[278, 14]), (-1,[128, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (-1,[689, 12]), (-1,[89, 126]), (1,[69, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [[(-1,[135, 278]), (-1,[157, 238]), (1,[137, 258]), (-1,[357, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(1,[17, 358]), (-1,[178, 35]), (-1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(-1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (1,[79, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(1,[147, 358]), (-1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 0 1 7 8
def clause : Clause := [[(-1,[17, 489]), (-1,[178, 49]), (-1,[78, 149]), (1,[18, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (1,[247, 18]), (-1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (1,[457, 128]), (-1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(1,[124, 678]), (-1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 3 1 8
def clause : Clause := [[(-1,[123, 789]), (1,[138, 279]), (-1,[128, 379]), (-1,[238, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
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
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(-1,[126, 278]), (1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(1,[235, 137]), (-1,[123, 357]), (-1,[237, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,2,5,6,8⟩
def clause : Clause := [[(-1,[125, 168]), (-1,[126, 158]), (1,[128, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨8,2,4,6,7⟩
def clause : Clause := [[(-1,[248, 678]), (-1,[268, 478]), (1,[278, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 4 1 6 7
def clause : Clause := [[(1,[146, 278]), (-1,[167, 248]), (-1,[467, 128]), (-1,[147, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 2 1 7 8
def clause : Clause := [[(1,[127, 358]), (-1,[178, 235]), (-1,[278, 135]), (-1,[128, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(-1,[467, 358]), (1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (-1,[267, 148]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 41, 35], ⟨347, false, (339979/1000000)⟩⟩, ⟨.polynomial 1, [4, 42, 28], ⟨378, false, (157841/500000)⟩⟩, ⟨.polynomial 2, [62, 57, 60, 58, 9], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 3, [63, 48, 61, 51, 10], ⟨239, true, (127593/1000000)⟩⟩, ⟨.polynomial 4, [60, 50, 58, 55, 10], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 5, [56, 50, 54, 51, 11], ⟨268, true, (158203/1000000)⟩⟩, ⟨.polynomial 6, [62, 40, 61, 42, 18], ⟨148, true, (56421/500000)⟩⟩, ⟨.polynomial 7, [51, 35, 49, 40, 7], ⟨359, true, (66659/500000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (66659/500000)⟩, ⟨148, true, (56421/500000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨239, true, (127593/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨378, false, (157841/500000)⟩, ⟨347, false, (339979/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 35, 49, 37, 11], ⟨157, true, (130831/1000000)⟩⟩, ⟨.polynomial 9, [65, 37, 57, 45, 18], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 10, [59, 38, 58, 39, 19], ⟨189, true, (9787/62500)⟩⟩, ⟨.polynomial 11, [80, 42, 78, 49, 10], ⟨78, true, (101759/1000000)⟩⟩, ⟨.polynomial 12, [80, 43, 0, 55, 10], ⟨48, true, (112171/1000000)⟩⟩, ⟨.polynomial 13, [71, 6, 62, 56, 15], ⟨248, true, (27187/250000)⟩⟩, ⟨.polynomial 14, [72, 43, 63, 54, 16], ⟨258, true, (31191/100000)⟩⟩, ⟨.polynomial 14, [73, 44, 64, 55, 23], ⟨138, true, (142053/500000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (142053/500000)⟩, ⟨258, true, (31191/100000)⟩, ⟨248, true, (27187/250000)⟩, ⟨48, true, (112171/1000000)⟩, ⟨78, true, (101759/1000000)⟩, ⟨189, true, (9787/62500)⟩, ⟨149, true, (122233/1000000)⟩, ⟨157, true, (130831/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [74, 5, 65, 53, 18], ⟨289, true, (301723/1000000)⟩⟩, ⟨.polynomial 16, [3, 46, 66, 51, 25], ⟨148, true, (118531/1000000)⟩⟩, ⟨.polynomial 17, [68, 5, 42, 95, 67, 85, 32], ⟨278, true, (33219/200000)⟩⟩, ⟨.polynomial 18, [60, 85, 45, 92, 11, 86, 34], ⟨379, true, (9819/100000)⟩⟩, ⟨.polynomial 19, [73, 82, 71, 85, 72, 84, 39], ⟨156, true, (148691/1000000)⟩⟩, ⟨.polynomial 20, [72, 82, 67, 85, 69, 83, 40], ⟨169, true, (138073/1000000)⟩⟩, ⟨.polynomial 21, [84, 70, 43, 98, 83, 73, 29], ⟨69, true, (47847/500000)⟩⟩, ⟨.polynomial 22, [65, 69, 51, 82, 15, 74, 24], ⟨256, true, (47167/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (47167/500000)⟩, ⟨69, true, (47847/500000)⟩, ⟨169, true, (138073/1000000)⟩, ⟨156, true, (148691/1000000)⟩, ⟨379, true, (9819/100000)⟩, ⟨278, true, (33219/200000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨289, true, (301723/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [66, 18, 3, 82, 63, 9, 31], ⟨356, true, (144767/1000000)⟩⟩, ⟨.polynomial 24, [67, 6, 16, 83, 66, 74, 33], ⟨137, true, (2051/10000)⟩⟩, ⟨.polynomial 25, [96, 9, 88, 22, 94, 72, 44], ⟨368, true, (117023/1000000)⟩⟩, ⟨.polynomial 26, [94, 67, 58, 99, 14, 68, 32], ⟨78, true, (78829/500000)⟩⟩, ⟨.polynomial 27, [52, 100, 0, 70, 92, 69, 31], ⟨17, true, (18333/62500)⟩⟩, ⟨.polynomial 28, [1, 21, 49, 101, 90, 70, 32], ⟨79, true, (46599/250000)⟩⟩, ⟨.polynomial 29, [54, 74, 61, 72, 12, 71, 33], ⟨147, true, (40371/250000)⟩⟩, ⟨.polynomial 30, [53, 73, 55, 6, 56, 72, 34], ⟨167, true, (166347/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (166347/1000000)⟩, ⟨147, true, (40371/250000)⟩, ⟨79, true, (46599/250000)⟩, ⟨17, true, (18333/62500)⟩, ⟨78, true, (78829/500000)⟩, ⟨368, true, (117023/1000000)⟩, ⟨137, true, (2051/10000)⟩, ⟨356, true, (144767/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨167, true, (166347/1000000)⟩, ⟨147, true, (40371/250000)⟩, ⟨79, true, (46599/250000)⟩, ⟨17, true, (18333/62500)⟩, ⟨78, true, (78829/500000)⟩, ⟨368, true, (117023/1000000)⟩, ⟨137, true, (2051/10000)⟩, ⟨256, true, (47167/500000)⟩, ⟨69, true, (47847/500000)⟩, ⟨169, true, (138073/1000000)⟩, ⟨379, true, (9819/100000)⟩, ⟨278, true, (33219/200000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨138, true, (142053/500000)⟩, ⟨248, true, (27187/250000)⟩, ⟨48, true, (112171/1000000)⟩, ⟨189, true, (9787/62500)⟩, ⟨149, true, (122233/1000000)⟩, ⟨157, true, (130831/1000000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 23, 26, 27, 29, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 59, 61, 62, 63, 64, 65, 66, 68, 71, 73, 74, 75, 76, 78, 79, 81, 83, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 102, 103, 106, 107, 108, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [1, 66, 3, 51, 65, 13, 31], ⟨378, true, (134687/1000000)⟩⟩, ⟨.polynomial 32, [69, 44, 14, 66, 67, 2, 31], ⟨347, true, (132869/1000000)⟩⟩, ⟨.polynomial 33, [5, 44, 41, 66, 6, 19, 32], ⟨479, true, (791/8000)⟩⟩, ⟨.polynomial 34, [64, 43, 58, 52, 62, 21, 25], ⟨257, true, (148777/1000000)⟩⟩, ⟨.polynomial 35, [76, 43, 69, 59, 73, 16, 34], ⟨247, true, (33703/200000)⟩⟩, ⟨.polynomial 36, [63, 44, 1, 17, 0, 46, 32], ⟨457, true, (25419/250000)⟩⟩, ⟨.polynomial 37, [18, 60, 61, 50, 20, 6, 35], ⟨678, true, (6721/62500)⟩⟩, ⟨.polynomial 38, [59, 46, 54, 6, 57, 50, 31], ⟨578, true, (6297/62500)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (6297/62500)⟩, ⟨678, true, (6721/62500)⟩, ⟨457, true, (25419/250000)⟩, ⟨247, true, (33703/200000)⟩, ⟨257, true, (148777/1000000)⟩, ⟨479, true, (791/8000)⟩, ⟨347, true, (132869/1000000)⟩, ⟨378, true, (134687/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [69, 45, 63, 18, 67, 46, 30], ⟨279, true, (74449/500000)⟩⟩, ⟨.polynomial 40, [79, 71, 28], ⟨28, true, (344203/1000000)⟩⟩, ⟨.polynomial 41, [80, 18, 63], ⟨29, true, (140847/500000)⟩⟩, ⟨.polynomial 42, [78, 73, 16], ⟨38, true, (303023/1000000)⟩⟩, ⟨.polynomial 43, [77, 15, 13], ⟨14, true, (136953/250000)⟩⟩, ⟨.polynomial 44, [16, 17, 52], ⟨18, true, (271993/500000)⟩⟩, ⟨.polynomial 45, [18, 16, 51], ⟨89, true, (218527/500000)⟩⟩, ⟨.polynomial 46, [10, 11, 9], ⟨245, true, (52371/125000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (52371/125000)⟩, ⟨89, true, (218527/500000)⟩, ⟨18, true, (271993/500000)⟩, ⟨14, true, (136953/250000)⟩, ⟨38, true, (303023/1000000)⟩, ⟨29, true, (140847/500000)⟩, ⟨28, true, (344203/1000000)⟩, ⟨279, true, (74449/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [11, 7, 13], ⟨249, true, (13009/31250)⟩⟩, ⟨.polynomial 48, [13, 28, 9], ⟨258, true, (51953/125000)⟩⟩, ⟨.polynomial 49, [74, 72, 18], ⟨127, true, (352347/1000000)⟩⟩, ⟨.polynomial 50, [75, 72, 28], ⟨129, true, (324073/1000000)⟩⟩, ⟨.polynomial 51, [31, 11, 57], ⟨289, true, (407993/1000000)⟩⟩, ⟨.polynomial 52, [19, 27, 22], ⟨134, true, (499453/1000000)⟩⟩, ⟨.polynomial 53, [20, 32, 19], ⟨349, true, (164967/500000)⟩⟩, ⟨.polynomial 54, [29, 22, 62], ⟨138, true, (432787/1000000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (432787/1000000)⟩, ⟨349, true, (164967/500000)⟩, ⟨134, true, (499453/1000000)⟩, ⟨289, true, (407993/1000000)⟩, ⟨129, true, (324073/1000000)⟩, ⟨127, true, (352347/1000000)⟩, ⟨258, true, (51953/125000)⟩, ⟨249, true, (13009/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [23, 34, 61], ⟨389, true, (325877/1000000)⟩⟩, ⟨.polynomial 56, [26, 69, 25], ⟨146, true, (420831/1000000)⟩⟩, ⟨.polynomial 57, [26, 65, 19], ⟨168, true, (366883/1000000)⟩⟩, ⟨.polynomial 58, [14, 59], ⟨15, true, (2229/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, true⟩, [64, 47, 90, 98, 99, 14], ⟨16, true, (52539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, true⟩, [65, 48, 91, 99, 18, 14], ⟨69, true, (59283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 49, 92, 100, 95, 25, 73], ⟨467, true, (105457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [66, 84, 1, 101, 19, 90, 6], ⟨368, true, (41543/250000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (41543/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨69, true, (59283/500000)⟩, ⟨16, true, (52539/500000)⟩, ⟨15, true, (2229/12500)⟩, ⟨168, true, (366883/1000000)⟩, ⟨146, true, (420831/1000000)⟩, ⟨389, true, (325877/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨368, true, (41543/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨16, true, (52539/500000)⟩, ⟨15, true, (2229/12500)⟩, ⟨168, true, (366883/1000000)⟩, ⟨146, true, (420831/1000000)⟩, ⟨389, true, (325877/1000000)⟩, ⟨138, true, (432787/1000000)⟩, ⟨349, true, (164967/500000)⟩, ⟨134, true, (499453/1000000)⟩, ⟨289, true, (407993/1000000)⟩, ⟨129, true, (324073/1000000)⟩, ⟨127, true, (352347/1000000)⟩, ⟨258, true, (51953/125000)⟩, ⟨249, true, (13009/31250)⟩, ⟨245, true, (52371/125000)⟩, ⟨18, true, (271993/500000)⟩, ⟨38, true, (303023/1000000)⟩, ⟨28, true, (344203/1000000)⟩, ⟨257, true, (148777/1000000)⟩, ⟨147, true, (40371/250000)⟩, ⟨17, true, (18333/62500)⟩, ⟨256, true, (47167/500000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨48, true, (112171/1000000)⟩, ⟨189, true, (9787/62500)⟩, ⟨149, true, (122233/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 28, 33, 35, 39, 44, 46, 47, 48, 49, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 65, 66, 68, 71, 73, 75, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 97, 99, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [39, 47, 2, 61, 25, 50, 23], ⟨468, true, (99541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [39, 1, 59, 62, 4, 50, 43], ⟨156, true, (3673/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [39, 22, 23, 62, 20, 26, 54], ⟨278, true, (58709/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [40, 23, 24, 63, 20, 53, 10], ⟨378, true, (182353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [41, 24, 25, 64, 62, 3, 8], ⟨678, true, (26071/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [41, 10, 58, 33, 16, 32], ⟨169, true, (33929/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [40, 47, 3, 18, 40], ⟨127, false, (242797/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [41, 48, 4, 19, 22, 53, 52], ⟨457, true, (70543/500000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (70543/500000)⟩, ⟨127, false, (242797/500000)⟩, ⟨169, true, (33929/200000)⟩, ⟨678, true, (26071/200000)⟩, ⟨378, true, (182353/1000000)⟩, ⟨278, true, (58709/250000)⟩, ⟨156, true, (3673/15625)⟩, ⟨468, true, (99541/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [42, 49, 5, 20, 21, 50], ⟨578, true, (114547/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 3, 60, 62, 63, 23], ⟨246, true, (7221/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [43, 4, 61, 63, 62, 20], ⟨268, true, (22397/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 5, 62, 64, 40, 20, 19], ⟨346, true, (656/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 6, 63, 65, 67, 19, 18], ⟨368, true, (186111/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [46, 7, 64, 66, 49, 40], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 1,8, false⟩, [47, 8, 65, 67, 48, 40], ⟨168, false, (523453/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [46, 6, 11, 63, 71, 37, 4], ⟨267, true, (109459/1000000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (109459/1000000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨368, true, (186111/1000000)⟩, ⟨346, true, (656/3125)⟩, ⟨268, true, (22397/125000)⟩, ⟨246, true, (7221/40000)⟩, ⟨578, true, (114547/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [47, 7, 12, 64, 65, 23], ⟨137, true, (15773/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,6, false⟩, [48, 8, 13, 65, 64, 15, 21], ⟨167, true, (48853/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 19, 38, 72, 8], ⟨247, true, (90113/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 1, 20, 39, 43, 71, 8], ⟨278, true, (59367/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 2, 21, 40, 29, 8], ⟨347, true, (30491/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 3, 22, 41, 71, 28, 8], ⟨378, true, (182583/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [7, 17, 63, 4, 79, 78, 77], ⟨237, true, (139319/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [8, 18, 64, 5, 70, 53], ⟨137, false, (189529/500000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (189529/500000)⟩, ⟨237, true, (139319/1000000)⟩, ⟨378, true, (182583/1000000)⟩, ⟨347, true, (30491/200000)⟩, ⟨278, true, (59367/250000)⟩, ⟨247, true, (90113/500000)⟩, ⟨167, true, (48853/250000)⟩, ⟨137, true, (15773/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨137, false, (189529/500000)⟩, ⟨237, true, (139319/1000000)⟩, ⟨378, true, (182583/1000000)⟩, ⟨347, true, (30491/200000)⟩, ⟨278, true, (59367/250000)⟩, ⟨247, true, (90113/500000)⟩, ⟨167, true, (48853/250000)⟩, ⟨137, true, (15773/62500)⟩, ⟨267, true, (109459/1000000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨578, true, (114547/1000000)⟩, ⟨457, true, (70543/500000)⟩, ⟨127, false, (242797/500000)⟩, ⟨678, true, (26071/200000)⟩, ⟨156, true, (3673/15625)⟩, ⟨467, true, (105457/1000000)⟩, ⟨18, true, (271993/500000)⟩, ⟨257, true, (148777/1000000)⟩, ⟨147, true, (40371/250000)⟩, ⟨17, true, (18333/62500)⟩, ⟨256, true, (47167/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 19, 22, 25, 40, 43, 44, 45, 46, 51, 54, 55, 56, 58, 59, 60, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 77, 79, 81, 82, 83, 84, 86] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [8, 16], ⟨124, true, (360883/500000)⟩⟩, ⟨.polynomial 60, [9, 15], ⟨128, true, (93333/125000)⟩⟩, ⟨.polynomial 61, [47, 45, 10], ⟨27, true, (295459/1000000)⟩⟩, ⟨.polynomial 62, [8, 21, 15], ⟨245, true, (470089/1000000)⟩⟩, ⟨.polynomial 63, [25, 43, 19], ⟨125, true, (211203/500000)⟩⟩, ⟨.polynomial 64, [23, 9, 16], ⟨258, true, (62599/125000)⟩⟩, ⟨.polynomial 65, [45, 14, 12], ⟨127, true, (397871/1000000)⟩⟩, ⟨.polynomial 65, [20, 46, 15], ⟨167, false, (56627/200000)⟩⟩]
def state11 : List Endpoint := [⟨167, false, (56627/200000)⟩, ⟨127, true, (397871/1000000)⟩, ⟨258, true, (62599/125000)⟩, ⟨125, true, (211203/500000)⟩, ⟨245, true, (470089/1000000)⟩, ⟨27, true, (295459/1000000)⟩, ⟨128, true, (93333/125000)⟩, ⟨124, true, (360883/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [34, 12, 38], ⟨127, false, (241481/500000)⟩⟩, ⟨.polynomial 66, [35, 2, 39], ⟨278, false, (322559/1000000)⟩⟩, ⟨.polynomial 67, [13, 17, 29], ⟨134, true, (566307/1000000)⟩⟩, ⟨.polynomial 68, [18, 13, 41], ⟨138, true, (527951/1000000)⟩⟩, ⟨.polynomial 69, [31, 28, 18], ⟨146, true, (462353/1000000)⟩⟩, ⟨.polynomial 70, [19, 43, 27], ⟨168, true, (418767/1000000)⟩⟩, ⟨.polynomial 71, [53, 18, 12, 22, 5], ⟨268, true, (214951/1000000)⟩⟩, ⟨.polynomial 72, [56, 51, 16, 52, 15], ⟨235, true, (15157/62500)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (15157/62500)⟩, ⟨268, true, (214951/1000000)⟩, ⟨168, true, (418767/1000000)⟩, ⟨146, true, (462353/1000000)⟩, ⟨138, true, (527951/1000000)⟩, ⟨134, true, (566307/1000000)⟩, ⟨278, false, (322559/1000000)⟩, ⟨127, false, (241481/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [12, 38, 15, 49, 43], ⟨145, true, (36557/250000)⟩⟩, ⟨.polynomial 74, [6, 51, 55, 0, 42], ⟨148, true, (25197/200000)⟩⟩, ⟨.polynomial 75, [13, 4, 57, 49, 44], ⟨156, true, (122003/500000)⟩⟩, ⟨.polynomial 76, [58, 35, 27, 6, 11], ⟨246, true, (213383/1000000)⟩⟩, ⟨.polynomial 77, [13, 36, 28, 39, 12], ⟨247, true, (10531/50000)⟩⟩, ⟨.polynomial 78, [0, 51, 14, 53, 11], ⟨147, true, (175439/1000000)⟩⟩, ⟨.polynomial 13, [62, 4, 20, 60, 45], ⟨248, true, (117617/1000000)⟩⟩, ⟨.polynomial 79, [0, 37, 8, 55, 13], ⟨468, true, (54753/500000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (54753/500000)⟩, ⟨248, true, (117617/1000000)⟩, ⟨147, true, (175439/1000000)⟩, ⟨247, true, (10531/50000)⟩, ⟨246, true, (213383/1000000)⟩, ⟨156, true, (122003/500000)⟩, ⟨148, true, (25197/200000)⟩, ⟨145, true, (36557/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 80, [62, 55, 12, 58, 48], ⟨148, true, (140909/1000000)⟩⟩, ⟨.polynomial 81, [0, 22, 23, 69, 2, 45, 53], ⟨78, true, (41787/250000)⟩⟩, ⟨.polynomial 82, [65, 0, 34, 43, 19, 68, 55], ⟨167, true, (99413/500000)⟩⟩, ⟨.polynomial 23, [64, 12, 8, 67, 62, 21, 53], ⟨356, true, (210299/1000000)⟩⟩, ⟨.polynomial 83, [1, 5, 44, 26, 6, 13, 38], ⟨278, true, (246263/1000000)⟩⟩, ⟨.polynomial 84, [59, 13, 0, 66, 27, 65, 20], ⟨358, true, (215979/500000)⟩⟩, ⟨.polynomial 85, [17, 66, 46, 67, 8, 2, 22], ⟨345, true, (229283/500000)⟩⟩, ⟨.polynomial 29, [61, 0, 63, 68, 6, 67, 55], ⟨147, true, (198919/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (198919/1000000)⟩, ⟨345, true, (229283/500000)⟩, ⟨358, true, (215979/500000)⟩, ⟨278, true, (246263/1000000)⟩, ⟨356, true, (210299/1000000)⟩, ⟨167, true, (99413/500000)⟩, ⟨78, true, (41787/250000)⟩, ⟨148, true, (140909/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨147, true, (198919/1000000)⟩, ⟨358, true, (215979/500000)⟩, ⟨356, true, (210299/1000000)⟩, ⟨148, true, (140909/1000000)⟩, ⟨468, true, (54753/500000)⟩, ⟨246, true, (213383/1000000)⟩, ⟨168, true, (418767/1000000)⟩, ⟨128, true, (93333/125000)⟩, ⟨267, true, (109459/1000000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨126, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 2, 4, 7, 8, 12, 18, 30, 40, 41, 48, 56, 57, 60, 62, 64, 68, 69, 71] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 86, [10, 1, 15, 2, 4, 16, 12], ⟨678, true, (8947/62500)⟩⟩, ⟨.polynomial 30, [0, 18, 15, 3, 7, 17, 12], ⟨167, true, (62937/250000)⟩⟩, ⟨.polynomial 87, [7, 16, 12, 9, 10, 5, 11], ⟨247, true, (108901/500000)⟩⟩, ⟨.polynomial 88, [16, 0, 3], ⟨127, false, (454199/1000000)⟩⟩, ⟨.polynomial 49, [0, 12, 2], ⟨126, false, (1453/15625)⟩⟩]
def state15 : List Endpoint := [⟨126, false, (1453/15625)⟩, ⟨127, false, (454199/1000000)⟩, ⟨247, true, (108901/500000)⟩, ⟨167, true, (62937/250000)⟩, ⟨678, true, (8947/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  exact false_of_endpoints (index := areaIndex (2,1,6))
    (l := 23) (u := 0) (low := (93/1000)) (high := (1453/15625))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmpp
